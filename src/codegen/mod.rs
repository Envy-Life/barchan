//! EVM code generation: the ABI surface and the Yul object.

pub mod abi;
pub mod body;
pub(crate) mod caller;
pub(crate) mod optimize;
pub(crate) mod plan;
pub(crate) mod storage;
pub mod yul;

use anyhow::{Result, bail};

use crate::contract::Plan;
use crate::declare::origins::Origins;
use crate::mir::export::Export;
use crate::mir::ir::Function;
use crate::mir::validate::{is_word_profile, rfc0001_subset};
use crate::sourcemap::items::Items;
use crate::sourcemap::origin::Marks;
use crate::tools::solc::Profile;
use crate::wrapper::{FILE, Wrapper};
use abi::Abi;

/// The contract for validated functions: the pure ABI without a wrapper, else the wrapper's endpoints.
/// Returns the ABI and the Yul source. Only a plan's Yul depends on `profile`, which also must compile it (RFC 0032).
pub fn contract(export: &Export, wrapper: Option<&Wrapper>, profile: Profile) -> Result<(Abi, String)> {
    let Some(wrapper) = wrapper else {
        if let Some(f) = export.functions.iter().find(|f| is_word_profile(f)) {
            bail!(
                "{}: {} takes u128 limbs; group them into words with an {FILE} version 2 plan (RFC 0010)",
                export.target,
                f.qualified_name()
            );
        }
        let abi = Abi::of(export)?;
        let source = yul::generate(export, &abi);
        return Ok((abi, source));
    };
    let entries = match wrapper {
        Wrapper::StoredCounter(c) => storage::entries(c, export)?,
        Wrapper::Caller(c) => caller::entries(c, export)?,
        Wrapper::Contract(p) => return plan_contract(p, export, profile, None),
    };
    let abi = Abi::new(entries.iter().map(|e| e.abi.clone()).collect())?;
    let source = yul::assemble(export, &entries)?;
    Ok((abi, source))
}

/// What a source map needs to know while a plan's Yul is written.
#[derive(Clone, Copy)]
pub(crate) struct Notes<'a> {
    pub(crate) marks: &'a Marks,
    /// The name of the Yul text itself, which its comments refer to.
    pub(crate) file: &'a str,
    pub(crate) origins: &'a Origins,
    pub(crate) items: &'a Items,
}

/// The contract of a plan. With `notes`, comments also map the Yul to the `CONTRACT` it was declared in; without,
/// this is what a build publishes. The comments are the only difference.
pub(crate) fn plan_contract(
    p: &Plan,
    export: &Export,
    profile: Profile,
    notes: Option<Notes>,
) -> Result<(Abi, String)> {
    let lowered = plan::lower(p, export, profile, notes)?;
    let mut abi = Abi::new(lowered.entries.iter().map(|e| e.abi.clone()).collect())?;
    abi.constructor = p.constructor.as_ref().map(|c| c.inputs.clone());
    abi.events = p.events.clone();
    let helpers = (lowered.runtime_helpers.as_slice(), lowered.creation_helpers.as_slice());
    let yul = yul::assemble_contract(export, &lowered.entries, lowered.creation.as_ref(), helpers, notes)?;
    Ok((abi, yul))
}

/// Resolves a wrapper's `step` to the export's sole function, which must be named `step` and stay inside RFC
/// 0001's subset (`rfc0001_subset`): one `u8` parameter, a `u8` result and straight-line strict addition.
/// `needs` names the wrapper in the diagnostic, e.g. "a stored counter".
pub fn resolve_step<'e>(export: &'e Export, step: &str, needs: &str) -> Result<&'e Function> {
    let at = || format!("{} {FILE}", export.target);
    let [f] = export.functions.as_slice() else {
        let names: Vec<String> = export.functions.iter().map(|f| f.qualified_name()).collect();
        bail!("{}: field `step`: {needs} needs exactly one exported function, found {}", at(), names.join(", "))
    };
    if f.name() != step {
        let (name, item) = (f.name(), f.qualified_name());
        bail!("{}: field `step`: `{step}` is not exported; the crate exports `{name}` ({item})", at());
    }
    if !rfc0001_subset(f) {
        bail!("{}: field `step`: {} must take one u8 and return u8", at(), f.qualified_name());
    }
    Ok(f)
}
