//! EVM code generation: the ABI surface and the Yul object.

pub mod abi;
pub mod body;
pub(crate) mod caller;
pub(crate) mod plan;
pub(crate) mod storage;
pub mod yul;

use anyhow::{Result, bail};

use crate::mir::export::Export;
use crate::mir::ir::Function;
use crate::mir::validate::{is_word_profile, rfc0001_subset};
use crate::wrapper::{FILE, Wrapper};
use abi::Abi;

/// The contract for validated functions: the pure ABI without a wrapper, else the wrapper's endpoints.
/// Returns the ABI and the Yul source.
pub fn contract(export: &Export, wrapper: Option<&Wrapper>) -> Result<(Abi, String)> {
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
        Wrapper::Contract(p) => {
            let lowered = plan::lower(p, export)?;
            let mut abi = Abi::new(lowered.entries.iter().map(|e| e.abi.clone()).collect())?;
            abi.constructor = p.constructor.as_ref().map(|c| c.inputs.clone());
            abi.events = p.events.clone();
            let mut runtime_helpers: Vec<&str> = lowered.runtime_helpers.iter().map(String::as_str).collect();
            if lowered.runtime_mappings {
                runtime_helpers.push(crate::layout::MAP_SLOT_YUL);
            }
            let mut creation_helpers: Vec<&str> = lowered.creation_helpers.iter().map(String::as_str).collect();
            if lowered.creation_mappings {
                creation_helpers.push(crate::layout::MAP_SLOT_YUL);
            }
            let source = yul::assemble_contract_with_helpers(
                export,
                &lowered.entries,
                lowered.creation.as_ref(),
                &runtime_helpers,
                &creation_helpers,
            )?;
            return Ok((abi, source));
        }
    };
    let abi = Abi::new(entries.iter().map(|e| e.abi.clone()).collect())?;
    let source = yul::assemble(export, &entries)?;
    Ok((abi, source))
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
