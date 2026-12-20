//! EVM code generation: the ABI surface and the Yul object.

pub mod abi;
pub mod body;
pub mod caller;
pub mod storage;
pub mod yul;

use anyhow::Result;

use crate::mir::export::Export;
use crate::wrapper::Wrapper;
use abi::Abi;

/// The contract for validated functions: the pure ABI without a wrapper, else the wrapper's endpoints.
/// Returns the ABI and the Yul source.
pub fn contract(export: &Export, wrapper: Option<&Wrapper>) -> Result<(Abi, String)> {
    let Some(wrapper) = wrapper else {
        let abi = Abi::of(export)?;
        let source = yul::generate(export, &abi);
        return Ok((abi, source));
    };
    let entries = match wrapper {
        Wrapper::StoredCounter(c) => storage::entries(c, export)?,
        Wrapper::Caller(c) => caller::entries(c, export)?,
    };
    let abi = Abi::new(entries.iter().map(|e| e.abi.clone()).collect())?;
    let source = yul::assemble(export, &entries)?;
    Ok((abi, source))
}
