#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (accepted && auto && !requested_draft && !observed_draft),
))]
fn request_auto_merge(accepted: bool, auto: bool, requested_draft: bool, observed_draft: bool) -> bool {
    accepted && auto && !requested_draft && !observed_draft
}

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.len() != 4 || args.iter().any(|arg| arg != "0" && arg != "1") {
        return std::process::ExitCode::from(2);
    }
    let decision = request_auto_merge(args[0] == "1", args[1] == "1", args[2] == "1", args[3] == "1");
    println!("{}", if decision { "merge" } else { "skip" });
    std::process::ExitCode::SUCCESS
}
