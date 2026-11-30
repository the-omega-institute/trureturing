#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Compare the actual encoded values. The adapter preserves JSON types and sorts
// rows by context name without dropping duplicates.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (a@ == b@),))]
fn same(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant
        i <= a.len(), a.len() == b.len(),
        forall|j: int| 0 <= j < i ==> #[trigger] a@[j] == b@[j],
        decreases a.len() - i,
    ))]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(a@ =~= b@); }
    true
}

struct Observation<'a> {
    identity: &'a [u8],
    head: &'a [u8],
    names: &'a [u8],
    checks: &'a [u8],
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == 0) == (outcome == 0 && want.identity@ == got.identity@
        && want.head@ == got.head@ && want.names@ == got.names@ && want.checks@ == got.checks@),
))]
fn status(outcome: u8, want: &Observation, got: &Observation) -> u8 {
    if !same(want.identity, got.identity) {
        return 69;
    }
    let head = same(want.head, got.head);
    let covered = same(want.names, got.names);
    match outcome {
        0 if head && covered && same(want.checks, got.checks) => 0,
        1 if head && covered => 1,
        2 if head => 4,
        3 if head && covered => 124,
        4 if head => 1,
        5 if !head => 4,
        _ => 69,
    }
}

// Decode observations and render the receipt. A check with an unknown state
// cannot supply a red or timeout witness.
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn decide(input: &str) -> (u8, String) {
    let unavailable = || (69, "outcome=query-unavailable step=snapshot attempts=1".into());
    let fields: Vec<_> = input.split('\0').collect();
    let [outcome, rc, pr_state, mergeable, deadline, identity, observed_identity,
         head, observed_head, names, observed_names, checks, observed_checks, rows @ ..] = fields.as_slice()
    else { return unavailable(); };

    if rows.len() % 2 != 0 {
        return unavailable();
    }
    let mut red = None;
    let mut pending = 0;
    let mut missing = 0;
    for row in rows.chunks_exact(2) {
        match row[1] {
            "FAILURE" | "ERROR" | "CANCELLED" | "TIMED_OUT" | "ACTION_REQUIRED" | "STARTUP_FAILURE"
            | "STALE" | "NEUTRAL" | "SKIPPED" => { red.get_or_insert((row[0], row[1])); }
            "EXPECTED" | "PENDING" | "QUEUED" | "IN_PROGRESS" | "WAITING" | "REQUESTED" => pending += 1,
            "MISSING" => missing += 1,
            _ => {}
        }
    }
    let (tag, receipt) = match (*outcome, *rc) {
        ("passed", "0") if matches!(*pr_state, "OPEN" | "MERGED") => (0, "outcome=green".into()),
        ("failed", "1") if red.is_some() => {
            let (name, state) = red.unwrap();
            (1, format!("outcome=red check={name} state={state}"))
        }
        ("closed", "1") if *pr_state == "CLOSED" => (2, "outcome=closed".into()),
        ("unknown", "2") if *deadline == "true" && pending + missing > 0 =>
            (3, format!("outcome=timeout pending={pending} missing={missing}")),
        ("conflict", "1") if *mergeable == "CONFLICTING" =>
            (4, "outcome=red check=mergeability state=CONFLICTING".into()),
        ("stale", "4") if observed_head.len() == 40 && observed_head.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()) =>
            (5, format!("outcome=stale observed_head={observed_head}")),
        _ => return unavailable(),
    };
    let want = Observation { identity: identity.as_bytes(), head: head.as_bytes(), names: names.as_bytes(), checks: checks.as_bytes() };
    let got = Observation { identity: observed_identity.as_bytes(), head: observed_head.as_bytes(), names: observed_names.as_bytes(), checks: observed_checks.as_bytes() };
    let code = status(tag, &want, &got);
    if code == 69 { unavailable() } else { (code, receipt) }
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn main() {
    use std::io::Read;
    let mut input = String::new();
    let (code, receipt) = match std::io::stdin().read_to_string(&mut input) {
        Ok(_) => decide(&input),
        Err(_) => (69, "outcome=query-unavailable step=snapshot attempts=1".into()),
    };
    println!("{receipt}");
    std::process::exit(i32::from(code));
}
