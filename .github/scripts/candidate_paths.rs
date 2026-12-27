//! Guard Omega ownership and the retired Tools pin on verified CI candidates.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == (path@ =~= target@)
))]
fn equal(path: &[u8], target: &[u8]) -> bool {
    if path.len() != target.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= path.len(),
            path.len() == target.len(),
            forall|j: int| 0 <= j < i ==> path@[j] == target@[j],
        decreases path.len() - i
    ))]
    while i < path.len() {
        if path[i] != target[i] {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(check =>
    ensures check == ((base@ == b"dev"@ || reference@ == b"refs/heads/dev"@)
        && path@ == b"Meta/tools-release.json"@)
))]
pub fn inspect(base: &[u8], reference: &[u8], path: &[u8]) -> bool {
    equal(path, b"Meta/tools-release.json")
        && (equal(base, b"dev") || equal(reference, b"refs/heads/dev"))
}

#[cfg_attr(verus_keep_ghost, verus_spec(code =>
    ensures
        (code == 0) == (success && !present),
        (code == 1) == (success && present),
        (code == 2) == !success,
))]
pub fn verdict(success: bool, present: bool) -> u8 {
    if !success {
        2
    } else if present {
        1
    } else {
        0
    }
}

// Git supplies the change kinds and tree membership. Both queries use the
// candidate already checked by isolate-required-job, never the sparse files.
// verus-boundary 97e7555c99df5fda324af28e9c5448e120bfafc1a9c99583c907fa4ac591a4bf Return the checked status and report I/O errors to the runner.
#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    use std::{
        env, fs,
        io::{self, Write},
        process::{Command, ExitCode, Stdio},
    };

    // verus-boundary 609fdfcd96c22fe2292e03f4fae3bdd582c5555006a92d3f839167fe9a2d9d51 Run Git and pass its completion and output presence to verdict.
    fn query(args: &[&str], refusal: &str) -> io::Result<u8> {
        let result = Command::new("git")
            .env("GIT_NO_LAZY_FETCH", "1")
            .args(args)
            .stderr(Stdio::inherit())
            .output()?;
        let code = verdict(result.status.success(), !result.stdout.is_empty());
        if code == 1 {
            let mut err = io::stderr().lock();
            writeln!(err, "{refusal}")?;
            err.write_all(&result.stdout)?;
        }
        Ok(code)
    }

    // verus-boundary 9ecd87bb6dc31b35949c25e9c5ddcd3c3b3397e21e39764437e024e508cf4194 Read the bound checkout and path records, call inspect and forward the Git verdict.
    fn check() -> Result<u8, Box<dyn std::error::Error>> {
        let sha = env::var("GITHUB_SHA")?;
        let base = env::var("CI_BASE")?;
        let omega = query(
            &[
                "diff",
                "--no-renames",
                "--diff-filter=d",
                "--name-status",
                "--end-of-options",
                &base,
                &sha,
                "--",
                "src/Omega*",
                "strict/Omega*",
            ],
            "Omega sources belong in the-omega-institute/omegamath. Only removal is allowed here.",
        )?;
        if omega != 0 {
            return Ok(omega);
        }
        let target = env::var("GITHUB_BASE_REF").unwrap_or_default();
        let reference = env::var("GITHUB_REF")?;
        let paths = fs::read(env::args_os().nth(1).ok_or("missing changed paths")?)?;
        if paths
            .split(|&b| b == 0)
            .any(|path| inspect(target.as_bytes(), reference.as_bytes(), path))
        {
            return Ok(query(
                &[
                    "ls-tree",
                    "--full-tree",
                    "--name-only",
                    "--end-of-options",
                    &sha,
                    "--",
                    "Meta/tools-release.json",
                ],
                "Meta/tools-release.json has been retired. Use component releases.",
            )?);
        }
        Ok(0)
    }

    match check() {
        Ok(code) => ExitCode::from(code),
        Err(error) => {
            eprintln!("Cannot check candidate paths: {error}");
            ExitCode::from(2)
        }
    }
}
