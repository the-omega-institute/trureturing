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

#[cfg(verus_keep_ghost)]
verus! {
spec fn pin_at(paths: Seq<u8>, i: int) -> bool {
    let end = i + b"Meta/tools-release.json"@.len();
    0 <= i && end <= paths.len()
        && (i == 0 || paths[i - 1] == 0)
        && (end == paths.len() || paths[end] == 0)
        && paths.subrange(i, end) == b"Meta/tools-release.json"@
}

spec fn selected(base: Seq<u8>, reference: Seq<u8>, paths: Seq<u8>) -> bool {
    (base == b"dev"@ || reference == b"refs/heads/dev"@)
        && exists|i: int| pin_at(paths, i)
}
}

// A changed path occupies a whole NUL-delimited record, including a last
// record that ends at EOF. Paths need not be UTF-8.
#[cfg_attr(verus_keep_ghost, verus_spec(found =>
    ensures match found {
        Some(i) => pin_at(paths@, i as int),
        None => forall|j: int| 0 <= j < paths@.len() ==> !pin_at(paths@, j),
    }
))]
fn find_pin(paths: &[u8]) -> Option<usize> {
    let pin = b"Meta/tools-release.json";
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= paths.len(),
            pin@ == b"Meta/tools-release.json"@,
            forall|j: int| 0 <= j < i ==> !pin_at(paths@, j),
        decreases paths.len() - i
    ))]
    while i < paths.len() {
        if (i == 0 || paths[i - 1] == 0) && paths.len() - i >= pin.len() {
            let end = i + pin.len();
            if (end == paths.len() || paths[end] == 0) && equal(&paths[i..end], pin) {
                return Some(i);
            }
        }
        i += 1;
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(check =>
    ensures check == selected(base@, reference@, paths@)
))]
fn needs_pin(base: &[u8], reference: &[u8], paths: &[u8]) -> bool {
    (equal(base, b"dev") || equal(reference, b"refs/heads/dev")) && find_pin(paths).is_some()
}

const OMEGA: &str =
    "Omega sources belong in the-omega-institute/omegamath. Only removal is allowed here.";
const RETIRED: &str = "Meta/tools-release.json has been retired. Use component releases.";

type Listing = Option<(bool, Vec<u8>)>;
type Manifest = Option<(Vec<u8>, Vec<u8>, Vec<u8>)>;

#[cfg(verus_keep_ghost)]
verus! {
// None is an I/O error. A failed command can also have partial stdout.
#[verifier::prophetic]
spec fn query_result<W: Fn(&'static str, Vec<u8>) -> bool>(
    reply: Listing, message: &'static str, write: W, code: u8,
) -> bool {
    match reply {
        None => code == 2,
        Some((success, bytes)) =>
            if !success { code == 2 }
            else if bytes@.len() == 0 { code == 0 }
            else {
                (code == 1 && write.ensures((message, bytes), true))
                || (code == 2 && write.ensures((message, bytes), false))
            }
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(code =>
    requires forall|bytes: Vec<u8>| write.requires((message, bytes)),
    ensures query_result(reply, message, *write, code),
))]
fn verdict<W: Fn(&'static str, Vec<u8>) -> bool>(
    reply: Listing,
    message: &'static str,
    write: &W,
) -> u8 {
    match reply {
        Some((true, bytes)) => {
            if bytes.is_empty() {
                0
            } else if write(message, bytes) {
                1
            } else {
                2
            }
        }
        _ => 2,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(code =>
    // The reader is callable only after a clean Omega diff. The tree query
    // needs only the matching case. No particular I/O outcome is assumed.
    requires
        query_result(changes, OMEGA, write, 0) ==> read.requires(()),
        query_result(changes, OMEGA, write, 0) ==> (forall|base: Vec<u8>, reference: Vec<u8>, paths: Vec<u8>|
            read.ensures((), Some((base, reference, paths)))
                && #[trigger] selected(base@, reference@, paths@) ==> query.requires(())),
        forall|message: &'static str, bytes: Vec<u8>| write.requires((message, bytes)),
    ensures
        code <= 2,
        if query_result(changes, OMEGA, write, 0) {
            exists|m: Manifest| read.ensures((), m) && match m {
                None => code == 2,
                Some((base, reference, paths)) =>
                    if selected(base@, reference@, paths@) {
                        exists|r: Listing| query.ensures((), r) && #[trigger] query_result(r, RETIRED, write, code)
                    } else { code == 0 }
            }
        } else {
            query_result(changes, OMEGA, write, code) && code != 0
        },
))]
fn check<R, Q, W>(changes: Listing, read: R, query: Q, write: W) -> u8
where
    R: FnOnce() -> Manifest,
    Q: FnOnce() -> Listing,
    W: Fn(&'static str, Vec<u8>) -> bool,
{
    let omega = verdict(changes, OMEGA, &write);
    if omega != 0 {
        return omega;
    }
    let Some((base, reference, paths)) = read() else {
        return 2;
    };
    if needs_pin(&base, &reference, &paths) {
        verdict(query(), RETIRED, &write)
    } else {
        0
    }
}

// verus-boundary 0799089fef6940ded6340e6fb01ad95f5b68e5ede2fab65c37da7ec9ba4ee889 Supply the candidate's Git, environment, file and stderr operations and return the checked exit code.
#[cfg(not(verus_keep_ghost))]
#[cfg(not(test))]
fn main() -> std::process::ExitCode {
    use std::{
        env, fs,
        io::{self, Write},
        process::{Command, ExitCode, Stdio},
    };
    type Input<T> = Result<T, Box<dyn std::error::Error>>;

    // verus-boundary fa4a099cca804eb329e75be47eea52eb753f3fca9801c0a628bb5639d58b9de3 Capture Git's completion and raw stdout for the checked candidate.
    fn git(args: &[&str]) -> Input<(bool, Vec<u8>)> {
        let result = Command::new("git")
            .env("GIT_NO_LAZY_FETCH", "1")
            .args(args)
            .stderr(Stdio::inherit())
            .output()?;
        Ok((result.status.success(), result.stdout))
    }

    // verus-boundary 61000a7f83423bc67fe6e133ab4c2fe881cf01a4d22210a3c5c5ddade1e9ca91 Log errors from the operating system and expose missing observations as None.
    fn observe<T>(operation: impl FnOnce() -> Input<T>) -> Option<T> {
        operation()
            .inspect_err(|error| {
                let _ = writeln!(io::stderr(), "Cannot check candidate paths: {error}");
            })
            .ok()
    }

    // Both Git calls use the same candidate, independent of the sparse checkout.
    let mut sha = String::new();
    let changes = observe(|| {
        sha = env::var("GITHUB_SHA")?;
        let base = env::var("CI_BASE")?;
        git(&[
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
        ])
    });
    let read = || {
        observe(|| {
            let target = env::var("GITHUB_BASE_REF").unwrap_or_default();
            let reference = env::var("GITHUB_REF")?;
            let paths = fs::read(env::args_os().nth(1).ok_or("missing changed paths")?)?;
            Ok((target.into_bytes(), reference.into_bytes(), paths))
        })
    };
    let query = || {
        observe(|| {
            git(&[
                "ls-tree",
                "--full-tree",
                "--name-only",
                "--end-of-options",
                &sha,
                "--",
                "Meta/tools-release.json",
            ])
        })
    };
    let write = |message: &'static str, bytes: Vec<u8>| {
        observe(|| {
            let mut err = io::stderr().lock();
            writeln!(err, "{message}")?;
            err.write_all(&bytes)?;
            Ok(())
        })
        .is_some()
    };
    ExitCode::from(check(changes, read, query, write))
}

// The sparse detect job builds this file again with --cfg test. The test binary
// also plays Git on a private PATH, while the guard is the production binary.
#[cfg(test)]
use tests::run as main;

#[cfg(test)]
mod tests {
    use std::{env, fs, io::Read, os::unix::fs::symlink, path::Path, process::Command};

    fn git() {
        assert_eq!(env::var("GIT_NO_LAZY_FETCH").unwrap(), "1");
        assert_eq!(std::io::stdin().read(&mut [0]).unwrap(), 0);
        let args: Vec<_> = env::args().skip(1).collect();
        let (operation, expected): (&str, &[&str]) = match args[0].as_str() {
            "diff" => (
                "diff",
                &[
                    "diff",
                    "--no-renames",
                    "--diff-filter=d",
                    "--name-status",
                    "--end-of-options",
                    "base",
                    "candidate",
                    "--",
                    "src/Omega*",
                    "strict/Omega*",
                ],
            ),
            "ls-tree" => (
                "tree",
                &[
                    "ls-tree",
                    "--full-tree",
                    "--name-only",
                    "--end-of-options",
                    "candidate",
                    "--",
                    "Meta/tools-release.json",
                ],
            ),
            _ => panic!("unexpected Git invocation"),
        };
        assert_eq!(args, expected);
        let mut log = fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open("calls")
            .unwrap();
        use std::io::Write;
        writeln!(log, "{operation}").unwrap();
        match env::var(operation).unwrap().as_str() {
            "write" => println!("A\tsrc/Omega/New.lean"),
            "present" => println!("Meta/tools-release.json"),
            "failed" => {
                eprintln!("query failed");
                std::process::exit(17);
            }
            "" => {}
            _ => unreachable!(),
        }
    }

    struct Scratch(std::path::PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    pub fn run() {
        if Path::new(&env::args_os().next().unwrap()).ends_with("git") {
            return git();
        }
        let guard = env::args_os().nth(1).expect("supply the compiled guard");
        let dir = env::temp_dir().join(format!("candidate-paths-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let _cleanup = Scratch(dir.clone());
        symlink(env::current_exe().unwrap(), dir.join("git")).unwrap();
        let paths = dir.join("paths");
        let calls = dir.join("calls");
        let check =
            |base: &str, reference: &str, diff: &str, tree: &str, code, queries, diagnostic| {
                fs::write(&calls, []).unwrap();
                let result = Command::new(&guard)
                    .current_dir(&dir)
                    .env_clear()
                    .env("PATH", &dir)
                    .env("CI_BASE", "base")
                    .env("GITHUB_SHA", "candidate")
                    .env("GITHUB_BASE_REF", base)
                    .env("GITHUB_REF", reference)
                    .env("diff", diff)
                    .env("tree", tree)
                    .arg(&paths)
                    .output()
                    .unwrap();
                assert_eq!(result.status.code(), Some(code), "{result:?}");
                assert_eq!(fs::read_to_string(&calls).unwrap(), queries);
                assert!(result.stdout.is_empty());
                let error = String::from_utf8(result.stderr).unwrap();
                assert_eq!(error.is_empty(), code == 0);
                assert!(error.contains(diagnostic), "{error}");
            };

        const DIFF: &str = "diff\n";
        const BOTH: &str = "diff\ntree\n";
        const DEV: &str = "refs/heads/dev";
        const PR: &str = "refs/pull/1/merge";
        check("dev", PR, "write", "", 1, DIFF, "src/Omega/New.lean");
        check("dev", PR, "failed", "", 2, DIFF, "query failed");
        check("dev", PR, "", "", 2, DIFF, "Cannot check candidate paths");
        fs::write(
            &paths,
            b"x\nMeta/tools-release.json\0Meta/tools-release.json.bak\0",
        )
        .unwrap();
        check("dev", PR, "", "present", 0, DIFF, "");
        fs::write(&paths, b"\xff\0Meta/tools-release.json\0").unwrap();
        check("integration", PR, "", "present", 0, DIFF, "");
        check("dev", PR, "", "present", 1, BOTH, "has been retired");
        check("", DEV, "", "present", 1, BOTH, "has been retired");
        check("", DEV, "", "failed", 2, BOTH, "query failed");
        check("", DEV, "", "", 0, BOTH, "");
    }
}
