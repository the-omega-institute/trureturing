#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

enum Writer {
    Legacy,
    Component,
    Neither,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    matches!(result, Writer::Legacy) == legacy,
    matches!(result, Writer::Component) == (!legacy && member),
))]
fn writer(legacy: bool, member: bool) -> Writer {
    if legacy {
        Writer::Legacy
    } else if member {
        Writer::Component
    } else {
        Writer::Neither
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (!legacy && member && source_matches && host_matches),
))]
fn may_install(legacy: bool, member: bool, source_matches: bool, host_matches: bool) -> bool {
    matches!(writer(legacy, member), Writer::Component) && source_matches && host_matches
}

struct Sha256 {
    high: u128,
    low: u128,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (allowed && expected.high == observed.high && expected.low == observed.low),
))]
fn accept(allowed: bool, expected: Sha256, observed: Sha256) -> bool {
    allowed && expected.high == observed.high && expected.low == observed.low
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn checksum(value: &str) -> Result<Sha256, String> {
    let hex = value
        .strip_prefix("sha256:")
        .ok_or("expected a SHA-256 pin")?;
    if hex.len() != 64 || !hex.bytes().all(|byte| byte.is_ascii_hexdigit()) {
        return Err("expected 64 hexadecimal SHA-256 digits".into());
    }
    Ok(Sha256 {
        high: u128::from_str_radix(&hex[..32], 16).map_err(|e| e.to_string())?,
        low: u128::from_str_radix(&hex[32..], 16).map_err(|e| e.to_string())?,
    })
}

// TOML, mise's selected directory, filesystem resolution and SHA-256 are host observations.
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn run() -> Result<(), String> {
    use std::path::Path;

    let args: Vec<String> = std::env::args().skip(1).collect();
    let [mode, version, platform, url, expected, legacy_root, installs_root, directory, rest @ ..] =
        args.as_slice()
    else {
        return Err("invalid chrono-pr policy arguments".into());
    };
    if !version.bytes().next().is_some_and(|b| b.is_ascii_digit())
        || !version
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b".-".contains(&b))
    {
        return Err("invalid release version".into());
    }
    let (host, asset) = match (std::env::consts::OS, std::env::consts::ARCH) {
        ("macos", "aarch64") => ("macos-arm64", "macos-aarch64"),
        ("linux", "x86_64") => ("linux-x64", "linux-x86_64"),
        _ => return Err("unsupported chrono-pr host".into()),
    };
    let source = format!("https://github.com/chrono-harness/chrono-harness-pr/releases/download/v{version}/chrono-pr-{asset}");
    let pinned = checksum(expected)?;
    let legacy_root = Path::new(legacy_root);
    let installs_root = Path::new(installs_root);
    let directory = Path::new(directory);
    let member = directory == installs_root.join("http-chrono-pr").join(version);
    let legacy = directory.starts_with(legacy_root) || legacy_root.starts_with(directory);
    let is_allowed = may_install(legacy, member, *url == source, platform == host);
    match (mode.as_str(), rest) {
        ("plan", []) if is_allowed => Ok(()),
        ("check", [executable, digest]) => {
            let actual = std::fs::canonicalize(executable).map_err(|e| e.to_string())?;
            let installed = std::fs::canonicalize(directory).map_err(|e| e.to_string())?;
            let member = member && installed == directory && actual == installed.join("chrono-pr");
            let allowed = may_install(legacy, member, *url == source, platform == host);
            if accept(allowed, pinned, checksum(digest)?) {
                Ok(())
            } else {
                Err(format!(
                    "chrono-pr rejected at {} (digest {digest}, expected {expected})",
                    actual.display()
                ))
            }
        }
        _ => Err("chrono-pr plan has an unexpected source, platform or installation path".into()),
    }
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn main() {
    if let Err(message) = run() {
        eprintln!("{message}");
        std::process::exit(1);
    }
}
