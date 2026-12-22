//! Deployment checks for the files selected by this host.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

mod setup_sequence;
pub use self::setup_sequence::setup_sequence;

verus! {
pub fn host_makefile() -> &'static str {
    include_str!("../../Makefile")
}

pub fn host_workflow() -> &'static str {
    include_str!("../../.github/workflows/ci-current.yml")
}

pub fn truth_workflows() -> (&'static str, &'static str) {
    (include_str!("../../.github/workflows/truth-release-publish.yml"),
     include_str!("../../.github/workflows/truth-offline-verify.yml"))
}

pub fn same_truth_revision(publish: &str, offline: &str, pinned: bool) -> (ok: bool)
    ensures ok == (pinned && publish@ == offline@)
{
    pinned && publish == offline
}

pub fn required_job_tests() -> &'static str {
    include_str!("../../.github/scripts/test-omega-consumer.py")
}

// Bind the protected transport and its failure controls to this verification root.
pub fn report_inventory_sources() -> [&'static str; 14] {
    [
        include_str!("../../.github/actions/lean-report-cache/readers/action.yml"),
        include_str!("../../.github/actions/lean-report-cache/readers/worker-profile.sh"),
        include_str!("../../.github/scripts/test-report-scheduling.py"),
        include_str!("../../.github/workflows/report-release-publish.yml"),
        include_str!("../../.github/actions/lean-report-cache/run.mjs"),
        include_str!("../../.github/actions/lean-report-cache/test.mjs"),
        include_str!("../../.github/scripts/report_backlog.py"),
        include_str!("../../.github/scripts/report_cache_backfill.py"),
        include_str!("../../.github/scripts/report_progress.py"),
        include_str!("../../.github/scripts/report_progress_units.py"),
        include_str!("../../.github/scripts/test-report-backlog.py"),
        include_str!("../../.github/scripts/test-report-cache-backfill.py"),
        include_str!("../../.github/scripts/test-report-coordinator.py"),
        include_str!("../../.github/scripts/test-report-progress.py"),
    ]
}

// Include the component-only paths and their regression tests in the host
// adapter dependency inventory. Their command behavior is tested by CI.
pub fn component_sources() -> [&'static str; 13] {
    [
        include_str!("../../.github/actions/lean-cache-release-seed/action.yml"),
        include_str!("../../.github/actions/lean-cache-shards/run.mjs"),
        include_str!("../../.github/actions/lean-cache-shards/test-generation.mjs"),
        include_str!("../../.github/actions/lean-compile-layer/prepare-dependencies.sh"),
        include_str!("../../.github/actions/lean-publication-plan/action.yml"),
        include_str!("../../.github/actions/lean-recover-layer/action.yml"),
        include_str!("../../.github/scripts/bind-compiler-checkpoints.sh"),
        include_str!("../../.github/scripts/compiler-release-coordinator.py"),
        include_str!("../../.github/scripts/report_progress_origins.py"),
        include_str!("../../.github/scripts/test-compiler-release-coordinator.py"),
        include_str!("../../.github/scripts/test-restore-report-progress.py"),
        include_str!("../../.github/scripts/test-truth-mirror.py"),
        include_str!("../../.github/scripts/truth-mirror.py"),
    ]
}

// Bind the CI, publication and deployment workflows to this proof's dependency inventory.
pub fn workflow_sources() -> [&'static str; 15] {
    [
        include_str!("../../.github/workflows/ci-compiler-release-writer.yml"),
        include_str!("../../.github/workflows/ci-final-report-seed.yml"),
        include_str!("../../.github/workflows/ci-lean-generation-compile.yml"),
        include_str!("../../.github/workflows/ci-lean-module-publication.yml"),
        include_str!("../../.github/workflows/ci-lean-module-verify.yml"),
        include_str!("../../.github/workflows/ci-lean-release-compile.yml"),
        include_str!("../../.github/workflows/ci-lean-report-backfill.yml"),
        include_str!("../../.github/workflows/ci-lean-report-source.yml"),
        include_str!("../../.github/workflows/ci-omega-batch.yml"),
        include_str!("../../.github/workflows/ci-publication-verify.yml"),
        include_str!("../../.github/workflows/ci-report-deployment.yml"),
        include_str!("../../.github/workflows/ci-scoped-report-benchmark.yml"),
        include_str!("../../.github/workflows/lean-analysis-fixtures.yml"),
        include_str!("../../.github/workflows/release-deployment.yml"),
        include_str!("../../.github/workflows/scribe-release-publish.yml"),
    ]
}

/// Only a successful Rust job may advance the required check.
pub fn require_rust(result: &str) -> (stop: bool)
    ensures stop == (result@ != "success"@)
{
    result != "success"
}

pub fn supported_watch_option(option: &str) -> (supported: bool)
    ensures supported == (option@ == "--run"@ || option@ == "--protected-receipt"@
        || option@ == "--legacy-receipt"@ || option@ == "--watch-receipt"@)
{
    option == "--run" || option == "--protected-receipt"
        || option == "--legacy-receipt" || option == "--watch-receipt"
}

pub fn mise_manifest() -> (s: &'static str) {
    include_str!("../../.config/mise/conf.d/chrono-harness.toml")
}

/// The template renders these same rows into both mise platform tables.
pub fn installed_asset(linux: bool) -> (fields: (&'static str, usize))
    ensures linux ==> fields.0@ == "linux-x86_64"@ && fields.1 == 1,
        !linux ==> fields.0@ == "macos-aarch64"@ && fields.1 == 2,
{
    if linux {
        ("linux-x86_64", 1)
    } else {
        ("macos-aarch64", 2)
    }
}

/// mise reports file/key presence and applies the selected Rust-regex expression.
#[derive(Clone, Copy)]
pub enum InstalledValue { Pin, Use, Reject }

pub fn installed_value(present: bool, matches: bool) -> (action: InstalledValue)
    ensures !present ==> action == InstalledValue::Pin,
        present && matches ==> action == InstalledValue::Use,
        present && !matches ==> action == InstalledValue::Reject,
{
    if !present { InstalledValue::Pin } else if matches { InstalledValue::Use }
    else { InstalledValue::Reject }
}

pub fn installed_pattern(is_version: bool) -> (pattern: &'static str)
    ensures is_version ==> pattern@ == "^[0-9]+[.][0-9]+[.][0-9]+(-[A-Za-z0-9-]+([.][A-Za-z0-9-]+)*)?$"@,
        !is_version ==> pattern@ == "^sha256:[a-f0-9]{64}$"@,
{
    if is_version { "^[0-9]+[.][0-9]+[.][0-9]+(-[A-Za-z0-9-]+([.][A-Za-z0-9-]+)*)?$" } else { "^sha256:[a-f0-9]{64}$" }
}

pub fn installed_config() -> (s: &'static str) {
    include_str!("../../.config/mise/conf.d/selected-chrono-harness.toml")
}

pub fn registered_ci_workflow() -> (source: &'static str) {
    include_str!("../../.github/workflows/harness-check.yml")
}

pub fn installed_auto_merge_workflow() -> (source: &'static str) {
    include_str!("../../.github/workflows/dependabot-auto-merge.yml")
}

pub fn deployed_ci_bootstrap() -> (&'static str, &'static str, &'static str) {
    (
        include_str!("bootstrap.sh"),
        include_str!("launch-hosted.sh"),
        include_str!("../installer/fetch.sh"),
    )
}

pub fn deployed_installation_check() -> (source: &'static str) {
    include_str!("../check-installation.sh")
}


pub fn deployed_maintenance() -> (source: &'static str) {
    include_str!("../setup-maintenance.sh")
}

pub fn maintenance_digest_matches(digest: &str) -> (accepted: bool)
    ensures accepted == (digest@ == "7ac972efe6ec5f47e65f3d3b3310c47d767765041df587d5574f67505bd1edbc"@),
{
    digest == "7ac972efe6ec5f47e65f3d3b3310c47d767765041df587d5574f67505bd1edbc"
}

pub fn deployed_tool_installer() -> (source: &'static str) {
    include_str!("../install-tools.sh")
}

pub fn installer_digest_matches(digest: &str) -> (accepted: bool)
    ensures accepted == (digest@ == "bc433828336f0da0ff464ab0f80612d239ebd94a53e5d220189e692f36125ed4"@),
{
    digest == "bc433828336f0da0ff464ab0f80612d239ebd94a53e5d220189e692f36125ed4"
}

pub fn deployed_roadmap() -> (&'static str, &'static str) {
    (include_str!("../../.github/roadmap.cjs"), include_str!("../../.github/workflows/issue-roadmap.yml"))
}

/// The native caller hashes the actual UTF-8 bytes embedded above.
pub fn roadmap_matches(script: &str, workflow: &str) -> (accepted: bool)
    ensures accepted == (script@ == "42758eb3b762093ec764d7c1b83e5c3d67122eee1379e4d9838839557ac6345b"@ && workflow@ == "c97539603cf174d7e7dfcfa53eb36e6b6a593252e5630daf66b7c6f164eea404"@),
{
    script == "42758eb3b762093ec764d7c1b83e5c3d67122eee1379e4d9838839557ac6345b" && workflow == "c97539603cf174d7e7dfcfa53eb36e6b6a593252e5630daf66b7c6f164eea404"
}
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;

    #[test]
    fn checkpoint_binding_is_selected_by_both_transport_checks() {
        let script = ".github/scripts/bind-compiler-checkpoints.sh";
        let workflow = workflow_sources();
        let binding = component_sources().into_iter()
            .find(|source| source.contains("checkpoint-run.mjs"))
            .expect("missing protected compiler checkpoint binding");
        assert!(binding.contains("startsWith('compiler-cache-')"));
        assert!(binding.contains("else await import('./source-run.mjs')"));
        assert!(workflow.iter().any(|source| source.contains(&format!("bash compiler-workflow/{script}"))));
        assert!(workflow.iter().any(|source| source.contains("CI_HIT_PATHS:") && source.lines().any(|line| line.trim() == script)));
        assert!(host_workflow().contains(r"bind-compiler-checkpoints\.sh"));
    }

    #[test]
    fn historical_comparisons_use_the_selected_round() {
        let workflow = workflow_sources().into_iter()
            .find(|source| source.contains("benchmark-historical-protocol"))
            .expect("missing scoped benchmark workflow");
        for area in ["$RUNNER_TEMP/historical", "$paired"] {
            for operation in ["historical-plan", "historical-seed"] {
                assert!(workflow.contains(&format!(
                    r#""$HISTORICAL_ROUND" {operation} --area "{area}" --scope "$SCOPE""#
                )));
            }
        }
        for area in ["historical", "historical-paired"] {
            let command = format!(r#"args=(historical-round --area "$RUNNER_TEMP/{area}" "#);
            let block = workflow.split_once(&command).unwrap().1.split("\n      - ").next().unwrap();
            assert!(block.contains(r#"--protocol "$HISTORICAL_REVISION""#));
            assert!(block.contains(r#"service measure-native "$HISTORICAL_ROUND" "${args[@]}""#));
            assert!(block.contains(r#"else
            "$HISTORICAL_ROUND" "${args[@]}""#));
        }
    }

    #[test]
    fn required_check_propagates_every_unsuccessful_rust_result() {
        let workflow = host_workflow();
        let (jobs, required) = workflow.split_once("\n  required:\n").unwrap();
        let rust = jobs.split_once("\n  rust-verification:\n").unwrap().1;
        assert!(rust.contains("run: mise run harness-rust"));
        assert!(!rust.contains("continue-on-error"));
        let needs = required.lines().find(|s| s.trim().starts_with("needs:")).unwrap();
        assert!(needs.split(|c: char| !c.is_alphanumeric() && c != '-').any(|id| id == "rust-verification"));
        assert!(required.contains("if: needs.rust-verification.result != 'success'\n        run: exit 1"));
        let cases = required_job_tests().split_once("def test_required_rejects_missing_or_unsuccessful_rust_verification(").unwrap().1;
        let cases = cases.split("\n    def ").next().unwrap();
        assert!(cases.contains("self.assert_required(needs, hits, 1)"));
        assert!(cases.contains("0 if result == \"success\" else 1"));
        for result in ["success", "skipped", "failure", "cancelled", ""] {
            assert_eq!(require_rust(result), result != "success");
            if !result.is_empty() {
                assert!(cases.contains(&format!("{result:?}")));
            }
        }
    }

    #[test]
    fn make_exposes_supported_pr_watch_options() {
        let makefile = host_makefile();
        for option in ["--run", "--legacy-receipt", "--protected-receipt", "--watch-receipt", "--subscribe"] {
            assert_eq!(makefile.contains(option), supported_watch_option(option), "{option}");
        }
        assert!(makefile.contains(r#"$${PR_WATCH_RUN:+--run "$$PR_WATCH_RUN"}"#));
    }

    #[test]
    fn deployed_tool_installer_matches_the_selected_template() {
        use sha2::{Digest, Sha256};
        let digest = Sha256::digest(deployed_tool_installer().as_bytes())
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>();
        assert!(
            installer_digest_matches(&digest),
            "install-tools.sh differs from the selected template"
        );
        let timer = Sha256::digest(deployed_maintenance().as_bytes())
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>();
        assert!(
            maintenance_digest_matches(&timer),
            "setup-maintenance.sh differs from the selected template"
        );
    }

    fn when_selected(condition: &str, installed: &str, pinned: &str) -> String {
        format!("{{% if {condition} %}}{installed}{{% else %}}{pinned}{{% endif %}}")
    }

    // Reconstruct the actions of the host's actual mise expressions for every
    // outcome of its built-in file, TOML lookup and regex operations.
    fn installed_field_expression(is_version: bool, command: &str, index: usize) -> String {
        let (value, lookup, field) = if is_version {
            ("version", format!(r#"data["{command}"][0]"#), "version")
        } else {
            (
                "hash",
                format!(r#"data["{command}"][{index}]"#),
                "checksum",
            )
        };
        let action = |present, matches| match installed_value(present, matches) {
            InstalledValue::Pin if is_version => String::new(),
            InstalledValue::Pin => r#"{{ PLATFORM["checksum"] }}"#.to_owned(),
            InstalledValue::Use => format!("{{{{ {value} }}}}"),
            InstalledValue::Reject => {
                format!(r#"{{{{ throw(message="Invalid installed release {field}") }}}}"#)
            }
        };
        let assign = format!("{{% set {value} = {lookup} %}}");
        let pattern = installed_pattern(is_version);
        let check = format!(r#"{{% if {value} is matching(pat="{pattern}") %}}"#);
        let yes = action(true, true);
        let no = action(true, false);
        let fallback = action(false, false);
        let end = "{% endif %}";
        let otherwise = "{% else %}";
        let inner = format!("{assign}{check}{yes}{otherwise}{no}{end}");
        let read = concat!(
            "{% set data = read_toml(path=vars.chrono_receipt) %}",
            "{% set digest = vars.chrono_receipt | hash_file(len=64) %}",
            r#"{% if digest != vars.chrono_snapshot %}{{ throw(message="Installed selection changed while reading") }}{% endif %}"#
        );
        if is_version {
            let file = format!("{{% if vars.chrono_selection %}}{read}{{% endif %}}");
            let has = format!(r#"{{% if data is defined and "{command}" in data %}}"#);
            format!("{file}{has}{inner}{end}{fallback}")
        } else {
            when_selected("SELECTED", &format!("{read}{inner}"), &fallback)
        }
    }

    #[test]
    fn installed_assets_use_the_verified_platforms() {
        let document: toml::Value = toml::from_str(installed_config()).unwrap();
        assert_eq!(
            document["vars"]["chrono_receipt"].as_str(),
            Some("{{ config_root }}/.chrono-harness/state/tool-selection/versions.toml")
        );
        assert_eq!(
            document["vars"]["chrono_request"].as_str(),
            Some("{{ config_root }}/.chrono-harness/installer/request.json")
        );
        assert_eq!(
            document["vars"]["chrono_selection"].as_str(),
            Some("{% if vars.chrono_snapshot %}{{ vars.chrono_receipt }}{% endif %}")
        );
        assert_eq!(
            document["vars"]["chrono_snapshot"].as_str(),
            Some(concat!(
                "{% if vars.chrono_receipt is exists %}",
                "{% set snapshot = vars.chrono_receipt | hash_file(len=64) %}",
                "{% set receipt = read_toml(path=vars.chrono_receipt) %}",
                r#"{% if "_chrono_pins_sha256" in receipt and "_chrono_request_sha256" in receipt %}"#,
                "{% set pins = read_file(path=vars.chrono_pins) | hash(len=64) %}",
                "{% set request = read_file(path=vars.chrono_request) | hash(len=64) %}",
                r#"{% if receipt["_chrono_pins_sha256"] == pins and receipt["_chrono_request_sha256"] == request %}"#,
                "{{ snapshot }}{% endif %}{% endif %}{% endif %}"
            ))
        );
        assert_eq!(
            document["vars"]["chrono_pins"].as_str(),
            Some("{{ config_root }}/.config/mise/conf.d/chrono-harness.toml")
        );
        let entries = document["tools"].as_table().unwrap();
        assert_eq!(entries.len(), 21);
        for (key, tool) in entries {
            let command = key.strip_prefix("http:").unwrap();
            let repository = match command {
                "chrono-cache" => "chrono-harness/chrono-harness-cache",
                "chrono-ci" => "chrono-harness/chrono-harness-ci",
                "chrono-diagnostics" => "chrono-harness/chrono-harness-diagnostics",
                "chrono-distribution" => "chrono-harness/chrono-harness-distribution",
                "chrono-harness" => "chrono-harness/chrono-harness-runner",
                "chrono-host-bootstrap" => "chrono-harness/chrono-harness-host-bootstrap",
                "chrono-host-release" => "chrono-harness/chrono-harness-host-release",
                "chrono-inputs" => "chrono-harness/chrono-harness-inputs",
                "chrono-instructions" => "chrono-harness/chrono-harness-instructions",
                "chrono-judge-ci" => "chrono-harness/chrono-harness-judge-ci",
                "chrono-judge-cost" => "chrono-harness/chrono-harness-judge-cost",
                "chrono-judge-filemap" => "chrono-harness/chrono-harness-judge-filemap",
                "chrono-judge-mixed" => "chrono-harness/chrono-harness-judge-mixed",
                "chrono-judge-projects" => "chrono-harness/chrono-harness-judge-projects",
                "chrono-judge-registration" => "chrono-harness/chrono-harness-judge-registration",
                "chrono-judge-routes" => "chrono-harness/chrono-harness-judge-routes",
                "chrono-judge-workflow" => "chrono-harness/chrono-harness-judge-workflow",
                "chrono-pr" => "chrono-harness/chrono-harness-pr",
                "chrono-test-git" => "chrono-harness/chrono-harness-test-git",
                "chrono-test-git-profile" => "chrono-harness/chrono-harness-test-git",
                "chrono-worktree" => "chrono-harness/chrono-harness-worktree",
                _ => panic!("unexpected selected tool {command}"),
            };
            let variable = format!("selected_{}", command.replace('-', "_"));
            assert_eq!(
                document["vars"][&variable].as_str(),
                Some(installed_field_expression(true, command, 0).as_str())
            );
            let selected = format!("vars.{variable}");
            let value = format!("{{{{ {selected} }}}}");
            let pin_tool =
                format!(r#"read_toml(path=vars.chrono_pins)["tools"]["http:{command}"]"#);
            let pinned_version = format!(r#"{{{{ {pin_tool}["version"] }}}}"#);
            let version = when_selected(&selected, &value, &pinned_version);
            assert_eq!(tool["version"].as_str(), Some(version.as_str()));
            let platforms = tool["platforms"].as_table().unwrap();
            assert_eq!(platforms.len(), 2);
            for (name, linux) in [("linux-x64", true), ("macos-arm64", false)] {
                let (suffix, index) = installed_asset(linux);
                let pin = format!(r#"{pin_tool}["platforms"]["{name}"]"#);
                let asset = format!(
                    "https://github.com/{repository}/releases/download/v{value}/{command}-{suffix}"
                );
                let pinned_url = format!(r#"{{{{ {pin}["url"] }}}}"#);
                let url = when_selected(&selected, &asset, &pinned_url);
                let checksum = installed_field_expression(false, command, index)
                    .replace("SELECTED", &selected)
                    .replace("PLATFORM", &pin);
                assert_eq!(platforms[name]["url"].as_str(), Some(url.as_str()));
                assert_eq!(
                    platforms[name]["checksum"].as_str(),
                    Some(checksum.as_str())
                );
            }
        }
    }

    fn roadmap_digest(source: &str) -> String {
        use sha2::{Digest, Sha256};
        Sha256::digest(source.as_bytes())
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect()
    }

    fn commit_oid(sha: &str) -> bool {
        sha.len() == 40
            && sha
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
            && !sha.bytes().all(|b| b == b'0')
    }

    fn truth_pins_match(publish: &str, offline: &str) -> bool {
        let mut revisions = publish.lines()
            .filter_map(|line| line.trim().strip_prefix("TRUTH_TOOLS_COMMIT: "));
        let Some(sha) = revisions.next() else { return false };
        let refs = |text: &str| {
            let lines: Vec<_> = text.lines().map(str::trim).collect();
            lines.windows(2)
                .filter(|pair| pair[0] == "repository: the-omega-institute/trureturing-harness-truth")
                .map(|pair| pair[1].strip_prefix("ref: ").unwrap_or("").to_owned())
                .collect::<Vec<_>>()
        };
        let actual = refs(offline);
        revisions.next().is_none()
            && refs(publish) == ["${{ env.TRUTH_TOOLS_COMMIT }}"; 2]
            && actual.len() == 1
            && same_truth_revision(sha, &actual[0], commit_oid(sha))
    }

    #[test]
    fn truth_publisher_and_offline_verifier_share_one_commit() {
        let (publish, offline) = truth_workflows();
        assert!(truth_pins_match(publish, offline));
        let sha = publish.lines().find_map(|line|
            line.trim().strip_prefix("TRUTH_TOOLS_COMMIT: ")).unwrap();
        let other = if sha.starts_with('1') { "2" } else { "1" }.repeat(40);
        assert!(!truth_pins_match(publish, &offline.replace(sha, &other)));
        assert!(!truth_pins_match(&publish.replace(sha, "dev"), &offline.replace(sha, "dev")));
        assert!(!truth_pins_match(publish, ""));
    }

    fn pinned_release_verifier(workflow: &str) -> Option<String> {
        let prefix = "        uses: chrono-harness/chrono-harness-host-release@";
        let mut used = None;
        let mut projected = String::with_capacity(workflow.len());
        for line in workflow.split_inclusive('\n') {
            let Some(reference) = line.strip_prefix(prefix) else {
                projected.push_str(line);
                continue;
            };
            let sha = reference.strip_suffix('\n')?;
            if !commit_oid(sha) || used.is_some_and(|other| other != sha) {
                return None;
            }
            used = Some(sha);
            projected.push_str(prefix);
            projected.push_str("PINNED\n");
        }
        used.map(|_| projected)
    }

    #[test]
    fn release_verifier_requires_one_pinned_revision() {
        let (_, workflow) = deployed_roadmap();
        let prefix = "        uses: chrono-harness/chrono-harness-host-release@";
        let original = workflow
            .lines()
            .find_map(|line| line.strip_prefix(prefix))
            .unwrap();
        let alternative = if original.starts_with('a') {
            "b".repeat(40)
        } else {
            "a".repeat(40)
        };
        let fixed = workflow.replace(original, &"c".repeat(40));
        let all = workflow.replace(original, &alternative);
        assert_eq!(
            pinned_release_verifier(&fixed),
            pinned_release_verifier(&all)
        );
        let one = fixed.replacen(&"c".repeat(40), &alternative, 1);
        assert!(pinned_release_verifier(&one).is_none());
        assert!(pinned_release_verifier(&workflow.replace(original, "stable")).is_none());
    }

    #[test]
    fn deployed_roadmap_matches_the_selected_template() {
        let (script, workflow) = deployed_roadmap();
        let script_hash = roadmap_digest(script);
        let pinned = pinned_release_verifier(workflow)
            .expect("expected one fixed chrono-host-release revision throughout the roadmap");
        let workflow_hash = roadmap_digest(&pinned);
        assert!(
            roadmap_matches(&script_hash, &workflow_hash),
            "roadmap.cjs or issue-roadmap.yml differs from the selected template"
        );
        assert!(!roadmap_matches("", &workflow_hash));
        assert!(!roadmap_matches(&script_hash, ""));
    }
    fn setup_matches(source: &str, instructions: bool) -> bool {
        let Ok(doc) = source.parse::<toml::Table>() else {
            return false;
        };
        let instruction_tool = doc
            .get("tools")
            .and_then(toml::Value::as_table)
            .is_some_and(|tools| tools.contains_key("http:chrono-instructions"));
        let Some(setup) = doc
            .get("tasks")
            .and_then(|tasks| tasks.get("harness-setup"))
            .and_then(toml::Value::as_table)
        else {
            return false;
        };
        if instruction_tool != instructions
            || setup.keys().any(|key| key != "run" && key != "description")
        {
            return false;
        }
        let commands: Vec<String> = match setup.get("run") {
            Some(toml::Value::String(one)) => vec![one.clone()],
            Some(toml::Value::Array(steps)) => {
                let Some(all) = steps
                    .iter()
                    .map(|value| value.as_str().map(str::to_owned))
                    .collect::<Option<Vec<_>>>()
                else {
                    return false;
                };
                all
            }
            _ => return false,
        };
        setup_sequence(&commands, instructions)
    }

    #[test]
    fn mise_installs_the_selected_tools_before_refreshing_instructions() {
        let original = mise_manifest();
        let selected = true;
        assert!(setup_matches(original, selected));
        assert!(!setup_matches(
            &original.replace(
                "sh .chrono-harness/install-tools.sh",
                "sh .chrono-harness/install-tools.sh --dry-run"
            ),
            selected
        ));
        assert!(!setup_matches(
            &original.replace(
                "[tasks.harness-setup]",
                "[tasks.harness-setup]\ndepends = ['other']"
            ),
            selected
        ));
        assert!(!setup_matches(
            &original.replace("sh .chrono-harness/setup-maintenance.sh", "true"),
            selected
        ));
        let install_only = "[tools]\n[tasks.harness-setup]\nrun = ['sh .chrono-harness/install-tools.sh', 'sh .chrono-harness/setup-maintenance.sh']";
        assert!(!setup_matches(
            "[tools]\n[tasks.harness-setup]\nrun = 'sh .chrono-harness/install-tools.sh'",
            false
        ));

        assert!(setup_matches(install_only, false));
        assert!(!setup_matches(install_only, true));
        let reverse = "[tools.'http:chrono-instructions']\n[tasks.harness-setup]\nrun=['mise exec -- chrono-instructions sync-rules --host-root .','sh .chrono-harness/install-tools.sh']";
        assert!(!setup_matches(reverse, true));
        let extra = "[tools]\n[tasks.harness-setup]\nrun = ['sh .chrono-harness/install-tools.sh', 'another-command']";
        assert!(!setup_matches(extra, false));
    }
}
