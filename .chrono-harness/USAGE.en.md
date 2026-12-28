# the-omega-institute/trureturing tool guide

[简体中文](USAGE.md)

Find components, repositories and examples in the [Chrono Harness project index](https://github.com/chrono-harness/chrono-harness-main).

Develop on `dev` and publish stable releases from `main`. Selected components: `cache`, `ci`, `diagnostics`, `distribution`, `harness`, `host-bootstrap`, `host-release`, `inputs`, `instructions`, `judge-ci`, `judge-cost`, `judge-filemap`, `judge-mixed`, `judge-projects`, `registration`, `judge-routes`, `judge-workflow`, `pr`, `test-git`, `worktree`, `verus`.

[Contribution guidelines](https://github.com/chrono-harness/chrono-harness-instructions/blob/dev/docs/contributing.md)


On first checkout, run `mise trust` and `mise run harness-setup`. The default installation policy is `pinned`. The [pinned recipe](../.config/mise/conf.d/chrono-harness.toml) lists the fixed versions. Set individual commands to stable, preview or an exact tag in the Copier answer `tool_versions`. To override the selection once, run `CHRONO_TOOL_CHANNEL=preview mise run harness-setup`. You can also use `stable` or an exact `v` tag. Run setup without the override to restore your saved choices. CI uses the same settings via `sh .chrono-harness/install-tools.sh` on branches, tags and detached commits.



When setup needs GitHub release metadata, it uses the supplied CI credentials or your existing `gh` login for github.com. Check it with `gh auth status --hostname github.com`. Without credentials, public queries share GitHub's anonymous rate limit. Keep tokens out of template answers and version files.


The [root manifest](instructions/manifest.json) selects the complete default Chrono guide followed by the trureturing rules from the [catalog](instructions/catalog.json). It generates only `CLAUDE.md`. `AGENTS.md` is its relative alias. Edit the Markdown file for the corresponding `project.*` rule. Links resolve from the generated guide at the repository root. Run `mise exec -- chrono-instructions generate --host-root .` and commit the sources and guide together. `mise run harness-setup` runs the same generator after installing the tools.

The shared text and sections come from the pinned Chinese guide. On upgrade, use `mise exec -- chrono-instructions publish-rules --locale zh-CN` for the published text and `mise exec -- chrono-instructions init --host-root <empty-directory> --locale zh-CN` for the default layout. Review the changes and update the catalog and manifest together. Keep project exceptions and license notices. Local catalogs exclude `sync-rules`. Check the setup and test commands after template updates.

At compile time, `mise run harness-rust` applies a Verus-verified function to the actual root file. Generator delimiters enclose two nonempty sections. Only the project section, from the first `# trureturing` heading through its final newline, has a 32 KiB limit. In the `test:host-installation` plan, `test.installation-commands` uses a shell mock to verify arguments, output and failure propagation. The installer's production check `verify.host-installation` requires `jq` on `PATH`. It runs `sh .chrono-harness/check-installation.sh` and verifies the single output, registered sources, published IDs, text, order and rendered default sections. It regenerates the guide from an empty file in isolation and compares the bytes. Reviewers check project semantics and command validity. Mathematical statements follow the project's Lean verification and freeze procedures.


On the primary checkout, setup installs user maintenance every 7200 seconds from the committed Worktree pin. CI and linked checkouts skip installation. Commit new maintenance files before running setup again. After 21600 continuous idle seconds, eligible managed checkouts are preserved on local branches under `retained/` before removal. Active or uncertain work stays protected.

Set `CHRONO_WORKTREE_TIMER=off` on setup to skip timer installation. To stop an existing timer, run `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree` in the primary checkout. Keep the variable set on future setup runs.

For several repositories, choose a Worktree installer and pinned worker that support `--scope`. On a trusted primary, run `CHRONO_WORKTREE_SCOPE=/absolute/scope.json mise run harness-setup`. Keep the file local and under your control. With no selection a fresh installation maintains this clone alone.

Start with `{"schema":"chrono-worktree-scope/v1","roots":["/work/projects"],"owners":[]}` and replace the example directory. This records inventory only. To authorize maintenance, [register trusted primary checkouts](https://github.com/chrono-harness/chrono-harness-worktree#readme) and include their linked checkout locations. Review `maintenance_scope`, errors and each owner's original receipt. Uninstall before changing the scope or returning to single-clone maintenance.

To remove the managed policy and installation files as well, finish outstanding work and update Copier with `-d worktree_maintenance=false`.

From the root of a linked worktree enrolled under this cleanup policy, write reproducible research CLI briefs, drafts, reports and logs to `build/research-tmp/`. Keep that path absent in the primary checkout. A primary checkout enrolled under `main_cache_only` can select a registered disposable path that is absent at enrollment. Keep existing primary scratch, user originals, active drafts and evidence still needed outside that path. After the task is complete and all readers and writers have exited, the existing Worktree lifecycle reclaims the directory when its disposal conditions are met.

Start new tasks from `dev` once this policy is delivered. Existing linked worktrees continue under the committed policy bound to their enrollment. To migrate an enrolled tree, first commit the matching cleanup policy and exact untracked artifact registration in that tree. Wait for all users of the tree to exit and reconcile pending handoffs. Then run `mise exec -- chrono-worktree migrate --path <tree>` from the target checkout root to adopt its own committed policy. Native migration requires the exact registration at the target's committed `HEAD` even if the directory is absent. Leave older `HEAD`s that lack this registration on their current policy.

When updating with Copier, check that both platform registries and the cleanup policy retain the exact path.





Run project checks with `mise run harness-check`.


To check a specific PR on GitHub, run `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA`. PR commands include a short local reminder on stderr when relevant.


## Check changed files

Use `mise run harness-rust` after setup. The `rust-verification` job runs it on every PR and push covered by the existing CI workflow. The `required` job rejects a missing or failed result. This command compares Git's Rust paths with the shared FILEMAP entries, checks production contracts and runs Verus for the registered roots.

The [FILEMAP](FILEMAP.json) reads both [host paths](filemap.trureturing.json) and [tool paths](filemap.template.json). It expands seven non-Rust content selectors against the fixed Git tree. Register each Rust file explicitly, including tests. Keep the [native registry](../Meta/FILEMAP.toml) in ordinal path order.

Run `mise run harness-check` on a committed candidate created by `chrono-worktree start` from a base containing the same harness configuration. Existing checkouts without an origin receipt cannot run the full local check. Preserve them. The GitHub detector uses branch publication history. Omit local origin receipts from PR descriptions. The host uses `lane/` for delivery and `integration-` for integration.

For a semantic change, create an integration worktree from the configured checkout. Set `name` to a new task name and `destination` to a new absolute path outside the checkout. Run setup there, commit the candidate and run `mise run harness-check` to produce integration evidence.

```sh
mise exec -- chrono-worktree start --host-root . --config .chrono-harness/worktree.json \
  --kind integration --name "$name" --path "$destination"
```


To change language in a clean checkout, run the command below and select English or Simplified Chinese. Commit the generated files and answers together.

```sh
uvx --from copier==9.19.1 copier update --vcs-ref :current: --answers-file .chrono-harness/template-answers.yml --skip-answered --ask language
```


## When Verus starts but Z3 does not

The template supports the Z3 solver bundled with the pinned Verus package. `verus --version` can succeed even when the system cannot load Z3. On Linux x86_64, the Z3 shipped with Verus `0.2026.12.06.d8ac11a` needs glibc and libstdc++ providing `GLIBC_2.38` and `GLIBCXX_3.4.32`, respectively. Check the runtime on both your machine and the CI runner.

Open the report printed by `mise run harness-check`. Find the failed Verus operation (for example, `verify.host-adapters`) and read its original `stderr` under `.chrono-harness/state/`. The generated check does not forward `VERUS_Z3_PATH` from your shell. If the loader reports missing libraries for Z3, use a compatible OS image with those libraries. The template has no custom solver path option. Keep environment isolation and the pinned package intact.

Rerun the same check on the same source and confirm that the proof actually ran, succeeded and verified the expected items. A skipped operation or zero verified items cannot confirm recovery.



<a id="rust-contracts"></a>

## Rust production contracts

State each observable business decision in an `ensures` clause on the function the application calls. For an external boundary, place `// verus-boundary <sha256> <reason>` immediately above the function. Use the source digest in the diagnostic and describe the external operation covered by its behavior test.

Register each production source with its proof root and operation in FILEMAP. Schedule that root in the owning test plan with both `--no-cheating` and `--no-external-by-default`. The registration judge checks source and plan coverage. The scheduled Verus operation proves the postcondition.

The fixed Git tree for `reserved_files` comes from the candidate commit. For first adoption and registration changes, schedule `validate.rust-contracts` with the whole-host arguments in [projects.json](projects.json).

```json
["rust-contracts", ".chrono-harness/config.json", "--candidate", "{candidate}"]
```

For a Rust unit, insert the production project or script ID before `--candidate`. Use `chrono-judge-registration` in the unit test plan and link each production source to that plan with a `test-execution` edge. The runner supplies `{candidate}`. For a direct local check, use the full commit ID printed by `git rev-parse HEAD`.
