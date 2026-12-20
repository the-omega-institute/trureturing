# the-omega-institute/trureturing tool guide

[简体中文](USAGE.md)

Find components, repositories and examples in the [Chrono Harness project index](https://github.com/chrono-harness/chrono-harness-main).

Develop on `dev` and publish stable releases from `main`. Selected components: `cache`, `ci`, `diagnostics`, `distribution`, `harness`, `host-bootstrap`, `host-release`, `inputs`, `instructions`, `judge-ci`, `judge-cost`, `judge-filemap`, `judge-mixed`, `judge-projects`, `registration`, `judge-routes`, `judge-workflow`, `pr`, `test-git`, `worktree`, `verus`.

[Contribution guidelines](https://github.com/chrono-harness/chrono-harness-instructions/blob/dev/docs/contributing.md)


On first checkout, run `mise trust` and `mise run harness-setup`. The default installation policy is `pinned`. The [pinned recipe](../.config/mise/conf.d/chrono-harness.toml) lists the fixed versions. Set individual commands to stable, preview or an exact tag in the Copier answer `tool_versions`. To override the selection once, run `CHRONO_TOOL_CHANNEL=preview mise run harness-setup`. You can also use `stable` or an exact `v` tag. Run setup without the override to restore your saved choices. CI uses the same settings via `sh .chrono-harness/install-tools.sh` on branches, tags and detached commits.



When setup needs GitHub release metadata, it uses the supplied CI credentials or your existing `gh` login for github.com. Check it with `gh auth status --hostname github.com`. Without credentials, public queries share GitHub's anonymous rate limit. Keep tokens out of template answers and version files.


Refresh the root guide with `mise run harness-setup`. In `.chrono-harness/rules.json`, select `all` with optional `exclude`, `only` with `include`, or `off` to disable inheritance.


On the primary checkout, setup installs user maintenance every 7200 seconds from the committed Worktree pin. CI and linked checkouts skip installation. Commit new maintenance files before running setup again. After 21600 continuous idle seconds, eligible managed checkouts are preserved on local branches under `retained/` before removal. Active or uncertain work stays protected.

Set `CHRONO_WORKTREE_TIMER=off` on setup to skip timer installation. To stop an existing timer, run `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree` in the primary checkout. Keep the variable set on future setup runs.

To remove the managed policy and installation files as well, finish outstanding work and update Copier with `-d worktree_maintenance=false`.





Run project checks with `mise run harness-check`.


To check a specific PR on GitHub, run `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA`. PR commands include a short local reminder on stderr when relevant.


## Check changed files

After setup, commit the synchronized guides and host files. On a parentless first commit, `mise run harness-check` inventories the tracked files against the host registries. For subsequent changes, create your worktree with `chrono-worktree start`, commit the change and run the same check there. The report includes registration, filemap, projects, routes, cost, mixed and workflow. Changes to the installer, tool selection or its proof select `test:host-installation`. Results and operation receipts are under `.chrono-harness/state/`.

In [worktree.json](worktree.json), `check_inputs.roles` assigns `delivery` to `feature/` and `integration` to `integration/`. If a change requires integration, a delivery check still needs valid integration evidence.

If an existing feature worktree records `run_kind: integration` in `.chrono-harness/state/origins/current.json`, keep the worktree, uncommitted and untracked files, and original reports. Leave the origin record intact. Once the updated configuration lands on the development branch, use `chrono-worktree start` with a new name and path. Transfer only your changes, commit them, and rerun `mise run harness-check`. Verify the changes and results before retiring the old worktree.

The generated `.chrono-harness/ci/github.json` uses a local worktree record by default. After the local check, run `mise exec -- chrono-ci worktree-origin --context .chrono-harness/state/local/context.json` and put its output on the first line of your PR description. If the host sets `full_contexts.worktree_origin.source` to `github-branch-publication`, open the PR with a description of the change and its checks. The detector reads the branch history from GitHub and rejects local worktree records in that mode.

Register project files, owners and test dependencies in `.chrono-harness/FILEMAP.json` and executable commands in `.chrono-harness/projects.json`. The check reports the path of each unregistered new file.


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

The generated plan runs `validate.rust-contracts` on registry changes. When registering a Rust unit, add an action using tool `chrono-judge-registration` and argv `["rust-contracts", ".chrono-harness/config.json", "UNIT"]` to its test plan. Replace `UNIT` with its production project or script ID. Bind production sources to that plan through test-execution edges. On first adoption and when changing project or source registrations, schedule the whole-host form with argv `["rust-contracts", ".chrono-harness/config.json"]`. Hosts with custom checks own these registrations. Run the repository's normal local and CI check.
