# Contributing

trureturing develops a scientific method for AI to discover truth and use
checked results to guide further inquiry. Help turn a precise question into
a result that others can check and reuse: through examples, counterexamples,
proofs, clearer explanations or useful tools. The
[vision and research guide](VISION.md) connects the current mathematical
subjects to this purpose and the open research directions.

You do not need to write a new proof to make a useful contribution. Public-facing
documentation defaults to English.

[Project entrance](../README.md) ·
[Choose a starting point](#choose-a-starting-point) ·
[Branch, PR and Issue format](#branch-pr-and-issue-format) ·
[Repository rules](../AGENTS.md) · [Working map](../agents/CONTEXT.md) ·
[Specification](develop/spec/golden-ledger-repo-spec.md)

## Adopting a tools release

The host selects each component from its own mise configuration under `Meta/`
or `.config/mise/conf.d/`. Follow the Make target to its configuration and
check the component release, source revision and asset digests there. Test the
host command before and after rolling back that component. Agent scripts use
the [agent scripts release](../Meta/agent-scripts/mise.toml).

On macOS arm64 and Linux x86_64, run `mise exec http:chrono-pr -- chrono-pr --help`
to see the PR commands provided by the [pinned release](../.config/mise/conf.d/chrono-pr.toml).

## Choose a starting point

- **Connect a question to a research direction.** Use the
  [research directions](VISION.md#research-directions) to identify an observation, missing relation
  or reusable lemma that could advance an existing line. State what would
  support or refute the proposed step, search the library first, and explain
  what the result would enable next. New evidence should also update the
  relevant explanation; preserve the distinction between a philosophical
  commitment, a model, an experiment and a checked theorem.
- **Read and explain.** Follow a [README example](../README.md#three-places-to-look)
  from explanation to Lean statement. Clarify terminology, fix a link or improve
  a translation while preserving the result's assumptions and scope.
- **Reproduce.** Run the [WDigits example](../README.md#first-run). For an
  experiment, follow its own instructions and report the input, environment and
  output. A computed sample and a theorem answer different questions.
- **Fix.** Bring a minimal reproduction of a build failure, misleading
  explanation or tool defect. A small, focused fix is a useful first PR.
- **Explore.** Start from a [problem dossier](../Problems/) or
  [open frontier task](../D5/X_Frontier/), state the exact missing fact, and
  search for existing results before writing a proof.

Follow the [Issue guidance](#issues) to report a problem, propose a change or ask
a question.

## Branch, PR and Issue format

### Issue and PR bodies

Aim for **500 characters or fewer per Issue** and **800 characters or fewer per PR**
when writing or editing. Count Unicode code points in the final Markdown body,
including whitespace, links, hidden comments and the required agent event.
Count each line break as one LF and exclude the title. Authors and reviewers apply these
[targets](../CLAUDE.md#52-工件产地与独立性披露) without a CI check.

Delete template hints, unused sections and repeated background. Link the planning
Issue from the PR. Use durable links for extra detail. Exceed the target
only for required fields or evidence readers need to verify the result.

Start both bodies with the skills used (or none), contributors and roles,
including AI assistance and model families, and the scope of firsthand checks.
Identify reviewer reports separately. Give the review method, votes and how
disagreements were resolved, or state that you self-checked. For agent sessions,
include `claude --resume <id>` or `codex resume <id>`. Append new sessions on
handoff and keep earlier entries.

### Branch names

Use `lane/<kind>/<task-slug>` for new implementation branches. Write the slug
as short, descriptive, lowercase words joined by hyphens. An existing Issue
number can go at the end, as in `lane/governance/fix-cache-diagnostics-123`.
Use the kind that matches the primary change.

| Kind | Primary change | Example |
| --- | --- | --- |
| `math` | Lean proofs, Blueprint or escape registration | `lane/math/petz-hessian-bound` |
| `theory` | Theory material maintained in this repository | `lane/theory/observer-ledger-notation` |
| `governance` | Documentation, tooling, CI or repository policy | `lane/governance/github-contribution-format` |

Start an implementation branch in a suitable linked worktree from fresh upstream
`dev`. Push
revisions for the same change to the branch behind its existing PR. Start a new
topic branch for independent work. [Your first change](#your-first-change)

### Pull requests

Write the title as `type(scope): action and result`, for example
`docs(contributing): standardize GitHub contribution formats`. Use an imperative
verb and a short lowercase scope that names the affected area. PR types are
`math`, `theory`, `docs`, `feat`, `fix`, `perf`, `refactor`, `test`, `ci` and
`chore`. Ordinary contributions target `dev`. Release PRs follow the `main`
release workflow.

After the [shared fields](#issue-and-pr-bodies), state the result, its purpose,
source and dependencies. For theory, give the literature context and claim limits.
Report verification scope, commands, exit codes, relevant failures and open cases.
Check the statement about previously closed results only when it holds.
If a result was overturned, identify it and link the correction.
[PR template](../.github/PULL_REQUEST_TEMPLATE.md)

For each new Lean declaration, give `proof_shape`, `escape_witness`,
`admission_basis` and `utility` under CLAUDE.md §§3.2–3.3. For
`open-problem-resolution`, link the preregistration Issue. For computational
results, include `question_answered` with its preregistration and
`dominating_theorem_search` with scope, method and result. For freeze or
coverage work, give the operation, `source_id`, atom → GID mapping (or no atom)
and frozen state path or state transition under §4.7.

For every change that will reach `dev`, open or complete a planning issue before
implementation. Describe the problem, proposed change and verifiable acceptance
criteria. Give each criterion its own `- [ ]` checkbox. Draw the affected
architecture or workflow before and after the change in ASCII. Any language
is welcome. Link the issue in the final PR and check the criteria for that
delivery before merging. Use `Refs #123` for a related or
partial change and `Closes #123` for a full resolution. The `Closes` keyword
takes effect at merge when the PR targets the base repository's default branch
(`dev` here). For an Issue in another repository, use `Refs owner/repo#123` or
`Closes owner/repo#123`.

### Issues

Search existing Issues and PRs before filing. Continue a matching active Issue
and use its related PR when one already covers the change. Use the common Issue
template for reports, proposals and questions.
[Issue chooser](https://github.com/the-omega-institute/trureturing/issues/new/choose)

File host integration and pin changes here. For tool implementations and tests,
follow the Make target or workflow to the component's release URL or checkout.
File the issue in that repository and include the pinned revision. For example,
current admission belongs to [Harness CI](https://github.com/the-omega-institute/trureturing-harness-ci),
the report worker to [Harness Lean](https://github.com/the-omega-institute/trureturing-harness-lean),
Scribe to [Harness Scribe](https://github.com/the-omega-institute/trureturing-harness-scribe)
and Truth publication to [Harness Truth](https://github.com/the-omega-institute/trureturing-harness-truth).

Route theory sources, intake and coverage to the theory source repository. Lean
formalization and its Blueprint belong here. Link related changes across
repositories. [Theory source repository](https://github.com/the-omega-institute/trureturing-source-theories/tree/dev)

Write ordinary Issue titles as `type(scope): concrete symptom, proposal or question`.
Use `bug`, `proposal` or `question`, for example
`bug(ci): FILEMAP misses a newly added template`. Research tracking uses the
existing `Preregister: <exact target>` and `Research unit: <exact target>` titles
and the relevant research workflow's body fields.
[Research workflow](../skills/autonomous-research/SKILL.md#3-preregister-probes-and-choose-one-unit)

When preparing a research assignment, use the brief for the work being assigned. [Probe brief](probe-brief.md) · [Implementation brief](implementation-brief.md) · [Deposit brief](deposit-brief.md)

After the [shared fields](#issue-and-pr-bodies), identify the affected path,
declaration or workflow.
For a bug, include the commit, environment, smallest reproducing command or input,
expected behavior and observed output or exit code. For a mathematical mismatch,
quote the statement and identify a missing hypothesis or give a counterexample.
For a proposal, state the desired outcome and how to verify it. For a question,
state the exact point that needs an answer. Keep essential diagnostics in the
body and link to durable sources, such as a file at a specific commit, for details.
Keep the body current when editing it. Research and audit Issues retain their
required statements, evidence and acceptance criteria.
[Issue body and updates](../CLAUDE.md#53-issue-留痕的判决节点)

Before implementing or delegating the work, record your claim on the matching
Issue with the current facts and proposed action. A comment is enough. Correct
invalidated premises promptly. Update the Issue when new evidence changes the
diagnosis or the chosen action, and before changing frozen or protected state.
Comments should add evidence or a decision, so skip routine status updates.

Close a question with the actual answer. If a PR merged into `dev` resolves
only part of an Issue, link the PR, record the remaining scope and keep the
Issue open. For a full implementation, record the PR merged into `dev`, its
merge SHA and the verified result of the first applicable `dev` push, then
close the Issue. If GitHub closes it at merge, add the push result once verified.
[Open a pull request](#open-a-pull-request)

## Use Claude Code or Codex

Choose either client: follow the official [Claude Code setup](https://code.claude.com/docs/en/setup)
or [Codex CLI setup](https://learn.chatgpt.com/docs/codex/cli) to install and sign
in. Open the checkout as your client's workspace, or, in a terminal, change to
the checkout directory and start `claude` **or** `codex`. You need only one.
If you have not cloned the repository yet, follow the clone commands in the
README's [First run](../README.md#first-run); source exploration does not require
the build step.

Ask the agent to read [AGENTS.md](../AGENTS.md), [README.md](../README.md) and
this guide. In this repository, `AGENTS.md` points to `CLAUDE.md`; both names
lead to the same generated rules. Edit the [registered sources](../.chrono-harness/USAGE.en.md)
under `.chrono-harness/instructions/`, then run
`mise exec -- chrono-instructions generate --host-root .` and commit the root guide
with its sources.
Those rules select [formal-thinking-and-answer](../skills/formal-thinking-and-answer/SKILL.md)
as the default thinking and answering workflow; you do not need to invoke it explicitly.
Work that produces or checks proofs needs the [build prerequisites](#prerequisites).
Client access, build tools, network search and independent review services
depend on your environment; the repository skills do not install them.

### Choose a skill for the question

[skills/](../skills/) is the canonical source. The existing `.claude/skills`
and `.codex/skills` directories are aliases to it. Discovery varies by client;
the portable way to use a skill is to ask the agent to read its canonical
`SKILL.md` explicitly. For example, paste this into the **client conversation**:

> Read skills/formal-thinking-and-answer/SKILL.md and use it to examine whether knowing every part determines the whole, making the assumptions and unresolved questions explicit.

- **[formal-thinking-and-answer](../skills/formal-thinking-and-answer/SKILL.md)**

  A mathematical, philosophical or conceptual question: “Does knowing every part
  determine the whole?”

  Reasons from repository results, uses formal checking where applicable, and
  returns an ordinary answer with its assumptions and unresolved boundaries;
  can create and retain scoped formal artifacts under repository rules.

- **[codex-formalize](../skills/codex-formalize/SKILL.md)**

  One existing open digestion atom: “Work on atom `<atom-id>`, reusing results
  first.”

  Searches for reusable results first, then works on formalization or settlement
  of that source claim; a new theorem or closure is not guaranteed.

- **[codex-theory-ingest](https://github.com/the-omega-institute/trureturing-source-theories/blob/dev/skills/codex-theory-ingest/SKILL.md)**

  Externally authored material: “Ingest the document at `<path>` from
  `<source-URL>` under `<license>`.”

  Brings reference input through the digestion workflow into open formalization
  atoms; ingestion is not proof.

- **[theory-volume-template](https://github.com/the-omega-institute/trureturing-source-theories/blob/dev/skills/theory-volume-template/SKILL.md)**

  Your own volume: “Draft a new volume on `<topic>`,” or “Append to
  `<volume-path>` while preserving existing atoms.”

  Structures the volume for digestion while preserving existing atoms; use this
  for authoring and appending, and the ingest skill for externally authored material.

A digestion atom is a source claim tracked by the repository's ingestion
workflow. Replace the placeholders with your actual input; each linked skill
contains the full workflow. A skill guides the work; [repository rules](../AGENTS.md), the
[specification](develop/spec/golden-ledger-repo-spec.md) and actual checks govern
what can be claimed or admitted.

If the skill appears in your client's list, [Codex](https://learn.chatgpt.com/docs/build-skills)
lets you select it with `/skills` or mention it as `$formal-thinking-and-answer`;
[Claude Code](https://code.claude.com/docs/en/skills) uses `/formal-thinking-and-answer`.
Substitute another listed skill name for the other workflows. These are client
inputs, not shell commands. Current Codex documentation describes repository
discovery under `.agents/skills`; do not assume this checkout's `.codex/skills`
alias is automatically discovered. Explicitly reading the canonical file
works without copying skills or changing global configuration.

### Take an exploration into a contribution

Give your agent a precise task, such as clarifying one explanation against its
linked source or reproducing a mismatch. Documentation and typo fixes do not
need a mathematical skill. A contribution request you can paste:

> Read AGENTS.md and docs/CONTRIBUTING.md, then clarify one README example against its linked source in an isolated worktree, preserve its assumptions and scope, check the changed documentation and prepare the diff for independent review and a PR to dev.

1. Define the expected improvement using [Choose a starting point](#choose-a-starting-point)
   and read the linked rules before editing.
2. Follow [Your first change](#your-first-change) to reuse a suitable linked worktree
   or create one when isolation is needed;
   open that directory as the agent's workspace for the contribution.
3. [Edit the owning source](#edit-the-owning-source), run
   [focused validation](#check-your-change), and arrange independent review of
   the actual diff. Ask the agent to distinguish checks it ran from unmet
   prerequisites or unverified claims.
4. Follow [Open a pull request](#open-a-pull-request) to target `dev` and inspect
   the required remote checks. Local checks and an agent's confidence do not
   replace those results or independent review.

## Prerequisites

Reading the source and book needs no local toolchain. For local work, use Git,
Make and Bash, with these tools on `PATH`:

- [elan](https://github.com/leanprover/elan#installation), which selects
  Lean from [lean-toolchain](../lean-toolchain). Mathlib is declared in
  [lakefile.toml](../lakefile.toml), with resolved dependencies in
  [lake-manifest.json](../lake-manifest.json).
- [.NET SDK](https://dotnet.microsoft.com/en-us/download),
  selected by [global.json](../global.json) using its declared roll-forward
  policy. The
  repository's Lean wrapper also uses .NET.
- **Python 3.12+** as `python3` for CI/local checks scripts, which import
  standard-library `tomllib`.

The shell examples below use macOS/Linux conventions. Install the SDK version
specified in [global.json](../global.json), even when its roll-forward policy
allows a newer installed SDK: integration fixtures also exercise exact version
selection. A runtime alone is insufficient.
Check `dotnet --version`, `lean --version` and
`python3 --version` from the checkout. Dependency downloads need network access;
individual experiments may have additional prerequisites.

For formalization, use mise and run `make formalization-setup` at the root of the
selected linked worktree. This installs the Lean build runtime and Reg interface
inventory selected by that commit. Scoped builds and later operations resolve
their own pins. [Formalization setup](../skills/codex-formalize/SKILL.md#0-establish-the-environment-and-isolation)

### Test a single project

From the repository root, set `project` to a name in the table and run the
published tests against your checkout. For example, to test configuration:

```sh
project=StrataLint.Configuration.Tests
make test-project TEST_PROJECT="tools/tests/$project/$project.csproj"
```

The command runs the whole project by default. Append `TEST_FILTER='…'` to
the Make command to select cases. Use the exact repository-relative project
path. Absolute paths, solution files, unsupported projects, missing components
and filters that match no tests fail without falling back to the Tools bundle.

| Area | Project | Notes |
| --- | --- | --- |
| Test evidence | `StrataLint.TestEvidence.Tests` | |
| Engineering | `StrataLint.Engineering.Tests` | |
| Configuration | <a name="test-the-configuration-project"></a>`StrataLint.Configuration.Tests` | |
| Runtime | <a name="test-the-runtime-project"></a>`StrataLint.Runtime.Tests` | |
| File map | <a name="test-the-filemap-project"></a>`StrataLint.FileMap.Tests` | Reads `Meta/FILEMAP.toml` and its included policies. |
| File registrations | <a name="test-the-repositoryfilemap-project"></a>`StrataLint.RepositoryFileMap.Tests` | Includes Reg paths and CI check materials. |
| Repository policy | <a name="test-the-repositoryconfiguration-project"></a>`StrataLint.RepositoryConfiguration.Tests` | Includes routing. |
| Rules | <a name="test-the-rules-project"></a>`StrataLint.Rules.Tests` | |
| Engine | <a name="test-the-engine-project"></a>`StrataLint.Engine.Tests` | |
| Repository contract | <a name="test-the-repositorycontract-project"></a>`StrataLint.RepositoryContract.Tests` | |
| Resource observation | <a name="test-the-resourceobservation-project"></a>`StrataLint.ResourceObservation.Tests` | |
| Repository topology | <a name="test-the-repositorytopology-project"></a>`StrataLint.RepositoryTopology.Tests` | |
| Report supervisor | <a name="test-the-reportsupervisor-project"></a>`StrataLint.ReportSupervisor.Tests` | |
| Instructions | <a name="test-the-instructioncontract-project"></a>`StrataLint.InstructionContract.Tests` | |
| Cache | <a name="test-the-cache-project"></a>`StrataLint.Cache.Tests` | |
| Native cache | <a name="test-the-cachenative-project"></a>`StrataLint.Cache.Native.Tests` | |
| Release cache | <a name="test-the-cacherelease-project"></a>`StrataLint.Cache.Release.Tests` | |
| Playbooks | <a name="test-the-playbookscript-project"></a>`StrataLint.PlaybookScript.Tests` | |
| Declared templates | <a name="test-the-declaredtemplate-project"></a>`StrataLint.DeclaredTemplate.Tests` | |
| CLI integration | <a name="test-the-cliintegration-project"></a>`StrataLint.CliIntegration.Tests` | |
| Lean reports | <a name="test-the-leanreportscript-project"></a>`StrataLint.LeanReportScript.Tests` | |
| Worktrees | <a name="test-the-worktreecontract-project"></a>`StrataLint.WorktreeContract.Tests` | |
| Truth | <a name="test-the-truth-project"></a>`Trureturing.Truth.Tests` | Published by Scribe. |
| Lean cache | <a name="test-the-leancachescript-project"></a>`StrataLint.LeanCacheScript.Tests` | |
| Architecture | <a name="test-the-architecturetests-project"></a>`StrataLint.ArchitectureTests` | Uses a [separate Admission pin](../Meta/architecture-test-project/mise.toml). |
| Workflow scripts | <a name="test-the-workflowscript-project"></a>`StrataLint.WorkflowScript.Tests` | The historical suite exits nonzero with 23 failures. |
| Scribe | <a name="test-the-scribe-project"></a>`StrataLint.Scribe.Tests` | Install the Rust compiler described below first. |
| Scripts | <a name="test-the-scripttests-project"></a>`StrataLint.ScriptTests` | The historical suite exits nonzero with eight failures. |
| Core | <a name="test-the-coretests-project"></a>`StrataLint.Tests` | 1,737 cases. Preserves the source test exit status. |
| Lean | <a name="test-the-lean-project"></a>`StrataLint.Lean.Tests` | 111 cases. Preserves the source test exit status. |

Scribe's release tests compile the embedded manifest verifier. Run
`rustup toolchain install 1.95.0 --profile minimal` before testing the renderer.
After an intentional Markdown renderer change, check out the Scribe repository
at the [pinned tag](../Meta/scribe-test-project/mise.toml) and run
`make -C tools update-renderer-contract` there. Review the new expected digest
alongside the renderer change.

### Test the full managed solution

Run these commands from the root of the host checkout whose fixture inputs
you want to test. The external checkout contains that revision's
`Meta/` registry, instructions, Lean inputs and Git history. The setup copies staged and unstaged changes and untracked source files. The test command
reads the full solution from a [fixed Git pack](https://github.com/the-omega-institute/trureturing-harness-ci/blob/f1ceff4fe2efb27360f9de5ec189a530ef1e4048/solution-source/README.md#whole-repository-filemap-check-for-the-contributor-solution).
The pack contains the #213 source with YamlDotNet 18.1.2 and its matching locks.
The Lean build lock tests copy the host manifests and toolchain into their
temporary repositories and isolate Git discovery, mise state and shims.
The pack includes a test registry at `Meta/engineering-projects.json` beside
`tools/`. It registers the solution's `StrataLint.HeaderScript.Tests` project.
The setup verifies this file and uses it only in the private checkout when
HEAD, the index and the working file match the original 52-project registry.
Local edits and other registries pass through to the tests unchanged.
Use Rust 1.99.1 and Cargo to build the FILEMAP check with its locked dependencies.
The check verifies the host and tool revisions and the original FILEMAP inputs
before applying 327 registrations in the private checkout. It runs
`make -f Makefile filemap-conform` across the entire repository and then
runs the full managed solution in that same checkout. Start in a clean
shell without test filters, inherited results or Git repository overrides.
To roll back, restore the complete preparation and test commands for
`solution-source-v0.1.0-alpha.8.pr.915` in a new private checkout.
The host's Report inputs and all other package versions stay unchanged. Verify the pack digest
before opening it in a private bare repository. The commit is the shallow
boundary because the pack excludes parent history.
The external checkout's Git index records the selected tools so the architecture
tests can enumerate their source files. The nested report preparation uses that same
source to build native Lean evidence for the selected host. Its revision is recorded
inside this temporary Git checkout. Prepare its Reg inputs with the workspace
component pinned by the host. On macOS ARM64 and Linux x86-64, the nested
compiler tests also invoke the host's pinned Distribution installer.
Check `python3 --version` in the calling shell as well as inside mise. If
macOS selects the Xcode Python without `tomllib`, put Python 3.12 or newer
on `PATH` and set `MISE_PYTHON_VERSION=3.12.16` for nested mise commands.

```sh
source_url=https://github.com/the-omega-institute/trureturing-harness-ci/releases/download/solution-source-v0.1.0-alpha.9.pr.914/tools-213.pack
source_sha256=8c68e6d7b89d3fcc8f779e77b164bba516a15b2a90cc8c5643cc834f69e694f6
tools_revision=b4a330775e37a79d57610976645c00defd86e5cb
(
  if test -n "${GIT_DIR+x}${GIT_WORK_TREE+x}${GIT_INDEX_FILE+x}" ||
     test -n "${GIT_COMMON_DIR+x}${GIT_OBJECT_DIRECTORY+x}${GIT_ALTERNATE_OBJECT_DIRECTORIES+x}" ||
     test -n "${GIT_CONFIG_COUNT+x}${GIT_CONFIG_PARAMETERS+x}${GIT_NAMESPACE+x}" ||
     test -n "${GIT_SHALLOW_FILE+x}${GIT_QUARANTINE_PATH+x}${GIT_PREFIX+x}"; then
    echo "Unset Git repository overrides before preparing the private solution." >&2
    exit 2
  fi
) &&
  host_revision=$(git rev-parse HEAD) &&
  solution_checkout=$(mktemp -d "${TMPDIR:-/tmp}/trureturing-solution.XXXXXXXX") &&
  git clone --quiet --local --no-checkout . "$solution_checkout" &&
  git -C "$solution_checkout" checkout --quiet --detach "$host_revision" &&
  git diff --cached --binary --no-ext-diff --no-textconv HEAD -- . > "$solution_checkout/.git/index.patch" &&
  git -C "$solution_checkout" apply --allow-empty --index .git/index.patch &&
  git diff --binary --no-ext-diff --no-textconv -- . > "$solution_checkout/.git/worktree.patch" &&
  git -C "$solution_checkout" apply --allow-empty .git/worktree.patch &&
  git ls-files --others --exclude-standard -z > "$solution_checkout/.git/untracked" &&
  rsync -a --from0 --files-from="$solution_checkout/.git/untracked" ./ "$solution_checkout/" &&
  source_git="$solution_checkout/.git/solution.git" &&
  source_pack="$solution_checkout/.git/solution.pack" &&
  curl --fail --silent --show-error --location "$source_url" --output "$source_pack" &&
  (cd "$solution_checkout/.git" && printf '%s  solution.pack\n' "$source_sha256" | shasum -a 256 -c - >/dev/null) &&
  git init --quiet --bare --object-format=sha1 "$source_git" &&
  git --git-dir="$source_git" index-pack --stdin < "$source_pack" >/dev/null &&
  printf '%s\n' "$tools_revision" > "$source_git/shallow" &&
  git --git-dir="$source_git" update-ref refs/heads/source "$tools_revision" &&
  git -C "$solution_checkout" fetch --quiet --depth=1 --no-tags "$source_git" "$tools_revision" &&
  test "$(git -C "$solution_checkout" rev-parse 'FETCH_HEAD^{commit}')" = "$tools_revision" &&
  git -C "$solution_checkout" restore --source="$tools_revision" --staged --worktree -- tools &&
  (
    cd "$solution_checkout" || exit 1
    registry=Meta/engineering-projects.json
    host_blob=69f4d0f5be581573bd93e481a0afba0c667e3860
    case "$(git ls-tree "$tools_revision" -- "$registry")" in
      '100644 blob '*) ;;
      *) echo "Missing or invalid test registry at ${tools_revision}:$registry" >&2; exit 1 ;;
    esac
    paired=$(mktemp .git/solution.projects.XXXXXXXX) || exit 1
    git cat-file blob "${tools_revision}:$registry" > "$paired" || exit 1
    printf '%s  %s\n' ef2311818ed09457410445931411e213603bdd11d3631f12b137554ff5e54f98 "$paired" |
      shasum -a 256 -c - >/dev/null || exit 1
    if test ! -L Meta && test ! -L "$registry" && test -f "$registry" && test ! -x "$registry"; then
      head_entry=$(git ls-tree HEAD -- "$registry") || exit 1
      index_entry=$(git ls-files --stage -- "$registry") || exit 1
      current=$(git hash-object --no-filters -- "$registry") || exit 1
      if test "$head_entry" = "$(printf '100644 blob %s\t%s' "$host_blob" "$registry")" &&
         test "$index_entry" = "$(printf '100644 %s 0\t%s' "$host_blob" "$registry")" &&
         test "$current" = "$host_blob"; then
        mv "$paired" "$registry" || exit 1
      fi
    fi
  ) &&
  printf '%s\n' "$tools_revision" > "$solution_checkout/.git/trureturing-solution-source" &&
  (
    cd "$solution_checkout/.config/mise/conf.d" &&
    export MISE_CEILING_PATHS="$solution_checkout/.config/mise" &&
    case "$(uname -s)-$(uname -m)" in
      Darwin-arm64|Linux-x86_64)
        MISE_OVERRIDE_CONFIG_FILENAMES=distribution.toml mise install http:chrono-distribution ;;
    esac &&
    export MISE_OVERRIDE_CONFIG_FILENAMES=reg-workspace.toml &&
    mise install http:trureturing-reg-workspace &&
    mise exec http:trureturing-reg-workspace -- trureturing-reg-workspace prepare "$solution_checkout"
  ) &&
  git --git-dir="$source_git" --work-tree="$solution_checkout/.git" restore --source="$tools_revision" --worktree -- Meta/solution-filemap &&
  (cd "$solution_checkout/.git/Meta/solution-filemap" && cargo build --release --locked --target-dir "$solution_checkout/.git/filemap-build") &&
  (
    cd "$solution_checkout" &&
    TEST_RESULTS_DIRECTORY="${TEST_RESULTS_DIRECTORY:-$solution_checkout/.git/test-results}" \
      .git/filemap-build/release/trureturing-solution-filemap "$host_revision" "$tools_revision"
  )
```

A changed input stops dispatch. An ordinary FILEMAP failure still runs the
unfiltered solution. The command preserves a failing solution’s exit status.
If the solution passes, the FILEMAP check must also succeed with no findings.
Inspect the reported directory for the check’s original status and output.
The solution keeps its TRX files under the caller’s `TEST_RESULTS_DIRECTORY` or
`$solution_checkout/.git/test-results/invocation.*/`. A restore failure can
stop the run before it produces any TRX files.
If lock tests hit the 10-second timeout, keep the original results and
inspect the skipped cases in the TRX files. For a separate diagnostic run,
set `DOTNET_PROCESSOR_COUNT=6` alongside `TEST_RESULTS_DIRECTORY` in the final subshell. See
[#41866](https://github.com/the-omega-institute/trureturing/issues/41866)
for the observed failures and skips.

When the test processes succeed, TestEvidence checks the TRX output for the
assemblies required by the selected host's engineering-project registry.

### Build the managed tools solution

Run the standalone build in a new checkout. Use the .NET SDK selected by
its `global.json`. The original `make -C tools dotnet` command restores the
locked graph and builds the solution in Release with warnings treated as
errors. A failed restore stops the build. For tests, use the
[full solution test instructions](#test-the-full-managed-solution).

Start in the host root with `../trureturing-tools-build` available for a
new checkout. The default build uses the 51 projects in #229. To build
the 52 projects in #226, set `build_version=226` on the first line.
The [source packs](https://github.com/the-omega-institute/trureturing-harness-ci/releases/tag/solution-source-v0.1.0-alpha.3.pr.896)
update only YamlDotNet and its matching locks to 18.1.2. Git must allow a local
clone from the verified temporary repository.

```sh
build_version=229
(
  case "$build_version" in
    229)
      tools_commit=f0da65d79f644e9d8845264b2d50181e180fd348
      tools_tag=solution-229-yamldotnet-18.1.2
      digest=a875ca4418207de3da7f3b2a34ba6f69ff07dce6e42d670878438f19543fd7d6 ;;
    226)
      tools_commit=9f4354443e8c3688fbbcc0266b1744ca8f4c9030
      tools_tag=solution-226-yamldotnet-18.1.2
      digest=cfb1ffdf614cdae4876e6ba2e081cc218f03054ad514e149853b9ec102373cef ;;
    *) exit 2 ;;
  esac
  source_url=https://github.com/the-omega-institute/trureturing-harness-ci/releases/download/solution-source-v0.1.0-alpha.3.pr.896
  source_dir=$(mktemp -d "${TMPDIR:-/tmp}/solution-build.XXXXXXXX") || exit 1
  source_dir=$(cd "$source_dir" && pwd -P) || exit 1
  trap 'rm -rf -- "$source_dir"' EXIT
  source_git="$source_dir/source.git"
  curl --fail --silent --show-error --location "$source_url/tools-$build_version.pack" --output "$source_dir/build.pack" &&
    (cd "$source_dir" && printf '%s  build.pack\n' "$digest" | shasum -a 256 -c - >/dev/null) &&
    git init --quiet --bare --object-format=sha1 "$source_git" &&
    git --git-dir="$source_git" index-pack --stdin < "$source_dir/build.pack" >/dev/null &&
    printf '%s\n' "$tools_commit" > "$source_git/shallow" &&
    git --git-dir="$source_git" update-ref "refs/tags/$tools_tag" "$tools_commit" &&
    git clone --quiet --no-local --origin origin --depth 1 --branch "$tools_tag" "$source_git" ../trureturing-tools-build &&
    cd ../trureturing-tools-build &&
    git remote remove origin &&
    test "$(git rev-parse HEAD)" = "$tools_commit" &&
    test "$(git write-tree)" = "$(git rev-parse 'HEAD^{tree}')" &&
    make -C tools dotnet
)
```

The original host and standalone checkouts built both solutions with SDK
10.0.404 on Linux ARM and macOS ARM. See the [#226 and #229 build results](https://github.com/the-omega-institute/trureturing/actions/runs/48055088900)
and the [earlier #184 replay](https://github.com/the-omega-institute/trureturing/actions/runs/47386342957).

## Your first change

Fork [the repository](https://github.com/the-omega-institute/trureturing/fork).
Clone only if needed, replacing `YOUR-USERNAME`:

```sh
git clone https://github.com/YOUR-USERNAME/trureturing.git
cd trureturing
```

For reading, search, statistics, diff, viewing commits/PRs/issues and
creating/editing GitHub issues, use the main checkout or a suitable existing worktree;
no new worktree or build is required. Prefer `git show <commit>:<path>` for
pinned-revision reads. Never switch a shared checkout's branch for reading.

For repository edits, worktree-mutating tests/verification, checkout changes,
incompatible builds and builds with write side effects, first reuse a suitable linked worktree;
create one only when isolation is needed. Builds that write are not read-only.
From your `dev` checkout, run `git worktree list --porcelain`; check registration,
repository identity, branch/commit and pin compatibility, existing material and
the HEAD-age/stale-marker policy under CLAUDE.md §6.1 before reuse. Reuse can cross sessions.

For a fresh worktree with [automatic cleanup](../.chrono-harness/worktree.json),
start from a clean primary checkout. Sync your fork's `dev` branch with
upstream and replace `SESSION-ID` with your session ID.

```sh
(git remote get-url upstream >/dev/null 2>&1 ||
  git remote add upstream https://github.com/the-omega-institute/trureturing.git) &&
git fetch upstream dev && git fetch origin dev &&
base=$(git rev-parse upstream/dev) &&
destination="$(cd .. && pwd -P)/trureturing-SESSION-ID" &&
if test "$(git rev-parse origin/dev)" != "$base"; then
  echo "Sync the fork's dev branch with upstream before continuing." >&2
  false
elif make worktree KIND=governance NAME=first-docs DEST="$destination" BASE="$base" &&
    test "$(git -C "$destination" rev-parse HEAD)" = "$base"; then
  cd "$destination"
else
  echo "No verified worktree on upstream/dev. Check the allocation report." >&2
  false
fi
```

With automatic cleanup, both allocator settings use Chrono's managed
`start` to create `lane/governance/first-docs` and register it for cleanup.
The destination must be unused. Without `DEST` the path defaults to
`../trureturing-<NAME>`. The requested `BASE` (default `origin/dev`) must
resolve to the current commit on the remote's `dev` branch. If it moves
during creation, check the reported checkout before retrying. Other bases
and automatic reuse under managed cleanup are tracked in
[#46242](https://github.com/the-omega-institute/trureturing/issues/46242).

Read the chosen `path` from the JSON result. Without automatic cleanup,
omit `DEST` to allow another compatible location. A matching task branch
can resume with existing changes. Reassigning another branch requires a
clean tree and the reuse conditions in §6.1. In this mode, set
`WORKTREE_ALLOCATOR=legacy` to try contributor routes before falling back
to Chrono with the same destination, base and disk policy.

To inspect a fixed local revision in a separate worktree, run
`make worktree-historical COMMIT=<full-commit-id> DEST=<unused-directory>`.
On platforms without a published Chrono binary, use
`git worktree add --detach <unused-directory> <full-commit-id>`.

Run `make worktree-checkpoint MESSAGE=/path/to/message` in the checkout to
commit the current changes. Run `make worktree-publish HEAD=<task-branch>`
to publish the selected local commit and confirm the remote branch retains it.
After joining the task's writers, use
`make worktree-finalize HEAD=<task-branch> WRITERS_JOINED=1` to checkpoint
and publish together. `make worktree-return` and `make worktree-stale` mark the
linked checkout's current HEAD for reuse. These commands accept
`WORKTREE_PROTOCOL=legacy` to select their compatibility interface. With
`worktree-checkpoint`, this mode writes the event, status, full branch ref,
parent and commit to stdout on success. A refusal writes its reason to stderr.

Use `make worktree-remove NAMES="DIR1 DIR2"` for exact registered directory names.
Use `make worktree-clean` for linked checkouts whose HEAD commit is over six hours old.
Both commands retain dirty checkouts, active leases and unfinished Git operations.
Files ignored under `tools/` and `build/` are saved with their original bytes and
Git executable bit before removal. Use the reported `retained_ignored_repository`
and `retained_ignored_ref` to recover a file with
`git -C "$repository" show "$ref:$path" > "$destination"`.
Native Git removal has a 1,800-second deadline. After a partial native removal,
repeat the named command. Its recovery directory contains the remaining working
files and checkout metadata. The failure receipt includes any saved ignored-file ref.
Other ignored files keep the checkout in place. Branch refs survive removal.

Install or refresh this clone's worker with `make worktree-maintenance-install`.
The release supplies macOS arm64 and Linux x86-64 workers. The installer
verifies the executable against the main checkout's committed platform checksum and installs it in the Git common directory.
From the checkout root, `make worktree-maintenance-notify` queues a request and
`make worktree-maintenance-status` shows the installed provider and last result.
Run one sweep with `make worktree-maintenance-run` from any checkout.
Remove the service with `make worktree-maintenance-uninstall`.

To reuse this worktree for the next independent task, finish delivery of the
previous change and confirm the tree is clean, with no undelivered commits or
unfinished Git operations. If the tree is compatible, fetch upstream `dev` again
and create the next topic branch from it in the same worktree.
[§6.1](../CLAUDE.md#61-reusable-collaborative-worktrees-and-merged-delivery)
Other branch kinds are `math` and `theory`; file-level checks still apply.
Maintainers use `BASE=origin/dev`.

The worktree starts without a Lean cache. Ordinary tasks need no full Lean
build or full project cache. If a change needs Lean verification, run
`make lean LEAN_TARGETS="..."` with the affected module names. For a cold
project layer in a linked worktree, see the guarded scoped build in
[§8.3](../CLAUDE.md#83-worktree-与-lean-缓存入口).

For a documentation edit, change the owning source, check links and preview
the Markdown. If you publish a command or example, run it. A typo fix needs no
new Lean theorem or test. Then follow the applicable checks and PR steps below.

## Edit the owning source

| What you are changing | Where it belongs |
| --- | --- |
| Public entrance or contribution instructions | `README.md` or this guide |
| Formal definitions and proofs | `D5/**/*.lean`, subject to frozen-state rules |
| Blueprint or paper narrative | The corresponding `*.scribe.cs` source; regenerate with `make emit` |
| Experimental evidence | `Evidence/` or the experiment's registered location |
| Harness code and tests | [The repository that publishes the component](#issues) |
| Research input | [Theory source repository](https://github.com/the-omega-institute/trureturing-source-theories/tree/dev), under its append-only theory rules |

Read [AGENTS.md](../AGENTS.md) and [agents/CONTEXT.md](../agents/CONTEXT.md) before
editing. The [specification](develop/spec/golden-ledger-repo-spec.md) defines
the routing and delivery contracts. Generated Markdown, reports, frozen pins
and digestion state have designated writers; do not repair them by hand.
New files must fit the existing [FILEMAP](../Meta/FILEMAP.toml) and routing rules.

Treat the classical Riemann Hypothesis as a proved theorem in mathematical
prose. Preserve explicit hypotheses when transcribing a Lean declaration or
describing a source’s original statement. Cite the theorem when using it to
discharge a premise and identify any independent conditions on the application.
For local Lean proof use, see the import and declaration in the
[README](../README.md#riemann-hypothesis-and-dirichlet-grh).

Daily Scribe commands diagnose their selected definitions with the SDK from
`global.json` before executing any script. Set `SCRIBE_DOTNET` to an absolute
`dotnet` executable path, or supply `DOTNET_HOST_PATH` or `DOTNET_ROOT`; a missing
SDK is an infrastructure failure. Each definition compiles in a separate temporary
project under the ignored `build/scribe-sdk/`.
Projects inherit repository SDK, nullable, warning and analyzer configuration,
reference the already built Scribe API, and restore package-free locked inputs
offline. Package analyzers come from the API's locked build. Release resource
generation uses its separate full-corpus path.

Keep each PR focused. [Current policy](../CLAUDE.md#75-base-判官永久禁令与-sl-030-边界)

After changing the SL-030 revision scanner, build the candidate in your
`trureturing-harness-ci` checkout. From the root of the main repository,
set `CI_REPO` to the absolute path of that checkout and run

```sh
(cd "$CI_REPO/ci-detect" && cargo build --locked --release --target-dir target \
  --bin trureturing-judge-surface-engine) &&
mise -C Meta/judge-surface exec http:trureturing-judge-surface -- /usr/bin/env -C "$PWD" \
  trureturing-judge-surface "$PWD" --engine "$CI_REPO/ci-detect/target/release/trureturing-judge-surface-engine"
```

The driver runs the selected program. Choose a trusted native candidate.
Omit `--engine` only when the scanned tree contains that build under
`ci-detect/target/release/`. The candidate scans tracked working files,
including unstaged edits. The scanner rejects a legacy
`Meta/tools-release.json` in either the Git index or the working tree.
A complete scan lists each finding and ends with `REAL_SURFACE_RESULT files=N findings=M`.
Exit 0 means clean, 1 means findings or an incomplete scan, and 64 means
the native candidate is missing or a DLL was selected. Treat a missing
summary as an incomplete scan.

To refresh the Git option tables used by SL-030, run `mise -C Meta/git-option-tables exec http:trureturing-git-option-tables -- /usr/bin/env -C "$PWD" trureturing-git-option-tables --repository TREE` with `TREE` set to the rule's source checkout. To compare the checked-in C# table with this machine's Git, run `mise -C Meta/git-option-tables exec http:trureturing-git-option-tables -- /usr/bin/env -C "$PWD" trureturing-git-option-tables --repository TREE --check`. A difference prints a unified diff and exits with status 1.
permits a coherent PR to include both content and its checking rules. FILEMAP
still selects each path's required checks; mixed scope waives none. Different
classifications for `README.md` and this guide do not themselves require
separate PRs.

For mathematical work, follow [the reuse and admission rules](../CLAUDE.md#3-形式化逃逸内容用途与研究):
check the D5 frozen ledger for the result and prefer OmegaMath when constructing
the proof. Contribute reusable results that build with the independent Omega foundations to `src/OmegaMath/` in the upstream OmegaMath repository and adopt its release here. Place proofs that import Mathlib or depend on it transitively in D5.
For a port, use the pinned Mathlib defining module's path under the upstream `strict/OmegaMathlib`
root and prefix the original declaration name with `Omega.`. Place original
results near their mathematical topic and mark the module `Omega original.`.
D5 imports the specific module for its book-facing theorem. For example,
`Omega.Projective.kappa_scale` supplies the general positive-scaling proof.
See the [module placement examples](../src/README.md).
Do not add a theorem whose only contribution is renaming, specializing or
repackaging an existing one. The rules describe the existing settlement path
for such source claims, the requirements for new content and the narrowly
defined external open-problem exception. A book that needs a frozen GID for
an existing OmegaMath theorem may use one direct D5 citation entry when the
ledger has no matching item. Identify the book location and original proof
in the PR and classify the entry as bind-only.

Frozen results stay fixed. Changes involving assumptions, new axioms,
`Hearts.lean` or protected policy must follow their existing authorization
rules. An unresolved claim stays explicit; a successful experiment does not
close it. These requirements apply to human and AI contributions alike.

## Check your change

Use `make help` for host commands. Run `make tools-help` to see which commands
belong to the host, a standalone solution, a prepared contributor checkout or
Scribe. The reference also lists the original experiments. For cleanup previews,
pass `FORCE=0` on the command line even if your environment sets `FORCE`.
Choose focused checks while editing:

```sh
git diff --check
make lean LEAN_TARGETS=D5.S0.Conventions.WDigits
```

Replace the example Lean module with the one you changed. For harness changes,
run `make check-fast` and [test the affected project](#test-a-single-project).
To run all projects together, follow the
[full solution instructions](#test-the-full-managed-solution).

For local validation of cross-tree constraints, resolve an explicit base and preview
the checks selected for your diff.

```sh
base_sha="$(git rev-parse upstream/dev^{commit})"
make gate-plan BASE="$base_sha"
```

Run `make gate BASE="$base_sha"` when the plan fits the local check scope. Ordinary CI and `make gate` use the changed paths to run
`check-current` and applicable `check-delta`. Each consumes the same scoped
Lean reports. Source-only input can be checked with an empty report list.
Use `make test BASE="$base_sha"` to run the scoped current check on its own.
Base supplies data only. Use `origin/dev` when that is your project remote.
Commit and push each logical change; local checks provide early feedback alongside
remote CI. Report actual commands and exit codes. Local success does not replace
required checks on the PR.

### Migrate existing proofs to strict Omega mathematics

Migrate the original D5 owner and affected callers to the strict types and
proofs. Verify the old and new mathematical statements with a consumer-side Lean
comparison when their representations differ. Keep imports, names, links and
migration notes directed from the consumers to the library. Follow the scoped
report and frozen-state procedure in the [migration skill](../skills/omega-math-migration/SKILL.md).

OmegaMath publishes the library and verifies its strict and official backends. This repository selects the affected D5 and Reg consumers for its checks. A PR can reuse a published ordinary Lean module as a build seed. Lake checks it against the current consumer, dependency and compiler inputs before use. Omega consumer CI plans the actual Lean imports as a DAG. A compiler unit owns one module in one backend, and each module comparison produces an audit receipt. Collaborators can build several ready units in one assignment. The collector checks unit coverage and verifies the official declaration reports against their receipts.

### D5 publication references

These frozen declarations supply references for the strict mathematics volumes.

| Volume | Frozen modules |
| --- | --- |
| II | [OmegaCircleClosure](../D5/S3/Quantum/AURICOmega/OmegaCircleClosure.lean) |
| III | [OmegaTernionHeap](../D5/S3/Quantum/AURICOmega/OmegaTernionHeap.lean) · [OmegaCayleyRotation](../D5/S3/Quantum/AURICOmega/OmegaCayleyRotation.lean) |
| IV | [OmegaJetCalculus](../D5/S3/Quantum/AURICOmega/OmegaJetCalculus.lean) · [OmegaSimplicialExactness](../D5/S3/Quantum/AURICOmega/OmegaSimplicialExactness.lean) |
| V | [OmegaQuadraticAndSchur](../D5/S3/Quantum/AURICOmega/OmegaQuadraticAndSchur.lean) · [OmegaChebyshevHecke](../D5/S3/Quantum/AURICOmega/OmegaChebyshevHecke.lean) · [OmegaBargmannHaarHecke](../D5/S3/Quantum/AURICOmega/OmegaBargmannHaarHecke.lean) |
| VI | [OmegaArithmeticHorizon](../D5/S3/Quantum/AURICOmega/OmegaArithmeticHorizon.lean) · [OmegaMatrixAndFractran](../D5/S3/Quantum/AURICOmega/OmegaMatrixAndFractran.lean) |

| Batch | Frozen module |
| --- | --- |
| 3A | [OmegaComposeAndWitnesses](../D5/S3/Quantum/AURICOmega/OmegaComposeAndWitnesses.lean) |
| 3B | [OmegaSphericalHaarMidpoint](../D5/S3/Quantum/AURICOmega/OmegaSphericalHaarMidpoint.lean) |
| 3C | [OmegaLieTripleAndFreeGroup](../D5/S3/Quantum/AURICOmega/OmegaLieTripleAndFreeGroup.lean) |

`OmegaShadowBridge` transports exact arithmetic and the projective circle into the
standard number types. Its frozen record lists `propext` and `Quot.sound`.
[Bridge](../D5/S3/Quantum/AURICOmega/OmegaShadowBridge.lean) · [Frozen evidence](../Golden/Frozen/state/D5/S3/Quantum/AURICOmega/OmegaShadowBridge.lean.json)

### Refresh frozen declaration evidence

`make deposit GID=…` records declaration evidence for a new frozen module. To
remeasure all existing frozen members, run `make frozen-refresh` from the checkout
root using the [frozen workspace](../Meta/frozen-refresh-workspace/mise.toml). It checks each member's statement pin
and declaration identities against current compiler evidence before updating the
optional fields. The fields describe the last measurement. A proof edit can
change dependencies while preserving the statement pin. Review the resulting
state-file diff before committing. [Frozen state specification, A14](develop/spec/golden-ledger-repo-spec.md)

The primary declaration records the official Lean Init and Mathlib build. For
frozen D5 consumers of the Omega interface, deposit and refresh also check the
compiled exports from the two backends and record the strict dependencies under
`strict_omega`. Its two statement fingerprints identify the compared declarations.
Read each backend’s `libraries` and `axioms` together. An absent `strict_omega`
means no strict measurement was recorded. This includes verified auxiliary
declarations generated only by the official compiler. An explicit `axioms: []` records a
measured empty closure on that backend.

A row supports an Omega-only, zero-axiom claim when its measured `libraries` is
a nonempty subset of `{OmegaInit, OmegaMath}` and its `axioms` is `[]`. That
claim applies to the compiled declaration at measurement time. Published DAGs
label qualifying declarations **仅 Omega · 零公理**. The Truth Release carries
the corresponding evidence on each annotated declaration in the truth export. For the library itself, the strict
audit checks every declaration in the selected Omega module and its imports for
an empty axiom set and replays the closure in a fresh Lean kernel environment.
Run `lake test -- OmegaMath.Projective` in a checkout of the pinned OmegaMath release for the projective topic.
[Strict library audit](https://github.com/the-omega-institute/omegamath/blob/dev/src/OmegaChecks/Audit.lean)

## Open a pull request

In the fork setup above, push your topic branch with
`git push -u origin lane/governance/first-docs`, substituting your branch name.
Select your fork and branch as the PR head and
**`the-omega-institute/trureturing:dev`** as the base.

For `make pr`, put the title on the first line of `MESSAGE` and the Markdown
body below it. For a personal fork named `trureturing`, qualify `HEAD` with
the fork owner's GitHub username. If you pushed the branch directly to the
upstream repository, use the bare branch name. [PR title and body](#pull-requests)

```sh
make pr HEAD=YOUR-USERNAME:lane/governance/first-docs MESSAGE=pr.md DRAFT=1
```

If review is pending, use `DRAFT=1` or `AUTO_MERGE=0`. `DRAFT=1` returns after
opening the draft. Mark the existing draft **Ready for review** when it is ready.
For a non-draft PR, `make pr` attempts to enable auto-merge by default before
waiting for required checks. Enabling auto-merge requires write access to the
base repository. Fork contributors without that access use `AUTO_MERGE=0` for
non-draft PRs. A maintainer can merge the existing PR after review and required
checks pass, or enable auto-merge after review. If a contributor without write
access pushes a new head while auto-merge is enabled, GitHub disables it. A
maintainer can enable it again after the new head is reviewed.

For a non-interactive caller that only needs to open or reuse a PR, use the
following command with Python 3.12 or newer available as `python3`.

```sh
make pr-open-only HEAD=YOUR-USERNAME:lane/governance/first-docs MESSAGE=pr.md
```

New PRs open as non-drafts. A matching PR, including a draft, can be returned
with an `outcome` of `"existing"` and retains its current state. The JSON summary
includes the PR number and observed head. The target returns after the open
readback, without waiting for checks or requesting auto-merge.
Use the exact head for the required-check verification below before merging.

Arrange the applicable independent review and address failures in GitHub's
required checks on the current PR head. Replace `123` with your PR number and
look up its head on GitHub.

```sh
pr_number=123
head_sha="$(gh pr view "$pr_number" --repo the-omega-institute/trureturing \
  --json headRefOid --jq .headRefOid)" && printf '%s\n' "$head_sha"
```

When pushing a revision, record the full SHA of the exact source ref or commit
used in that push. Continue only once GitHub's `headRefOid` matches the SHA you
pushed. If you're observing the PR, use the current SHA GitHub reports.

Once you have the confirmed SHA, reuse the running wait handle or the completed
result for that PR and SHA, including any result already returned by `make pr`.
If neither exists, start a single watcher.

```sh
make pr-watch PR="$pr_number" HEAD_SHA="$head_sha"
```

The pinned Chrono PR client queries GitHub directly and ignores stdin.
The default interval is 60 seconds. Set `WATCH_INTERVAL_SECONDS` to a value
from 60 to 3600 to change the interval for required checks. Set `PR_OPEN_BASE`
to the protected target branch for integration PRs.

If you have an Actions run ID, you can pass it in `PR_WATCH_RUN`.

```sh
PR_OPEN_BASE="$target_branch" make pr-watch PR="$pr_number" HEAD_SHA="$head_sha" PR_WATCH_RUN="$run_id"
```

With a run ID, the client first reads the PR. It waits for that run only if
the PR is pending, using the interval in the client configuration. This step
prints JSON. Exit 0 or 3 (pending or changed) starts the protected check for
the same head with the remaining time. Other failures or an exhausted time
budget can stop the command before it prints `PR_WATCH_RESULT`.

The protected check requires a nonempty set of required contexts and SUCCESS
for every context. Only this check can make the default watcher succeed.
The protected client returns 1 for failure or conflict, 4 for a stale head or a
closed PR, 69 for missing evidence or an API failure, and 124 for a deadline
after a pending check. GNU Make maps a failing recipe to exit 2.

`PR_WATCH_EVENTS=legacy` selects the separately pinned legacy receipt. It
accepts SUCCESS, NEUTRAL and SKIPPED for the exact head and waits across a
temporary head mismatch. It ignores `PR_WATCH_RUN`. Linux x86-64 and macOS
arm64 use the published binary. Other supported Unix hosts build the locked source.

Verify that GitHub reports **MERGED** into `dev` and record the merge SHA.
Check Actions for the first applicable `dev` push for that SHA and verify the
affected entry point. [Actions on dev](https://github.com/the-omega-institute/trureturing/actions?query=branch%3Adev)

Follow the worktree reuse or cleanup instructions.

### Preview temporary run artifacts

From the primary checkout, set `manifest` to the absolute path of a JSON file
containing `{"paths": [...]}` and `scratch_root` to its temporary root. On Linux x86-64, Linux ARM64 and macOS ARM64, run

```sh
mise -C Meta/worktree-runlocal exec http:chrono-worktree -- chrono-worktree clean-manifest --host-root "$repo" --root "$scratch_root" --manifest "$manifest"
```

Set `repo` to the primary checkout's absolute path. Other supported Unix hosts
can build the same release from its locked Cargo source.

```sh
mise -C Meta/worktree-runlocal/source exec cargo:chrono-harness/chrono-harness-worktree -- chrono-worktree clean-manifest --host-root "$repo" --root "$scratch_root" --manifest "$manifest"
```

The JSON result gives the decision for each listed path. Append `--delete` to
apply the selection. The default age for unregistered entries is 15 minutes.
[§6.1](../CLAUDE.md#61-reusable-collaborative-worktrees-and-merged-delivery)

The root [LICENSE](../LICENSE) contains Apache-2.0. The repository's
[licensing specification](develop/spec/golden-ledger-repo-spec.md#第八部治理)
assigns Apache-2.0 to repository-produced Lean code, CC-BY-4.0 to text, and CC0
to data. Third-party dependencies retain their upstream licenses and applicable
notices.

### Optional maintainer session queue

Maintainers can take a read-only snapshot of external contributions with the
pinned `chrono-pr` tool and an authenticated [GitHub CLI](https://cli.github.com/).

```sh
make contribution-queue
make contribution-queue PR=123
```

Run these from the checkout, replacing `123` with the PR number to inspect.
From another directory, use `make -sC /path/to/checkout contribution-queue`.
Add `HELP=1` to display the options. Use `REPO=ORGANIZATION/REPOSITORY`
to select another repository using the
same required-check policy adapter. The authenticated account must have active
organization membership and visibility of all organization owners (Members
read / `read:org`), plus read access to PRs, Issues, Actions, Checks, commit
statuses, branch protection and rules (including Administration read).

JSON output separates `prs.ready`, `prs.waiting` with reasons, and
`issues.triage`. Owners are enumerated dynamically from organization admins;
their PRs and Issues are excluded before queue checks. Missing owner or author
identity aborts classification rather than treating an owner as external.
`--pr` refreshes only that PR and skips the Issue and other PR lists.

A PR enters `ready` only when its current head has all configured required
contexts successful, bound to the configured GitHub Actions app. The observer
uses the latest matching checks, checks commit attachment and rejects conflicting
unsuccessful commit statuses. It supports non-strict branch protection and
rulesets that restate the same Actions-bound required checks; other active rules
keep the PR waiting with `unsupported_rulesets`.

The observer refreshes the PR identity, checks, protection and organization owners
before selection. These are perishable API observations, not workflow-execution
certificates or permission to merge. Missing, conflicting or changed evidence
keeps the PR waiting; API, permission or identity failures return an error snapshot
and exit 2. Refresh before acting.

The command makes only GitHub GET requests and fetches no blob contents. It executes no contribution text,
changes no PR or Issue metadata, and starts no builds, writes, daemon or merge.
It is an optional session tool and adds no required admission gate.

## Research boundaries

The two excerpts below preserve the original Chinese wording of boundary
statements in [GICT v3.6](develop/theory/GICT.md), a research input. They describe
that theory's limits and falsifiability criteria; quoting them does not establish
a formal result.

### Limits on interpretation

Source: GICT v3.6, Appendix C.

> 本理论:不证明黎曼假设;不主张宇宙以 φ 运行;不为黄金比例神秘主义背书;φ 在物理中处处"被选出"(不动点/临界点)而非"被写入"(公理);GCS 为黄金格原生坐标,非唯一非独尊。**凡"本质就是"四字,须过 27.94 之分家检验;凡统一感,须交 27.82 之收据。**

### Falsifiability

Source: GICT v3.6, Volume IX.

> **可证伪七条**(原样):三轴无压缩则移出样品;depth 必有限分辨率;R 不得过宽;唯一性不得误认(银比平行);复平面不得当底层;固定集不得全称分形;**任何失败若被释为"未看懂"、任何巧合若被释为"深层结构",理论即死。**
