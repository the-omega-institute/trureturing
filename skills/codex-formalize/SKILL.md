---
name: codex-formalize
description: Formalize mathematics in this repository using D5 Lean, Blueprint Scribe and repository-local freeze evidence. Also use to reproduce and fix diagnostics in existing formalizations.
---

# Codex Formalization Workflow

Write the imports for the proof you are formalizing. A pure Mathlib D5 file or Reg consumer imports its Mathlib and project dependencies directly and omits both `OmegaBuild.Commands` and `compile_only_with_mathlib`. A D5 or Reg import can already carry an Omega dependency or a backend selection.

Omega consumers use the common interface to compile one source on both backends. `OmegaMathlib` is the checked strict subset of pinned Mathlib. If an Omega consumer needs an official-only Mathlib interface and its imports have not already selected that backend, import `OmegaBuild.Commands`, put `compile_only_with_mathlib` after the imports, and use Mathlib directly. All modules importing that consumer inherit the choice. [Two compilable examples](../../src/README.md#选择编译后端)

## Install

This is a Codex skill package. Install it by copying the `skills/codex-formalize/` directory into `$CODEX_HOME/skills/` (default `~/.codex/skills`), or load it by naming this `SKILL.md` path directly in a dispatcher. This repository copy is the single source of truth; any installed copy is a projection of it.

Utility refutations require the claim definition’s compiled type to be literally `Prop` and the result theorem’s compiled type to be literally `Not claim`. Write the result as `theorem result : ¬ claim := …`; definitionally equivalent aliases or expanded conclusions do not pass SL-031. The designated result is exempt from four-slot escape registration. Its selector resolves to the unique included compiled declaration with that final name component in the designated module, regardless of namespace; other new public theorems keep their obligations. A missing or ambiguous selector exempts nothing.

## Scope and authority

This file is Codex-specific packaging of repository obligations; it has no authority of its own. `docs/develop/spec/golden-ledger-repo-spec.md` is the sole normative specification; `CLAUDE.md` is the invariant frame governing how work is done; and `agents/CONTEXT.md` is the finite-context map and routing aid, not an authority above the specification. Live harness output is the decisive judge of fact about the current tree. If this file disagrees with any of them, they win and this file is the bug.

## Read first

- `CLAUDE.md` - owns the repository's invariant frame and working ethics.
- `agents/CONTEXT.md` - owns the finite-context map, routing, and naming guidance.
- `docs/develop/spec/golden-ledger-repo-spec.md` - owns the normative repository specification.
- The applicable `agents/*.md` role charter - owns role-specific duties.
- `agents/echo-template.md` - owns the statement-echo record.
- `make help` - owns the live catalogue of canonical doors.
- `tools/` - owns executable admission and repository enforcement. Run `make install-tools` before using it directly.

## Escape-audit delivery (CLAUDE.md §3.9; SPEC A5.5/A5.6)

For each newly authored public D5 theorem/lemma in a selected source module under `CLAUDE.md` §3.9, except the designated refutation result, the theorem-writing agent must attempt faithful four-slot escape registration in the same delivery. Do not deliver a bare D5 theorem and defer its Reg mirror to a later agent. Include public D5 content-template theorems/lemmas. Use a typed `Contract.Registration` whose `readout` selects a template declared by `Contract.TemplateEnrollment`. Completion requires at least one `declared_validated` four-slot registration per audit target in the source owner's `Reg/D5/<mirrored source path>.lean`, compiled Lean proof terms and current binding evidence. Check the actual realization bridge, lawful enrolled-template application and required variation/sensitivity proofs. The `continuation` field uses `.evidence …` for a typed evidence reference or `.unknown`; `.unknown` records only an unknown residual, proves neither undecidability nor inexhaustibility, and cannot replace missing evidence. With the other evidence valid, an unknown residual is a complete registration. CI success or an Observe warning alone is not registration completion.

For dependent or infinite source domains, `DependentFamily.realize` uses a typed `Contract.TemplateEnrollment` supplied by `Reg.Support.DependentFamily`. The source owner's Reg mirror uses `def x : Contract.Registration … := {…}`. Direct `realization := .source …` registrations must set `familyRecord := none`; the complete typed `DependentFamily.Registration` proof stays in `realization`, alongside a lawful enrolled-template `readout`, `sourceSelection` and `continuation := .unknown`. A nonempty `familyRecord` belongs only to the explicit existing finite catalog / `LegacyPrimitiveRealization` adapter with its finite realization bridge (spec A5.3). Supply the complete original telescope, scoped observations, exact source reconstruction, equivalence bridge, actual-positive law, whole-family intervention/sensitivity and actual observational dependence. Finite roles do not imply finite states, parameters or outputs, and degenerate fibers remain in scope. An available interface does not establish an uncompiled client's registration.

An unfinished registration must not be reported as `declared_validated`. If registration is missing, invalid or blocked, open or reuse an issue naming the original theorem, the concrete template gap or failure verdict and readings, and the missing evidence; disclose the issue link and unfinished audit in the delivery, then continue mathematical development and delivery. This §3.9 linked-issue exception takes precedence over §5.4/5.5's immediate repair duties for registration: it requires no exhaustive encoding, repeated retry, immediate repair lane or separate waiver. An issue is neither proof nor `declared_validated` nor a new machine status. Do not modify the judge to make a registration pass, force a wrong template, weaken the original theorem, add bind-only wrappers or drop Lean/kernel, `sorry`, axiom, freeze or other required checks. Preserve existing successful evidence and machine states. Do not backfill historical theorems or introduce a debt ledger. The four Observe statuses, delta scope and judge ownership stay unchanged.

Helpers in `Reg`, `Interface` and `Impl` create no recursive D5 audit target and retain their existing checks. Reuse with no new Lean declaration creates no audit target. Reg proofs are audit evidence, not a new mathematical GID/Scribe/deposit/utility obligation.

## State machine

The [source theories repository](https://github.com/the-omega-institute/trureturing-source-theories/tree/dev) owns intake, selection by atom, coverage, settlement and retirement. An atom can supply the statement of a main-repository task. Record its source reference when relevant.
### 0. Establish the environment and isolation

Observation-only requests, including source/atom inspection and issue work, follow CLAUDE.md §6.1 in the main checkout or a suitable existing worktree without creating a worktree or running a build. Do not run the mutation steps below for such a request; if a chosen inspection command requires building the CLI, report that prerequisite or use available source reads instead of treating the build as read-only.

For formalization and digestion writes, first reuse a suitable linked worktree; create one only when isolation is needed. Check Git registration, repository identity, branch/commit and pin compatibility, and existing material. A dispatcher-assigned lane can satisfy this check; reuse is not limited to dispatcher assignments or the current session.

Check `lean --version`, `dotnet --version` and `python3 --version` in the task worktree. Use the versions selected by `lean-toolchain` and `global.json`, with Python 3.12 or later. The root Makefile installs the tools pinned in `Meta/tools-release.json` for tool-backed targets. Run `make install-tools` before invoking a tool directly or entering `Reg/` to run Lake. [Contributor requirements](../../docs/CONTRIBUTING.md#prerequisites)

Only when isolation requires creating a tree, run:

```sh
make worktree KIND=math NAME=<lane> DEST=<main-checkout-parent>/trureturing-<session-id>
cd <created-path-from-output>
```

In the reused or created tree, run:

```sh
pwd -P && git rev-parse --show-toplevel
```

When creating a worktree, use the `path` from the `make worktree` JSON output. Build the .NET harness with `make install-tools` followed by `make -C tools dotnet` when invoking it directly.

If Scribe cannot find the SDK host, point `SCRIBE_DOTNET` to the absolute path of the selected `dotnet` executable or set `DOTNET_ROOT` to its SDK installation.

Before any deposit, require `git status --short` to print nothing except the intended formalization changes. Prefer a fully clean tree before beginning the task. Deposit updates the working tree; inspect their resulting delta and commit it through the normal repository workflow.

Confirm the isolated lane and pinned tools before editing.

### Maintaining an existing formalization

For a Lean compiler or linter warning, identify the emitting module and build it with `make lean LEAN_TARGETS="<emitting.module>"`. Check the module's Lake trace when the build output omits diagnostics. Lake can replay warnings from imports, so check the file named by each diagnostic. For a trace from another worktree, check the pinned toolchain, lint options and the recorded source input against the current file with Lake's text hash. Reproduce it locally. Compare each emitting module's trace once before and after editing. When linters flag the same position, distinguish warning entries from distinct source locations.

Run `make lean-report-prepare` followed by `make lean-report-scoped` with the same explicit targets. Reuse preparation while the report producer, Lake configuration and compiled inputs are current. On hosts without `/proc`, the report supervisor requires `lsof` on PATH. For an archived baseline report, verify its source digest, toolchain, compilation options and imported inputs against the baseline revision. If that provenance is missing, regenerate the scoped report at the baseline. For a frozen module, compare the compiled declaration types, axiom closures and statement pin with the baseline evidence. A matching pin needs no new deposit. Deliver the existing-module repair through the ordinary issue and PR workflow in CLAUDE.md §§5.3 and 6.1.

For an SL-031 escape-audit finding, use the protected-base delta check with scoped evidence for the affected modules and retained Reg targets. `DTR-Declared` records successful validation of the selected registration. Missing or invalid evidence in that scope follows the escape-audit delivery rules above.

### 1. Select the primary statement

Use the statement from the assigned issue, external source or source-theories atom. Preserve every hypothesis and conclusion clause except where the strongest-statement rule below removes a hypothesis or strengthens the conclusion; never weaken either, except as the false-source rule below requires. Deposit accepts the declaration GID for every source.

Aim at the strongest correct statement (`CLAUDE.md` §3.10). The formal target must imply the source claim, with the weakest hypotheses and the strongest conclusion provable within this delivery: an equivalence or a complete classification where the converse holds and is in reach, exact constants and scope. A strengthening that needs new machinery or goes beyond the preregistered criteria is a new candidate (§3.6), not part of this target. A hypothesis, instance argument or binder that neither the statement nor the proof uses, or that follows from the others, is removed before delivery. When the source claim is false or overstated, record the counterexample or the missing condition and formalize the nearest true statement, the one that adds the weakest sufficient condition or cuts the conclusion back to exactly what holds; never prove a weaker statement to accommodate the source, and never rewrite a false claim into a vacuously true one. The settlement of an external named problem still states the published claim verbatim (§3.2) or its literal negation (§3.4); its strongest true replacement is a separate candidate. A change to a preregistered statement is recorded on its issue first (the new statement, how it relates to the old one, the fallback if it fails); then continue without waiting for a reply, and redo the registration, utility header and report of the same delivery for the amended statement. Strengthening exempts nothing and creates no target: a strongest form that only instantiates, projects or normalizes frozen or pinned upstream results is still bind-only (§3.2) and is cited, not added, and a source claim that a frozen declaration or pinned upstream result already covers is reused under §3.2, however much it could be strengthened.

Triage the claim class before committing to it; each class below is named by landed outcomes, not speculation:

- **Best odds — concrete certificate/computation claims** whose data is inside the atom text (a walk value, a finite identity, explicit witnesses): these close with `decide`/`norm_num` and have the highest landed success rate.
- **Existing machinery is a starting point**: a new standalone module still needs a live escape witness. A bridge, instantiation, or characterization obtained only by binding existing results is not a standalone target.
- **Apply `CLAUDE.md` §3.2 to every new declaration.** That section owns proof classification and admission: no new bind-only declaration without a consumer. A bind-only lemma or named companion, public or private, is allowed when another declaration of the delivery or of the existing tree uses it on its live proof path (§3.2 「有消费的辅助声明」); the external open-problem resolution is allowed as §3.2 states. Do not inline consumed helpers or merge declarations at the cost of build performance to avoid the ban. Judge content per declaration: report a consumed bind-only helper as `proof_shape: bind-only` with its consumer; it never supplies the module's escape witness or admission basis, and one content theorem cannot shield an unused bind-only sibling. An all-bind-only atom reuses existing results with zero new Lean; report the reuse basis and stop mathematical implementation, handling digestion under §1.2. Apply existing results directly inside admissible content proofs or through consumed helpers; a coverage need, an API convenience or a promised future consumer does not permit a wrapper.
- **Definition clauses — only with an earning theorem** (see the thin-deposit taxonomy below); a definition alone is not a target.
- **Do not encode — institutional/philosophical prose clauses** (governance clauses, postmortem narratives, interpretive premises): they have no mathematical content, and encoding them as generic set/logic predicates is how thin deposits happen. Report them as not-formalizable prose rather than dressing them in Lean.
- **Do not attempt without a machinery plan — heavy universal claims** (representation theorems, general-dimension obstructions): landed lanes on these either time out or fabricate. If the machinery gap is real, `open` naming the gap is the valuable output.

Retain the statement source and the primary target in the hand-off.

### 2. Echo the statement before proving it

Follow `agents/echo-template.md`. Write a clause-level mapping from every quantifier, domain, hypothesis, conclusion, and generality claim in the authoritative statement source (the atom text, or the verbatim statement source of a target with no atom) to the intended Lean declaration. Account for every unresolved subitem.

If an ambiguity cannot be resolved without weakening the claim, stop and report the result as `open`.

Postcondition: every source clause has one intended Lean counterpart or is recorded as removed, strengthened or corrected under `CLAUDE.md` §3.10, or the task has ended as `open` with the ambiguity named.

### 3. Search the library before proving

Apply `CLAUDE.md` 11, "library before proof." Search the frozen D5 declarations for a match and prefer the pinned `.lake/packages/omegamath/src/OmegaMath/` for a constructive proof. Check its `OmegaInit` foundations and the pinned Mathlib for the exact statement and prerequisites. Record every query verbatim and record whether it hit.

For an existing formalization migrating to strict Omega mathematics, use the [migration skill](../omega-math-migration/SKILL.md) to update the original owner and verify its dependencies. Keep consumer references on the consumer side.

When strict support requires a Mathlib port, work in the upstream OmegaMath repository. Place it under `strict/OmegaMathlib/`, preserve the upstream defining path and prefix the declaration name with `Omega.`. Place original reusable mathematics under `src/OmegaMath/` beside the relevant topic with `Omega original.` as the first line of the module documentation. Import the narrowest applicable module from D5. Use the strict scoped audit from [the library guide](../../src/README.md). D5 owns problem-specific applications and their frozen book citations. For example, the general positive-scaling proof lives in `OmegaMath.Projective` as `Omega.Projective.kappa_scale`. A D5 citation can reuse it directly. Determine axiom use from the individual frozen declaration's measured closure.

Check the bind path first: the cheapest faithful discharge is an existing frozen theorem, and dozens of residues have been discharged with zero new Lean. If a frozen declaration already covers the residue leg verbatim, use the canonical coverage route naming that declaration and the evidence, not a new module or a recommendation for another worker. If the writer cannot run, name that blocker and its next command; do not claim the atom is processed.

A delivery that adds or first-freezes no D5 declaration follows the pure digestion route under "State machine" instead of a new module.

If the result exists upstream, import and apply it. Do not reprove it: a reproof of an existing declaration creates a second source of truth.

Search for the statement shape, not the module name. A landed lane died reproving a frozen theorem in strictly weaker form (it added a derivable `Odd d` hypothesis) even though it had been told to read that exact module: reading a module and greping for the identity are different acts, and only the second one protects you. Grep `D5/` for the hypothesis pattern and the conclusion pattern of your target, for example:

```sh
grep -rn "≡ -1 \[ZMOD" D5/ --include='*.lean'
grep -rn "jacobiSym\|J(" D5/ --include='*.lean' | grep -i <conclusion-token>
```

If the identity already exists in equal or stronger form, use the reuse and canonical coverage route, never a new module. Retain `open` only for a named mathematical or writer blocker with concrete next handling. A hypothesis derivable from your other hypotheses (parity from a congruence, coprimality from an inverse relation) must be derived, not assumed: assuming it makes your theorem strictly weaker than the source claim and reviewers reject it as a weaker duplicate.

Postcondition: the search trace is recorded and every hit is either reused or accompanied by a concrete explanation of why it is not the same claim.

If the search cannot be completed faithfully, end the task as `open` with no deposit, naming the missing capability or mathematical gap and its concrete next handling, and carrying the Step 8 evidence: statement echo, search trace, failed approaches with reasons, and machine diagnostics. Do not claim that the encountered set was processed.

### 4. Learn the current artifact shape

Read the nearest current Lean and Scribe artifacts in the target bucket, then read the live
path-policy and header owners. The current working tree is the template; historical commits
are not a workflow contract.

```sh
git ls-files '<target-lean-directory>/*.lean'
git ls-files '<target-blueprint-directory>/*.scribe.cs'
sed -n '1,12p' <nearest-current-lean-module>
```

Copy the exact shape from current tracked neighbours rather than from remembered or historical
formats. If this file and the current tree disagree, the current tree and its live harness win.

Postcondition: the chosen current neighbours and owner paths are recorded, and the planned
artifacts follow that observed shape.

### 5. Write and compile the artifacts

Write the Lean module and its `.scribe.cs` mirror using the live template. Discover the current path-to-GID rule from that template and the live path-policy owner; do not rely on a remembered grammar.

**The Scribe document's prose is mathematical exposition, not a production record.** Its reader is
someone learning what the statements say and why they hold, and the document is a permanent projection
of the truth graph. So the prose describes objects, hypotheses and implications, and nothing else. It
must not name the process that produced the deposit: no atom, preregistration, witness, admission,
coverage, bucket capacity, directory counts, implementation-base SHAs, placement rationale, or review
vocabulary such as calling a lemma a live consumed step. Say what the lemma states and what consumes
it mathematically. Two landed instances, each caught by review after all required checks were
green: one carried `preregistered witness`, `the atom states`, and `whole preregistered candidate
theorem`; the other carried its bucket's 24-file count, its implementation base SHA, and why the module
went where it did. That kind of sentence belongs in the pull request body, which is where the
provenance account is required anyway.

Read the prose once before depositing and ask of every sentence whether it would still make sense to a
reader who has never heard of this repository's ledger.

SL-032 rejects a fixed governance word list and CJK characters in Scribe sources, and it passes on
everything above; a green check here is not evidence that the prose is clean.

A new theorem must go in a new Lean module. Before writing into an existing module, check whether it is a frozen state member:

```sh
dotnet run --project tools/StrataLint.Cli/StrataLint.Cli.csproj --configuration Release -- ledger-frozen --target D5/path/Module.lean
```

Exit 0 means frozen; exit 1 means not frozen; any other result is a failed check. State membership is explicit: `Golden/Frozen/state/<module>.lean.json` exists exactly for registered modules. Each state record pins the module statement and all included declaration names and kinds. Registration or repinning uses the module scope report and writes only that module record, skipping identical bytes. If the atom genuinely belongs inside an existing frozen module, do not edit it: end `open`, naming that module and the frozen-ledger constraint.

Before creating the new module, set `lean_dir` to its target directory and `blueprint_dir` to the corresponding `Blueprint/` mirror directory, then read the live limit from its owner (`DirectoryFileLimit` in `tools/StrataLint.Engine/Rules/RepositoryRules.Structure.cs`; never a number remembered from this file), measure both, and confirm that adding one counted file to each stays within that limit:

```sh
limit=$(sed -nE 's/.*DirectoryFileLimit = ([0-9]+);.*/\1/p' tools/StrataLint.Engine/Rules/RepositoryRules.Structure.cs); test -n "$limit"; lean_count=$(git ls-files "$lean_dir" | awk 'END { print NR+0 }'); blueprint_count=$(git ls-files "$blueprint_dir" | awk '!/\.md$/ { n++ } END { print n+0 }'); printf 'limit %s\n%s %s\n%s %s\n' "$limit" "$lean_dir" "$lean_count" "$blueprint_dir" "$blueprint_count"; test $((lean_count + 1)) -le "$limit" && test $((blueprint_count + 1)) -le "$limit"
```

Committed Blueprint `.md` renderer oracles are excluded from capacity, but `.scribe.cs` sources count. If the natural target directory is full, do not place the module in a semantically wrong directory to evade the limit. Split the bucket instead: create a topical sub-bucket under the same parent directory, with its mirrored `Blueprint/` directory and, for the registration source, its mirrored `Reg/D5/` directory, place the module there, and move nothing (see "Artifact shape"). A split is ordinary work, not a stopping condition. Reserve `open` for what is genuinely unresolvable, such as an ambiguity that cannot be settled without weakening the claim or a proof that will not close, never for work that merely costs more.

Iterate on the source artifacts, then run the canonical door when they are ready:

```sh
make lean LEAN_TARGETS="D5.<dotted.module>"
```

When wrapping lines increases the size of a long Lean module, run the repository source check against the PR base before publication. The `source` phase of `make gate BASE=<base-ref>` checks the file capacity under SL-003. Reuse existing proofs where estimates repeat, then rerun the same Lean target after editing.

When relocating a ported module's docstring, retain the upstream attribution,
copyright, and license notices in the file header. Keep a prominent modification
notice in a modified Apache-2.0 file. Compare the header with the baseline and
the repository [license](../../LICENSE) before publishing.

Attempt the escape audit for each new public D5 theorem/lemma as described above. Compile the mathematical targets and this delivery's actual retained Reg sources through the governed entry; when the mirrored Reg source is retained, for example (the plain root `lake build Reg...` form is not valid):

```sh
make lean LEAN_TARGETS="D5.<dotted.module> Reg.D5.<mirrored.dotted.module>"
# equivalent cache wrapper:
/bin/bash tools/scripts/worktree/lean-cache-run.sh --build D5.<dotted.module> Reg.D5.<mirrored.dotted.module>
```

When no valid Reg source can be delivered, omit that Reg target and use the linked-issue exception; do not invent a mirror or placeholder target. Retain successful audit sources, compiled proofs and current binding evidence. Remove this attempt's failed audit source additions and imports if they would break the normal build; do not remove pre-existing or successful sources to hide failures. Compile every retained Reg source, including support/enrollment sources, with its existing kernel, `sorry` and axiom checks. A successful D5 build establishes no registration completion.

Check the command exit status and read its diagnostics. A build can exit successfully with warnings. Iterate with explicit module targets; CI retains its full verification scope.

Obtain exact statement, axiom and material evidence through
`make lean-report-scoped LEAN_TARGETS="D5.<dotted.module>"` (include actual retained Reg targets when
needed). Targets must be explicit and nonempty; the scope includes their named utility inputs, and Lake owns each import closure and incremental
compilation. Run `make emit PATHS=<NUL-separated selected Lean/Scribe paths>` to generate the
canonical projections; it builds only the selected Scribe Lean inputs, their named utility inputs and imports. Never hand-write
a mirror or placeholder. In the main checkout, `deposit` and `deposit-uncovered` select the module from the GID.
After the declaration is frozen on main's `dev`, run `make cover ATOM_ID=… GID=…` or
`make cover-batch ATOMS=…` in the source theories checkout. The coverage writer resolves the main
branch once per invocation and records the frozen declaration for each atom. CI and
explicit whole-repository verification retain their required scope. Do not run full compilation unless an explicit whole-repository request or a concrete integration obligation cannot be met by scoped checks. State the need and pass `FULL_BUILD=1` in every full-build invocation (`make lean FULL_BUILD=1`, `make warm-donor FULL_BUILD=1`), including indirect entries and any gate selected by `make gate-plan` that triggers a full build. Direct scripts use a command-local `FULL_BUILD=1` environment assignment. Make full-build entries and their direct scripts reject calls without `FULL_BUILD=1`; cache failure, retries and final verification do not supply permission to broaden scope. Required CI does not require a duplicate local full build.

Scoped deposit retains SL-031's compiled utility checks. A target's named utility references
(consumer, instance, premises, result and claim) add their modules and import closures to the scope.
Missing or invalid compiled evidence still causes rejection; unrelated reverse dependencies are not selected.

If the implementation seat delegates report production or emission to the caller, its handoff is
explicitly **source-only, not publication-ready**: name the intended source paths, pending producers
and expected committed projections, and report only the checks actually run. The caller must complete
the producer work and the publication boundary in Step 7 before publishing that logical
unit, including an early review draft. A source-only handoff does not satisfy rendered fidelity.

Run every shape check NOW, before Step 7: line 6 ends with ` -/`, the generality tag matches the weakest import and the module's nature, the scribe formulas obey the rejection taxonomy, the emitted `.md` mirrors every conjunct. After a successful deposit the module's bytes are pinned by the frozen ledger, so catch defects before depositing rather than creating a conflicting frozen state.

Postcondition: the mathematical Lean and Scribe sources exist in the observed shape and the required build exits 0, covering all retained Reg sources. Each audit is either complete with compiled evidence or explicitly unfinished with the linked issue required above; the latter permits proceeding to mathematical checks and delivery.

If the faithful mathematical proof cannot be made to compile, end the task as `open` with no deposit, carrying the Step 8 evidence: statement echo, search trace, failed approaches with reasons, and machine diagnostics.

### 6. Run the fidelity and non-hollowness gate

Complete every evidence item in the checklist below. A green compiler and harness do not discharge this step.

Postcondition: every checklist item has evidence and none is `ASSUMED-UNVERIFIED`; otherwise deposit is blocked.

If any checklist item cannot be evidenced, end the task as `open` with no deposit, carrying the Step 8 evidence: statement echo, search trace, failed approaches with reasons, and machine diagnostics.

### 7. Freeze the module and identify the publication unit

Checkpoint with `make worktree-checkpoint MESSAGE=FILE` after every recoverable unit of work, before long checks, before hand-off and before normal end. Label unfinished snapshots WIP in the message. A checkpoint certifies saved bytes only; it does not certify tests passed, publication or merge. Use no heartbeat or empty commits. Local WIP checkpoints may precede producer completion; the complete publication boundary below applies before publishing the unit.

If the pinned native worktree or distribution tool cannot run on the host, check
the current `Makefile` for `WORKTREE_PROTOCOL=legacy`. Where that route is
available, use it for `make worktree-checkpoint` and `make worktree-publish`.
If `mise` triggers the incompatible distribution binary during `install-tools`,
run those targets with a command-local `PATH` that omits `mise` and keeps the
required Python, Lean, and .NET toolchain. The regular pinned tools installer
still runs. Verify the local commit, clean status, and published branch SHA.

Only after Step 6 and an independent pre-freeze review pass, freeze through deposit. The
pre-freeze review is a read-only seat that did not produce the module; it checks the mirror, source
fidelity and the per-declaration judgement form against the unfrozen tree; it passes when every blocking
finding it lists is resolved in the tree that goes through the doors. In the two-stage pipeline of
`CLAUDE.md` §3.6 (探针 → Stage A → 镜像核对 → Stage B → 三席评审) it is the mirror-check and
judgement-form seat between Stage A and the Stage-B doors. The sshx review triplet (tests / quality /
architecture) follows the doors in that order and must pass before merge; a pure digestion delivery
(pure digestion route above) has no review triplet. If a review needs an early
draft, first complete the publication boundary below and use Step 8 to publish the draft with freeze
still pending; return here after that review.

make deposit GID=<D5/Path/Module.theorem_name>
```

Check the command’s exit status. On failure, report the diagnostic and actual working-tree state. Checkpoint recoverable changes.
**Publication boundary, including early review drafts.** Before publishing a logical
formalization unit, finish every intended source and its canonical committed projections. Identify the
publication base (the commit preceding this unit's first checkpoint) and the publication tip (the
final checkpoint containing the complete unit). Local WIP checkpoints may span several commits;
the cumulative diff from that base to that tip is the one identifiable unit for review. Complete
pending report production and `make emit` as in Step 5; rerun the affected producers if their inputs
changed. Inspect the cumulative diff and all remaining changes, including new untracked paths, then
stage the remaining sources and generated files. Run the existing inventory check with a build of
the current inputs:

```sh
git status --short
git diff
git diff --check
git add -- <all-intended-source-and-generated-paths>
dotnet run --project tools/StrataLint.Cli/StrataLint.Cli.csproj --configuration Release -- filemap-conform
git diff --cached --name-status
git diff --cached
git diff --cached --check
git status --short
```

Run these commands separately and honor each raw exit. Do not use `--no-build` or an old CLI/Scribe
binary: generated inventory is derived from compiled document definitions, so an exit 0 from a
binary lacking the new document does not assess the current sources. A failed build or inventory
check leaves the unit unpublished; fix the cause and rerun, or hand off the actual failure. A generated
file merely present on disk is not enough: inspect the earlier checkpoints and the index to confirm
every intended source and committed projection belongs to the unit, with no intended changes left
unstaged or untracked. Checkpoint any remaining delta through the builder's ordinary entrance:

```sh
make worktree-checkpoint MESSAGE=<commit-message-file>
```

If the unit is already committed and clean, its existing HEAD is the publication tip; create no
empty commit. Inspect `git diff <publication-base> <publication-tip>` for the complete committed unit
and name both commits in the review hand-off or pull-request description. Keep the WIP checkpoints
in its history. Do not rewrite published history or consolidate checkpoints to satisfy this boundary.
If inputs change after the checks, rerun the affected producers and checks before publication.

This focused publication-completeness boundary reuses `filemap-conform`; it adds no required CI
status and does not require a full local validation before publication. Full local local validation remains
post-push, parallel with CI under `CLAUDE.md` §8.2. The native check validates inventory; following this
handoff procedure remains an agent/review obligation. Source fidelity, the no-wrapper rule, the
explicit registration exception above, the independent pre-freeze review and the review triplet
before merge still apply.

Source-owned coverage can cite the frozen declaration after publication. Confirm the exact hypotheses when relating the theorem to its source.
Before publication, verify the complete source and projection diff across the selected checkpoints.

### 8. Push and open the pull request, or report `open`

After Step 7's publication boundary completes, push the committed current branch promptly; do not
wait for full local validation. Use the repository door:

```sh
git push -u origin <branch>
make pr-open HEAD=<branch> MESSAGE=<message-file> AUTO_MERGE=0   # Wait for the review triplet before arming auto-merge.
# The message file's first line is the PR title; the rest is the PR body.
```

Do not run full local early feedback by default. Inspect `make gate-plan` first. Only when full verification is explicitly needed under the scope rule above, start it after `git push` in a separate job alongside CI and the PR door:

```sh
make gate BASE=<explicit-existing-40-hex-commit-sha> FULL_BUILD=1
```

Report its raw exit and rejected rules; it does not replace the configured independent workflow required checks or gate
the push. Fix actual failures under their existing owners without weakening required checks.

`make pr` and `make pr-open` default to auto-merge; use `AUTO_MERGE=0` while review is pending. `DRAFT=1` creates a draft and returns without arming auto-merge or waiting for CI. A pure digestion delivery (route above) has no review triplet and merges once the required checks are green on the exact head. Otherwise, do not arm auto-merge before review passes: the independent pre-freeze review (Step 7) passes before the doors, and the sshx review triplet (tests / quality / architecture) must finish and pass before merge; the triplet may run before or after PR publication as reviewer access permits. Before any later push, query the actual PR state and head. If the PR is still `OPEN`, update the same branch with a complete publication unit under Step 7, then rerun the required checks on the new exact head and watch them with `make pr-watch PR=<number> HEAD_SHA=<new-40-hex-head-sha>`. If the PR is `MERGED` or `CLOSED`, route later work to a new branch and a new pull request. Never infer that a successful later push reached `dev`; verify the actual merge and `dev` state.

After GitHub reports `MERGED` into `dev`, use `mergeCommit.oid` to find the first applicable push run
per `CLAUDE.md` §8.7. Filter by the merge SHA, `--event push`, `--branch dev` and the applicable
workflow, then select the earliest matching run by creation time. If the watcher exits before it
confirms the run's result, query the same run ID when access is available.

```sh
gh run view "$run_id" --json headSha,headBranch,event,workflowName,status,conclusion,url
```

Verify the event, branch, workflow and SHA. Resume the single watcher if the run is pending.
If the run completes unsuccessfully, route the failure to the owning CI or content lane. If the
run result remains unavailable when work stops, mark push CI unverified and record the run ID.
For a successful run, confirm the affected entry point using its job or step result.

Report the exact PR head and required check result with its link, the merge SHA, and the first
push run ID or URL with its terminal conclusion. Include any watcher exit separately from the
workflow result.

If the dispatched sandbox forbids git writes, state that constraint explicitly and hand the exact `git push` and `make pr-open` invocations above, with substituted arguments, to the caller; do not report `success` as though the work landed. Otherwise report `success` only with the opened pull request, touched paths, door-produced commit subjects, every relevant exit code and completed fidelity-gate evidence. For each new public D5 theorem/lemma in scope, report either its retained Reg path, compiled target exit code, validated four-slot/binding-evidence result and continuation kind, or the linked issue and explicit unfinished-audit disclosure under the exception above. Report actual attempted compilation failures without inventing missing Reg targets or successful evidence. Delivery success with an issue does not mean registration completion. `proof_shape` (`content` | `bind-only`), direct frozen public dependencies (GID + `statement_id`), `escape_witness` (or `bind-only`) and the module's `admission_basis` remain required for the mathematical declaration. Or report `open`, naming the stopping step and carrying every evidence class reached; mark each unreached class not run and explain why. There is no third outcome.

Open the PR with completed audit evidence or disclose the linked-issue exception. Delivery is
complete once the required check passes on the exact PR head, GitHub confirms the merge into
`dev`, and the first applicable push run on the merge SHA succeeds and verifies the affected entry
point. If any delivery check remains pending, unsuccessful or unverified, report `open` with
the available evidence.

## Fidelity and non-hollowness gate

Before Step 7, the producing seat must answer every item with concrete evidence. This checklist collects producer-side evidence; it is not machine-verified and does not itself prove non-hollowness. Independent adversarial review, not producer self-attestation, turns this evidence into verification.

- Conclusion substance: show that the conclusion is not `True`, not definitionally equal to `True`, and not a restatement of a hypothesis.
- Hypothesis satisfiability: exhibit a Lean term witnessing the hypotheses that elaborates in the pinned toolchain, such as a checked `example` in the module or a term the seat states and checks, and carry that term in the report. Prose asserting or naming a witness does not discharge this item; if no compiling witness can be produced, the outcome is `open` and deposit is blocked.
- Domain inhabitance: exhibit a Lean term inhabiting the domain that elaborates in the pinned toolchain, such as a checked `example` in the module or a term the seat states and checks, and carry that term in the report. Prose asserting or naming an inhabitant does not discharge this item.
- Proof substance: show that the statement carries content beyond unfolding a definition the producing seat itself introduced, whatever tactic closes it.
- Deposit substance: for a module introducing a new definition, name the theorem(s) that make the definition earn its freeze (instantiation against existing repository structures, an independent-sides characterization, or a citable property), and show the module's connection to the existing machinery its vocabulary names. Anonymous `example`s do not discharge this item; see the thin-deposit taxonomy above.
- Duplicate search: cite the Step 3 trace showing this is not a renamed duplicate of a mathlib or `D5/` declaration.
- Clause fidelity: place the authoritative atom clauses beside the Lean clauses one-to-one, mapping every clause to an exact Lean binder, hypothesis, or conclusion. The dropped-or-weakened set must be empty; any weakening, omission, or unresolved ambiguity forces `open` before deposit.
- For an OmegaMath citation, expand the carrier and equality at the use site. Check the premise that would justify each change of domain or representation. A rational rotation matrix need not have a rational unit-spinor lift. Verify worked examples and manual deductions against their stated definitions. For a zero-axiom claim about the current build, measure the compiled declaration on the named backend. For a claim about a frozen version, read that version’s matching declaration entry. [OmegaMath publication rule](../../docs/develop/spec/golden-ledger-repo-spec.md#omega-claim-fidelity)

- Rendered-statement fidelity: read the emitted Blueprint `.md` for this document and compare its displayed statement against the Lean declaration symbol by symbol; use a neighbouring landed mirror as a shape check.
  The formula DSL and writer own tokens that can be valid LaTeX and structurally accepted yet mean something different from the theorem, so `emit` exiting 0 is not evidence that the rendering is faithful.
  A mismatch blocks deposit; resolve it against `tools/StrataLint.Scribe/Ast/FormulaDsl.cs` and `tools/StrataLint.Scribe/Writers/LatexWriter.cs`, or end the task `open`.

Finally, run the grader-trap checklist against your own work before sign-off — witness-vs-universal, instance-vs-general, conditional-vs-unconditional, pointwise-vs-operator, proof-internal-vs-addressable-statement, multi-clause residue names, mechanism-vs-outcome — and record for each either "not applicable" or how your statement clears it. Reviewers will run exactly this list; a mismatch you find yourself is a free fix, one they find is a blocked lane.

Any item without evidence blocks deposit. Mark an unverified fact exactly `ASSUMED-UNVERIFIED`; never replace measurement with hedging language. Compilation, deposit, and cover do not by themselves certify clause fidelity, so the evidence checklist remains mandatory.

## Earned hard gates (precedent taxonomy)

Every entry below names a failure class that actually occurred in landed rounds of this repository. These are not hypothetical defenses; they are the recurring ways seats fail review. The owners named in "What this skill does not own" still win on current thresholds — this section tells you where lanes die.

### Mathematical content

- **Definitional tautology (the most common kill, seven landed cases).** Never define a thing as the formula you then "prove"; never install the conclusion by definition; never prove an iff whose two sides you defined to coincide. Both sides of every equation and iff must have independent anchors: a frozen declaration, a mathlib declaration, or data present in the authoritative atom text.
- **Invented-classifier variant.** Defining your own key or equivalence (for example a `Setoid.ker` quotient of a tuple you chose) and then proving bijectivity or a count over its quotient proves nothing: the result is true by construction for any injective key, and the arithmetic coordinates you computed go unused. If the subject's own orbit/class notion is not in the repository, the honest outcome is `open` naming the missing carrier — reviewers reject the invented one 2-1 or worse.
- **Fabrication ban.** If a concrete datum your theorem needs — a case list, a walk, a witness pair, the meaning of a symbol — is not derivable from the authoritative atom text plus in-repo frozen definitions, do not invent it. Exhibiting concrete numerals you computed yourself from in-repo definitions is derivation and is fine; conjuring a list the source only attests is fabrication. End `open` naming precisely the missing datum.
- **A stronger variant does not excuse a duplicate.** Twice now a lane found the frozen theorem covering its residue leg and wrote a new module anyway, rationalizing the addition as "exposing hidden facts" or "removing a hypothesis" — a strictly stronger or nicer-shaped variant of an already-covering frozen statement. If the frozen statement covers the leg, the deliverable is the bind report; strengthening it is gold-plating unless a named consumer needs the stronger form, and reviewers discard the module either way.
- **Witness-vs-universal honesty.** An `∃`-witness does not discharge a universal claim; an instance (dim 4, a fixed modulus, an 18-ray set) does not discharge a general claim; a conditional theorem does not discharge its unconditional attestation. State exactly what you proved; graders run a named-trap checklist (witness-vs-universal, instance-vs-general, conditional-vs-unconditional, pointwise-vs-operator, proof-internal-vs-addressable-statement, multi-clause residue names, mechanism-vs-outcome) and a mismatch is a blocker, not a nuance.
- **A settlement ends with what it shows.** When a lane settles a published conjecture, its `Problems/` dossier also states the new information the settlement yields. For a refutation: (i) the failure mechanism — which hypothesis, structure or step the counterexample breaks; (ii) the nearest statements that survive — an added hypothesis, a weaker conclusion, a restricted range or a special case. For a proof: (i) the mechanism that makes it true — the decisive identity, invariant or estimate; (ii) how far it extends — which hypotheses can be relaxed, whether the bound is sharp, which neighbouring questions the same argument settles. In both cases (iii) what changes for the source's other results and questions that relied on the conjecture. Write it under `## Triage` (a `### What the settlement shows` subsection); the dossier's `##` sections are a closed set and a new `##` heading fails the Problems catalog check. Mark every statement proved (with its GID), computed (with the command) or open. A new statement worth proving is proposed as a new candidate under CLAUDE.md §3.2, §3.3 and §3.7; it is never added to the settling module and never uses the open-problem-resolution basis of the settled conjecture.
- **Unused hypotheses are dishonest signatures.** A binder the proof never uses gets stripped at collection; write the minimal true signature.

### Artifact shape

- **No new top-level domain for one module (three landed rejections in one day).** When your module's natural parent directory is at its file limit, the repository convention is a SPLIT BUCKET under that parent (`Parent/NewBucket/`, split-only, no moves), named for the topic it holds (a CamelCase segment that repeats neither the domain name nor its parent segment) and mirrored under `Blueprint/` and, for registration sources, `Reg/D5/`; the directory file limit applies to each of these directories. The directory tree is the only record of the split: write no MAP file, index or bucket catalog (committed cross-partition aggregates are forbidden, CLAUDE.md §4.5). A sub-bucket is a subdomain segment and needs no `Meta/domains.yaml` entry; only the domain directly under the stratum is registered there. Reuse an existing bucket whenever ownership genuinely fits (a symmetry theorem belongs in the existing `Symmetry/` bucket, not a new sibling). Registering a fresh top-level domain in `Meta/domains.yaml` for a single module is the anti-pattern: every instance was struck down by review and relocated.
- **FromLean is only legal for projector-registered shapes (five-statement landed rejection).** A lane once used `StatementSource.FromLean()` for all five of its Describes; the kernel projector returned Unprojectable for every one (`Finset`, a repo predicate, `LT.lt`, `DirichletCharacter`, `Nat.Prime` are all outside the registered shapes), the emitter exited 1, and no Blueprint mirror existed for the fidelity gate. `FromAuthor` with a typed Disp formula is the DEFAULT; before even considering FromLean, verify the statement's every constituent is projector-registered — when in doubt, FromAuthor. Then run the emit and READ the produced `.md`: a missing mirror blocks deposit by itself.

- **Header law (three landed violations; corrected 2026-09-06 for the `utility:` line).** The header sits at byte zero and `digest:` is a SINGLE line ending ` -/` — it is the LAST header line, not necessarily line 6. The owner is `RepositoryRules.HeaderPattern`, whose exact shape is `GID` / `generality: [GIE]` / `mirror-B` / `mirror-E` / `anchors: [...]` / **optional `utility:`** / `digest: … -/`. So the header is SIX lines without `utility:` and SEVEN with it, and `utility:` sits between `anchors:` and `digest:` — that position is fixed by the pattern, not a convention. A wrapped digest is a violation; ` -/` alone on its own line is the same violation. Copy the shape from a CURRENT tracked neighbour (an older neighbour may predate `utility:`), then verify your file's last header line ends with ` -/`.
- **A `FromLiterature` Describe drags in a Library note, and that note has a machine-checked shape (`incomplete-library-locator`, RED; landed 2026-09-06).** Whenever a Describe carries `AssessedProvenance.FromLiterature(<bibkey>)` (or an acknowledgement reference), the note at `Library/<Area>/<bibkey>.md` is pulled into the check. Owner: `DescribeContentGovernance.ValidateReferencedNoteLocators` in `tools/StrataLint.Scribe/Verification/DescribeContentGovernance.cs`. It is a **RED inside `DESCRIBE_STATUS`**, so it fails the `Canonical Lean report production` required check — **not** the engineering one, which is where you would look first if you only read the check name.
  **The three conditions, verbatim from the source:** the note text must contain `\n## Verified locator\n` (or `\n## Locator\n`); the section body, taken up to the next `\n## `, must be **non-blank**; and that body must contain every declared locator: the frontmatter `doi:` value (case-insensitive) when it is not `null`, and the `url:` value (byte-exact) when present. Putting a locator only in the frontmatter **is not enough** — the frontmatter is what the checker compares *against*, not what satisfies it.
  **Frontmatter is a closed alphabet** (`LibraryNoteCatalog.RequiredKeys`): exactly `bibkey`, `authors`, `year`, `title`, `doi`, `claim`, `strata_touched`, `license`, `triage`, plus the optional `url`. Write `doi: null` when the source has no DOI; give a DOI, a stable HTTPS `url`, or both. Required lines: `bibkey`, `title`, `authors`, `claim`, `license`, `triage`, and `year` as an integer in 1000–9999. Copy a current tracked neighbour in the same `Library/<Area>/` and change the values.
  Minimal passing tail (this exact shape landed):
  ```
  ## Verified locator

  - DOI: https://doi.org/10.2307/1990319
  ```
  **Landed precedent (2026-09-06, #5827).** A deposit whose Scribe used `FromLiterature(AlaogluErdos)` shipped a note with `doi:` in the frontmatter and no `## Verified locator` section. `DESCRIBE_STATUS` came back `red=1 observe=3865` — **the 3865 `OPEN projection` lines are pre-existing observations, not the failure**; the single RED was this locator. Cost: one full CI round trip. Verify the three conditions mechanically before you push, not by eye.
- **`utility:` is machine-judged by SL-031.** The selected scope is present byte-changed D5 content that was not frozen on the protected baseline, together with first-freeze modules. Every selected module, including `none`, needs its current non-error Lean report. The header field sits between `anchors:` and `digest:`. Missing or malformed input blocks admission.
  The current grammar is `utility: none` or `utility: kind=<K>; basis=<B>[; instance=<GID>][; premises=<GID>[,<GID>…]][; result=<GID>][; claim=<GID>]`. Optional fields occur in that order; the parser permits 2–6 fields and rejects duplicate keys. `K` is `bounded-enumeration`, `checker`, `numeric-reduction` or `certified-instance`. `B` is `consumer=<declaration GID>`, `refutes=<task|gid target>` or `terminal=<task|gid target>`.
  Ordinary certified instances and bounded enumeration require `refutes`. Refutations require both `claim` and `result`, the literal compiled types `Prop` and `Not claim`, and the accepted kernel/axiom evidence. A valid refutation bypasses the non-refutation checker-instance and reduction-premise requirements. Otherwise a checker needs `instance`, and a numeric reduction needs `premises` with `basis=consumer`. FirstFreeze additionally checks import reachability for `consumer`. See spec A5.1 for the current admission contract.
- **Generality tag follows the weakest import and the module's nature (two landed blockers).** A concrete-instance module (fixed modulus, fixed witness set) is `generality: I`; a general theorem module is `G`; a `G` tag on a file importing `I`-level facts is a violation. Compare your nearest landed neighbors before writing the tag.
- **Every displayed formula is closed.** A Describe formula for a public definition binds all of that definition's parameters with their types — `∀ (V : Type) (G : SimpleGraph V) (C : Finset V), condense G C = …`, not a body with `V`, `G`, `C` free. Lean instance arguments (`[Fintype V]`, `[DecidableEq V]`, `[Group G]`) are rendered as anonymous bracket items, `Seq(…, OpenBracket, Call("Fintype", v), CloseBracket, …)`, never as named binders: `All("FV", Call("Fintype", v), …)` introduces `FV` and never uses it. Every named binder occurs in its body. Check all three by reading the emitted `.md` formula by formula before any door.
- **Validate the complete import scope.** Lean compilation and scope validation include every imported `D5.*` module and the explicitly named utility inputs. Dependency edges come from source imports and are not stored in state records. Closed imports may be unregistered; state membership is not an import prerequisite.
- **Scribe formula rejection taxonomy (dozens of mechanical rejections; owner `FormulaDsl.cs`/`LatexWriter.cs` wins on current tokens):** `F.Id` arguments are strictly alphabetic; `D()` takes one digit per argument (`D(2,3)` never `D(23)`); `Sp` is required after macro and relation tokens (`Neg`, `Neq`, `Vert`, `Lvert`, `Rvert`, `Forall`, `InMacro`, `Exists` after `Neg`, …) before `F.Id`/`Operatorname`; `Star` not `Ast`; `Neg` not `Not`; the `FormulaDsl` usings are required; private structural helpers in `.scribe.cs` (`Call`/`Bound`/`Seq` wrappers over `FormulaDsl` tokens) are the landed convention (600+ Blueprint sources on dev use them) — keep them minimal, typed, and never hand-assemble LaTeX strings; the displayed formula must mirror every conjunct of the Lean statement — mirror-value swaps (two constants exchanged between clauses) are a landed reviewer catch, so read your emitted `.md` value by value.

### Deposit substance (thin-deposit taxonomy)

A landed pull request consisting of one generic one-line `def` plus two `simp`-trivial anonymous `example`s, with an empty pull-request body, is the canonical thin deposit — it froze notation, not truth. The gates below name what was missing.

- **Encoding is not formalization.** Strip your Lean statement of its prose-borrowed names and read what remains. If it is a generic set/logic triviality (`∀ x ∈ S, f x ⊆ {c}` under an "observer" vocabulary), you have renamed the source clause, not discharged it. Before depositing a definition, answer in writing: *what named theorem would make this definition earn its freeze?* If no such theorem is in reach, the honest outcome is `open` with the definition offered as a sketch, not a deposit.
- **Definition-only modules are presumptively insufficient.** A new `def` must ship with at least one NAMED theorem that either instantiates it against existing repository structures, characterizes it (an iff with independently defined sides), or proves a property that some later consumer can cite. Anonymous `example`s are fidelity evidence, never deposit content: they have no GID, cannot enter coverage, and cannot be cited by anything.
- **No island modules.** A module whose only relationship to the repository is its directory path is a second framework wearing repository vocabulary. If your definition names a concept the repository already has machinery for (observers, windows, channels, walks), it must import and connect to that machinery — an "observer" predicate that touches none of the existing observer declarations belongs to nothing and discharges nothing. If the concept genuinely has no repository counterpart yet, say so explicitly and justify why a floating generic definition is worth freezing now rather than when its first theorem arrives.
- **The external-referee test.** Ask whether the module would survive review as a standalone library contribution: a one-line definition with `simp` examples would be rejected anywhere as content-free. The cost of freezing and covering a deposit is justified by content, and "it compiles and is honest" is the floor for a report, not a reason to deposit.
- **Bind-only modules are thin deposits (escape witness).** Scope: any module path with no state record on the protected base for which the candidate adds the first state record; classify the COMPLETE included declaration set that record lists — the `make deposit` anchor GID does not change the classification. For every public theorem, record in the Step 8 report: `proof_shape: content | bind-only`; its DIRECT frozen public dependencies as GID + `statement_id` (pinned-Mathlib declarations are not frozen dependencies, but a conclusion obtained from a Mathlib lemma by direct instantiation is still not a witness); its `escape_witness` — one precisely stated new intermediate proposition whose proving declaration lies in the theorem's elaborated transitive constant-dependency closure, is NOT obtained from those dependencies by instantiation, projection or normalization, is neither definitionally equivalent to nor an alias/restatement of the theorem's conclusion, and lies on a LIVE derivation path to that conclusion (after ζ/β/ι reduction and removal of dead or projection-discarded proof terms; `(And.intro h frozen).2`-style smuggling is not a witness — if the conclusion is reachable by bind-only operations without it, it is not a witness); and `admission_basis`. A witness may take two forms: (1) a distinct intermediate proposition satisfying all four conditions, or (2) the public conclusion itself when it is produced on the live proof path by a named non-bind-only computation or construction (a `decide`/`norm_num` decision of a new numeric fact, an explicit witness construction, a new estimate chain) and the same counterfactual holds (bind-only operations cannot reach the conclusion without it) — do not manufacture an otherwise unneeded intermediate proposition. No witness ⇒ `bind-only`; `escape-witness` may be the admission basis only when at least one public theorem is classified `content` with such a witness. Source-line counts are non-load-bearing readings, never the criterion. A first-freeze module with no admission basis must not be deposited: stop before `make deposit` and report `open` with reason `proof_shape: bind-only`. Each bind-only companion in an admitted module must name its atom/obligation and a directed edge with both endpoints and consumer→prerequisite direction (the companion is a prerequisite of the escape-bearing theorem, or the escape-bearing theorem is a prerequisite of the companion, or a pre-registered named use); unrelated bind-only declarations may not ride along. If the witness observed after the probe differs from the one preregistered, re-preregister a new version; never relabel after the fact.
- **The pull-request body is evidence, not decoration.** Carry the clause-mapping echo, the search trace, and the explicit honest-partial disclosure (what is asserted, what remains open) in the pull-request body. An empty body on a deposit pull request hides exactly the thinness these gates exist to catch.

### Moving base (multiple drivers, hourly-advancing dev)

Several machines drive this repository concurrently and `dev` advances roughly hourly; three landed incidents define the discipline:

- **Merge `origin/dev` and verify before changing the working tree**: the only trustworthy sync check is `git merge-base --is-ancestor origin/dev HEAD` — a piped or prettified merge command has silently failed and sent validation onto a stale base.
- **A capacity or baseline red may be the baseline's fault, not yours**: a candidate diffed against an older base once made another driver's new file look like this lane's twelfth — the remedy was merging newer `dev` and re-pushing, not restructuring. Before treating a structural red as yours, re-sync and re-run.
- **The remote branch may have been advanced by automation** (update-branch bots): if push is rejected, fetch the branch itself and follow the repository's merge-only synchronization policy. Never force-push. Checkpoint recoverable changes in their owning repositories, including before long checks and hand-off; publish only after Step 7's complete publication boundary, identified by its base, tip and cumulative diff.

### Reproducing Lean warnings

Use an earlier warning inventory to choose candidate modules. Confirm the
diagnostics at the current base with `make lean` and explicit `LEAN_TARGETS`.
Read the compiler log for each selected module. The Lake bundled with
Lean 4.35.0 records D5 module logs in
`.lake/build/lib/lean/D5/<module path>.trace`. A successful build can have
a quiet console and warnings in these logs.

Read the trace from the successful build of the selected revision. For the
Lake version bundled with Lean 4.35.0, confirm one JSON object with
`schemaVersion = "2025-09-10"`, a hexadecimal `depHash`, `synthetic = false`,
and a `log` array. Each entry has a string `message` and a `level` of
`trace`, `info`, `warning`, or `error`. Confirm a trace-level command
invoking the pinned `lean` executable with the selected module's source
path as an argument.

Cache restoration can leave a synthetic trace with an empty log. If the
trace is missing or fails these checks, obtain the compiler log from a
scoped build that actually compiles the selected module in an isolated
worktree. If the compiler log remains unavailable, record the count as
unverified.

Count the warning entries in each verified compiler log. Record the base
commit, targets, and counts. When the current compiler log shows zero
warnings, move to the next confirmed diagnostic. Use the same targets
and diagnostic source for the candidate. Compare declarations, axioms,
frozen pins, and applicable Reg evidence with the scoped Lean reports.

### Instance arguments during warning cleanup

Read the declaration and its callers when Lean flags an instance missing from the statement.
Check the scoped report's `include_in_statement` field and the module's
baseline frozen state record for the declaration itself. A private theorem can
contribute to a frozen statement pin. Preserve the signature of a declaration
listed in the baseline frozen state and report any diagnostic that would
require a signature change.

For an unfrozen declaration, replace `Fintype` with `Finite` if the proof only
needs finiteness. If the proof can work without the flagged instance binder,
remove it on an unfrozen declaration. Include any Reg module that registers the
affected theorem in `LEAN_TARGETS`.
When removing a binder changes the registered law's telescope, compare its `sourceSelection`
coordinates, readout path, and state binder with the new binder order. In the scoped report,
check the registration's validation state and confirm that the certificate still selects the
same mathematical inputs and readout. Before publication, rebuild the callers and compare
their declaration records, including any frozen statement pins.

A proof application can appear in a caller's type, for example in a subtype
value's membership witness. Include these callers in `LEAN_TARGETS` even when
the declaration with the unused binder is unfrozen. Use `make lean-report-prepare`
and `make lean-report-scoped` with those targets to compare the frozen statement
pins against the baseline. If removing or replacing an instance binder changes
a frozen pin, restore the original binder, rerun the same checks, and report
the remaining warning with the affected frozen module.

For a warning on module-wide `open scoped Classical`, check where the instance
is needed. Use `classical` inside the affected proof. If a term in the statement
needs a classical instance, scope `open scoped Classical in` to that term, such
as the cardinality of a subtype. Compare the elaborated declaration and freeze
records and rebuild its consumers with the same targets.

For `linter.style.haveILetI` in a proposition proof, use `let` for `letI`
or `have` for `haveI`, with the same type and value. Retain computational
instance bindings in data-producing definitions. Rebuild the affected targets
and compare their scoped declaration records and frozen statement pins.

When changing a finite readout expression, add its actual Reg consumers to
`LEAN_TARGETS` and compare the registration states and certificates in the scoped
reports. If a definitionally equal encoding produces `IE-C050` under
`E3.index_encoding`, use the reported expression to locate the change. Restore
the recognized encoding and rerun the build and registration checks.

### Unused reverse `simp` arguments

An unused `← lemma` can still remove the forward rule from the active simp
set. Try omitting the argument and check whether the forward rule needs to
stay excluded. Use `-lemma` when it preserves a needed exclusion and the
fresh compiler trace accepts it without a warning. If Lean warns that the
lemma lacks the `[simp]` attribute, verify omission under the same goals and
targets. Apply the generated proof helper checks below if the scoped Lean
report shows a removal or renumbering.

### Unused tactic diagnostics

When Lean reports that `tac1 <;> tac2` only applies `tac2` to one goal, put
the tactics on successive lines in a tactic block. Use `(tac1; tac2)` where
the syntax expects a single tactic. Keep the original goal focus. If a tactic
would reach pending sibling goals, use `focus` around the sequence.
If Lean reports that `tac2` is never executed, try `tac1` alone and confirm
that it closes the goal. Keep `<;>` when the follow-up must run on multiple
goals. Rebuild the original `LEAN_TARGETS` and read the fresh diagnostics at
the edited proof sites.

### Mathematical summaries in Lean source

When adding or moving a module docstring during warning cleanup, read the named declaration
and open the definitions used by its conclusion before summarizing it. Check every stated
bound against its hypotheses, interval endpoints, and quantifier order. For normalized
quantities, include the defining factor and orientation when they affect the equality.
In review, cite the declaration and its defining expression. A compiled declaration
report verifies the Lean statement and its axiom closure. Check the docstring against the
source definitions separately.

When editing ported comments, retain the pinned source revision, author credit,
license and modification notice. Give the paper version and a numbered locator
when available. Check the cited upstream result against its declaration. When a
local proof supplies the cited conclusion, name that declaration and its premises.

### Process honesty

- **Never claim a build result without its exit code.** A seat once reported `lake` green while the build failed; since then the dispatcher re-runs the build at collection and a false green is a terminal lane offense. Report the command and the exit code; quiet output and elapsed time are not evidence.
- **Recompute every number you copy.** A value taken from a brief, an issue, a search result or another seat (a certificate bound, a table entry, a count) is recomputed from its definition before it is written into Lean, Scribe, a dossier or a PR body, and the recomputation command is reported.
- Use the canonical deposit writer for `Golden/Frozen/**`.
- Recompute frozen module pins from the scoped reports using the repository's
  `CanonicalStatementWriter` rules for declaration selection and ordinal ordering,
  and `StructuredCanonicalWriter` for JSON bytes. This preserves the escaping of
  identifiers with Unicode characters outside the Basic Multilingual Plane.
  Compare both revisions with the committed pin and report any remaining mismatch.
- **Check generated equations after proof cleanup.** Compare the declaration inventories in the
  scoped Lean reports, including generated equation names, types, and axiom closures. Preserve
  equations on which existing callers rely. If a proof needs an unfolding, use it in the rewrite
  itself. Name affected caller modules in `LEAN_TARGETS` when rerunning the scoped build and
  report. Selecting the defining module alone follows its imports. Compare the frozen statement
  pin where present.
  For changes to generated proof helpers such as `_simp_*` and `_proof_*`, check
  `include_in_statement`, actual baseline freeze membership, and references to the helper names.
  Report additions, removals, and changed types or axiom closures alongside the measured pins.
- **When a dispatcher assigns output paths, write exactly those.** `result.json` (a conclusion envelope, no logs inline) and `done.sentinel` at the assigned paths are the deliverable; your final prose message is not. A sentinel written while you keep running is worse than no sentinel — write it last, then stop.

## Prohibitions

- No `sorry` outside `D5/X_Frontier/`; the Lean admission harness owns this rule.
- No new axiom; the Lean admission harness and axiom policy own this rule.
- Never hand-write a status field; `agents/CONTEXT.md` and status derivation own it.
- Never hand-edit generated projections; their canonical producers own them.
- Never hand-edit the frozen ledger; the deposit door owns it.
- Never add a declaration to a frozen state member; this is a formalization discipline. State records contain all included module declarations; SL-008 checks the pin and declaration list against the current report and reports pin changes as Observe, with no cross-tree declaration-set monotonicity or invariance gate.
- Never modify the judge during formalization (CLAUDE.md §1.2 「形式化不改判官」): a formalization lane changes only content surfaces (D5, Blueprint, Reg declaration sources and content templates, digestion ledger, theory volumes); `tools/**` (StrataLint, lean-inspector, report producers and schedulers, scripts), the judge Interface/Impl packages, `.github/**` and other admission surfaces are out of scope. If the judge is wrong or blocks you, open or reuse an issue with the verdict and readings, report the blocker, and continue other mathematical work; do not carry a judge fix in the delivery.
- Never exceed directory capacity; `tools/StrataLint.Engine/Rules/RepositoryRules.Structure.cs` owns this rule.
- Never weaken the echoed statement to make a proof close; the statement echo and this fidelity gate own that obligation.
- Identify the applicable first-freeze admission basis in `CLAUDE.md` §3.2. For a book citation of an existing OmegaMath theorem, apply the publication rule in §3.2 and record the actual book location, the missing D5 GID and the original proof. Otherwise a wholly bind-only module has no admission basis, even with an atom requirement or promised downstream consumer.
- Never invent a "needs human review" outcome; `CLAUDE.md` 22 forbids human-review gates outright.

## What this skill does not own

- Path policy is owned by `tools/StrataLint.Engine/Coordinates/RepositoryPathPolicy.cs` and its registered policy data.
- Capacity limits are owned by `tools/StrataLint.Engine/Rules/RepositoryRules.Structure.cs`.
- Lean header shape is owned by the live harness and demonstrated by current tracked neighbours.
- Import direction is owned by the repository specification and its StrataLint rules.
- Main owns admission and freezing. The source theories repository owns atom coverage and digestion status.

This skill names each concern's owner without reproducing its definitions or thresholds. The prohibitions above are pointers that carry the owner's name. Discover each concern's current form from its owner; the harness is the judge.
