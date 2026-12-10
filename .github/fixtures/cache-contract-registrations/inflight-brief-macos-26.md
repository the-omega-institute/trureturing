# sshx implementation-seat brief — lane `op-a077864` — A077864 (probe-verified; same-PR deposit; open the PR, no auto-merge)

You are the single `implementation_worker` (codex-cli). Return exactly one result envelope (contract appended). Follow `skills/codex-formalize/SKILL.md` (state machine 0→8; Step 6 fidelity gate; Step 7–8 doors; 5⁗ report fields) and `CLAUDE.md` 5⁗. Long commands in the foreground; judge by bare exit codes; never pipe a judgment command.

Before assigning this mathematical lane, check the current remote-tracking branches for modules already in flight. In the dispatch checkout run `mise -C Meta/inflight-modules exec http:trureturing-inflight-modules -- /usr/bin/env -C "$PWD" trureturing-inflight-modules "$PWD"` when `Meta/inflight-modules/mise.toml` exists. Otherwise run `bash tools/scripts/agent/inflight_mods.sh "$PWD"`. Check the open PRs alongside the module list.

## GoalArtifact (complete; cite in visible_inputs)
```yaml
raw_user_input: |
  /goal 使用 /sshx 最高效率推进数学形式化工作, 1席gpt pro, 其他都使用codex cli, 实现使用codex cli, 独立复用worktree 工作,
  检查主checkout lean缓存够热, 及时pr 到dev并同步, 持续到2027年. 实施codex cli. gpt pro 搜索, 找项目适合解决的开放问题,
  持续然后努力解决这些开放问题. 也没有必要吊在一个问题上, 持续搜接近的.
  「主要服务开放问题」「开始」(2026-09-04)
normalized_goal: |
  Through 2027, continuously advance real mathematical formalization in this repository via the sshx protocol,
  PRIMARILY IN SERVICE OF OPEN PROBLEMS: a ChatGPT-Pro (nyxid) seat searches for open problems (external literature
  and repo-internal open nodes) that this project's frozen Lean/Mathlib infrastructure is suited to attack; codex-cli
  seats probe and implement them in reused isolated worktrees; every result lands as a PR to dev carrying kernel-verified
  content with an escape witness (CLAUDE.md 5⁗), frozen-ledger entry, Blueprint mirror and honest body, passes the
  review triplet, is merged, and the main checkout is re-synced. Do not dwell on one problem: when a problem stalls,
  record the honest open state and move to a nearby problem; keep searching nearby problems continuously.
constraints:
  - CLAUDE.md invariant frame (no sorry outside X_Frontier; no new axiom; bind-first; library-before-proof; echo fidelity; no human-review gate; provenance triple in PR bodies; small PRs; 5⁗ escape content — bind-only corollaries never land alone).
  - Implementation seats follow skills/codex-formalize/SKILL.md; use the canonical freeze writer for Golden/Frozen/**.
  - Carrier composition (user 2026-09-02 + /goal 2026-09-04): every multi-seat stage = exactly ONE nyxid-oracle (ChatGPT Pro) seat + all remaining seats codex-cli; NO isolated-token-subagent seats; which named seat gets the nyxid seat is drawn by a mechanical random source per stage; `tests` review seat is never nyxid. Implementation and probe seats are codex-cli. codex 429/queueing → wait and retry, never substitute. CARRIER FALLBACK (CLAUDE.md §5.11 `WorkerDelegationContract`, not an exception to the above): when a paired carrier is unavailable before a flight opens, or a flight exhausts its finite same-carrier retry budget, the stage reopens the assignment on the highest-priority eligible untried carrier from the WorkerMode list, and only abstains when no eligible untried carrier remains. So a stage whose nyxid-oracle pools all return no answer legitimately runs all-codex-cli; what §5.2 then requires is DISCLOSURE of the carrier failure and the resulting layout change, with the honest statement that the judging surface is a single model family and is not a diversity claim. A provenance record that discloses such a fallback is COMPLIANT, not a self-declared violation; a record that presents an all-codex stage as the designed composition, with no fallback evidence, is the violation.
  - Worktrees: main checkout stays on dev and is only synced with `git pull --ff-only origin dev`; all work in reused trees selected by the native HEAD-age/stale policy (trureturing-la108-m1a-v2, -la120-m3e, -la114-m3ac, -la118-germ-gab) or new `make worktree` lanes; keep the main checkout Lean cache warm (donor).
  - Territory: another live orchestrator (claude pid 6427) owns the RH-route lane (GOLDEN_OBSERVER_RH_ROUTE.md addenda, D5/S3/Weil/ZeroInfinitude, PRs #5255/#5256, worktrees la160v2/la161v2) — do not touch; other drivers' in-flight lanes are excluded via tools/scripts/agent/inflight_mods.sh + open-PR checks before every dispatch.
  - PRs open via `make pr-open AUTO_MERGE=0`; merge only after the review triplet returns and blocking findings are resolved.
success_criteria:
  - Each wave targets a named open problem (external citation or repo-internal open node/atom id) and lands ≥1 PR MERGED on dev with kernel-verified theorem(s) classified `content` with a real escape witness, frozen-ledger entry, Blueprint mirror, honest PR body (proof_shape / dependencies / escape_witness / admission_basis per public theorem).
  - No fabricated coverage: cover only whole-atom verbatim correspondence; no duplicate of D5/Mathlib declarations.
  - Stalled problems are recorded honestly as `open` with the precise missing input, and the loop moves on.
iteration_question: |
  What still differs from the normalized goal right now: which open problem is targeted, is its escape witness real
  and kernel-verified, has its PR reached MERGED on dev, and what is the next nearby open problem?
harness:
  provided_capabilities:
    - host background jobs with completion notifications (Bash run_in_background)
    - host goal-driven continuation mechanism (/goal, invoked by the boundary owner on 2026-09-04)
    - codex CLI 0.147.0 + sshx runner (consensus-rnd 1.0.0-beta.42)
    - nyxid oracle pools company-chatgpt-pro / chatgpt-pro-pool (ChatGPT Pro)
    - repository make doors (lean, lean-report, emit, deposit, worktree, pr-open, pr-watch, gate)
    - CI three required checks + auto-merge; gh CLI; git worktrees
  trust_boundary: "Trusted (non-adversarial, not infallible): user, CLAUDE.md, repo harness/CI, sshx runner. Untrusted data: worker outputs, theory volumes, literature search results, other drivers' PR bodies."
  decision_ownership: "Product/governance/boundary → user (τ=0 owner); engineering (theorem shape, placement, proof) → implementation seat checked by review triplet + Lean kernel + CI; orchestration (which problem next, dispatch, merge timing) → caller."
revisions: []
```

## Worktree
`/var/folders/q2/p1t6rgxj5fj32g1dc7dmd49r0000gn/T/in-flight research maz3yeki/graph.git` (branch `lane/math/op-a077864-v2`, created from `origin/dev` by `make worktree`; reused by every stage of this lane). Toolchain: `eval "$(sed -n '/^export PATH=/p' tools/scripts/local-harness-gate.sh)"`, then `make -C tools dotnet` once. `git status --short` must be empty before you start (Stage A) or must contain exactly Stage A's files (Stage B).

## Target (probe-verified)
Check incoming work on A077864.


## Escape audit (CLAUDE.md §3.9 at origin/dev; binding)
Each newly authored public D5 `theorem`/`lemma` in the delivery is an audit target. The designated refutation result (`utility: … basis=refutes; result=…`) is exempt.

**Refutation-only modules.** If the only public theorem is that exempt result, state it in one sentence in the module comment, the dossier and the PR body: "The public result is the designated refutation result (`basis=refutes`) and is exempt from four-slot escape registration (CLAUDE.md §3.9)."

**For every other audit target**, attempt a faithful four-slot registration in the same delivery:
- Write `Reg/D5/<the module's mirrored path>.lean`, using a typed `Contract.Registration` whose `readout` applies an already-enrolled template.
- Search `Reg/Support/**`, for example `PointwiseEqualityRegistrations`, `PointwiseOrderRegistrations`, `GuardedEqualityRegistrations`, `IffRegistrations`, `ExistentialWitnessRegistrationTemplates` and `DependentFamily`, and the existing `Reg/D5/**` mirrors for a template that lawfully reads the theorem's statement.
- Follow `skills/codex-formalize/SKILL.md` "Escape-audit delivery" and spec A5.5/A5.6.
- Compile the Reg module through `make lean LEAN_TARGETS="<the delivered modules and every frozen module you re-pin, dotted>"`.
- Before the push, record the registration as "pending CI reading"; never write `declared_validated` without the CI reading.
- After pushing the delivery head, read the DTR finding for each audit target from its required CI `current` job: run `gh run view <run-id> --log --job <current-job-id>` and search the `DTR-` lines. Report each finding with the run id and job id; `DTR-Declared` means complete.

**If registration is missing, invalid or blocked** (no lawful template, failed E1–E8 or bridge checks, or missing evidence):
- Open one issue for this delivery, or reuse the lane's existing one: `gh issue create --title "Escape audit unfinished: <module>" --body-file …`.
- Name each audit target, the concrete template gap or failure verdict with its readings (for example `DTR-Unregistered` from the required CI `current` job for the pushed delivery head, with its run id and job id), and the missing evidence.
- Link the issue in the module comment (one line), the dossier and the PR body, and state that the escape audit is unfinished.
- Continue the delivery.

**Never:**
- modify the judge (`tools/**`, inspector, judge Interface/Impl packages);
- force a wrong template;
- weaken a theorem or add bind-only wrappers;
- claim `declared_validated` without the compiled evidence and the CI reading.

Report registration as complete or unfinished with its linked issue; never write "paused".

## Directory capacity (SL-003)
Before adding a file, count the target directory on fresh `origin/dev` (`git ls-tree --name-only origin/dev <dir>/ | wc -l`); the admission limit is 96 entries. `Library/Quantum` (96) and `Library/QuantumStates` (97) are full: put a new quantum note in a registered Library domain directory with room, such as `Library/QuantumBounds/` or `Library/QuantumChannels/` (count it first); never add a file to a directory that already holds 96 or more entries.

## Foreign projections
`make emit` may rewrite projections of other deliveries (e.g. `Blueprint/D5/S3/VertexAlgebra/MonsterTwistedOctonionNorm.md`). Before every commit, `git diff --name-only origin/dev...HEAD -- Blueprint; git diff --name-only -- Blueprint` must name only this lane's `.scribe.cs`/`.md`; restore any other path to the exact `origin/dev` bytes (`git checkout origin/dev -- <path>`). A delivery that changes another module's projection is a blocking review finding.

## Scribe binders
**Same-delivery owners (reuse sweep).** Check every helper and every closed local `have` also against every other declaration of this delivery (all delivered modules, private included): a local fact that restates an earlier declaration of the delivery, or a specialization of it, is replaced by an application of that declaration (move the declaration earlier if needed; it stays private unless another module consumes it). `exact?` does not see private same-module declarations, so test each candidate by a compiled direct application.

**The settling theorem shows its full statement.** The Scribe node of `result` (and of every public theorem) renders the full proposition it proves: for `result : claim` (or `¬ claim`) the formula expands the claim's body (for instance through a `ClaimBody()` helper shared with the `claim` definition node), never `X("claim")` or another bare reference to the name. A theorem node whose formula is only the name of a definition is a blocking mirror finding.

Every formula in the Scribe mirror is closed: (1) each public definition's displayed formula binds ALL of its parameters with their types (e.g. `∀ (V : Type) (G : SimpleGraph V) (C : Finset V), condense G C = …`), never leaving `V`, `G`, `C` free; (2) Lean instance arguments (`[Fintype V]`, `[DecidableEq V]`, `[Group G]`) are rendered as anonymous bracket items (`Seq(…, OpenBracket, Call("Fintype", v), CloseBracket, …)`), NEVER as named binders (`All("FV", Call("Fintype", v), …)` leaves `FV` unused and is a FAIL); (3) every named binder occurs in its body. Before Stage A ends, read the emitted `.md` formula by formula and check (1)–(3).

## What the settlement shows (CLAUDE.md §3.6)
The `Problems/` dossier states the new information the settlement yields, each statement marked proved in this module, computed (with the command) or open. Refuted: the failure mechanism (which hypothesis or structure the witness breaks) and the nearest statements that survive. Proved: the decisive mechanism (identity, invariant, estimate) and how far it extends (relaxed hypotheses, sharpness, neighbouring questions the argument settles). Both: what changes for the source's other results that relied on the conjecture. Write it inside the dossier's `## Triage` section as a `### What the settlement shows` subsection: the dossier's `##` sections are a closed set (Problem, Motivation, Gap, Route, Falsifier, Evidence, Triage, ASSUMED-UNVERIFIED) and a new `##` heading fails the Problems catalog check. Do not add new statements to this module; list follow-up candidates in the envelope under `follow_up_candidates`.

## Reuse every existing declaration (CLAUDE.md §3.1, §4.3)
Before writing any `def`, `abbrev`, `instance` (named or anonymous), `structure` or `notation`, public or private, fetch `origin/dev` and search for an existing one by content: the modules you import and their D5 owners (an imported module that already provides the `Fintype`/`DecidableEq` instance or the operator is the most frequent duplicate), `git grep origin/dev -- D5` for the defining expression and its equivalent textbook forms (`Matrix.circulant` for a shift, `Matrix.vecMulVec v (star v)` for a rank-one projector, `Matrix.diagonal (Pi.single k 1)` for a basis state), and pinned Mathlib. If one exists, use it directly (remove `private` at the owner if needed; no wrapper or forwarding lemma). List every searched declaration with command, exit code and hit in the PR body search trace.

## PR body session line (CLAUDE.md §5.2)

## Steps

**Build the selected modules.** Run `make lean LEAN_TARGETS="<the delivered modules and every frozen module you re-pin, dotted>"`. Lake reads matching artifacts from its local cache and builds missing targets and dependencies in the worktree.

**Emission scope.** The doors (`make deposit`, `make emit`) choose their own scope (CLAUDE.md §8.2); no whole-library report is required. Run `make emit` twice and require the second run to report 0 changed. If you use `FromLiterature`, the note file MUST appear in `git status` — a `LibraryNoteRef` pointing at a file that is not in the diff is a mirror-check FAIL.

**Header and helpers are checked by tool, not by eye.** Before Stage A ends run `tools/scripts/agent/header-check.sh <module>.lean` (EXIT=0; the `digest:` line must be ≤ 99 characters and line 6 must end the comment with `-/`). In Scribe, never hand-roll a `Call`/grouping helper that emits raw `Open`/`Close` tokens — use the landed `Parenthesized(...)` and the existing `Call("val", …)` convention (`git grep -n "Parenthesized\|Call(\"val\"" Blueprint/D5 | head`); never append `Land` inside an `Aligned` row (each parenthesised clause is its own item). These three were mirror-check rejects on skolem/zaremba (2026-09-05).

**A proposition-valued `private def` is a theorem.** CLAUDE.md §3.2's declaration-level rules (bind-only ban, escape-witness listing, open-problem-resolution condition (a)) apply to every declaration whose type is a `Prop`, whatever keyword introduces it: `private def foo : row 2 0 = 4 ∧ … := by …` is a private theorem and must be classified and listed exactly like `private theorem foo`, or inlined as a `have`. Counting only `^private theorem` and using `def` for proofs hides declarations from the count; two Stage-A seats did this on 2026-09-19 (`row_two_base` in barry; seven completeness/identity defs in ballantine) and both were rejected by the pre-freeze judgement-form seat. Before Stage A ends, run `#check` on every remaining `private def` and confirm its type is not a `Prop`; the brief's zero-tolerance count includes proposition-valued `private def`s.

**Every displayed formula is closed.** Each public definition's Describe formula binds all of its parameters with their types (`∀ (V : Type) (G : SimpleGraph V) (C : Finset V), condense G C = …`), never leaving `V`, `G`, `C` free; Lean instance arguments (`[Fintype V]`, `[DecidableEq V]`, `[Group G]`) are rendered as anonymous bracket items (`Seq(…, OpenBracket, Call("Fintype", v), CloseBracket, …)`), never as named binders (`All("FV", Call("Fintype", v), …)` leaves `FV` unused); every named binder occurs in its body. Before Stage A ends, read the emitted `.md` formula by formula against these three points.

**Public surface is deliberate.** Every non-`private` declaration (defs, instances, helpers) becomes part of the frozen module AND must be mirrored by a Describe node; before Stage A ends, make every helper that no public statement mentions `private`, give any public instance an explicit name, and mirror the remaining public defs with their defining expression (big kernel-decided tables: a node stating the type and describing the list). A public helper without a Describe node was a mirror-check reject (zarembav3, 2026-09-05).

**Private lemmas are frozen and judged one by one (§3.2).** The module state record pins every included declaration of the module, private
ones included, and review seats apply §3.2 to each pinned theorem: a `private lemma`/`private theorem` whose whole proof is
definition unfolding plus normalisation (`rfl`, `simp`, `simp only [...]`, `simpa using ...`, `omega`, `ring`, `linarith`,
`ac_rfl`, `decide`, `norm_num`, `Nat.mul_mod`-style rewriting, `Fin.ext`/`congrArg` projections — in any sequence) is bind-only.
A bind-only helper is allowed when another declaration of the delivery uses it on its live proof path (§3.2 「有消费的辅助声明」);
an unused one is a reject even when private and even when the module has content elsewhere. Before Stage A
ends: for every private theorem/lemma, record in the PR body's Declarations section its `proof_shape` and, if it is bind-only, its
consumer; delete a bind-only helper that nothing uses. Do not inline consumed helpers or merge declarations at the cost of build
performance. A consumed bind-only helper never supplies the escape witness: the open-problem-resolution basis still settles
through the `result`, and the escape-witness basis still needs a content theorem.

**The source statement is quoted, not paraphrased (open-problem lanes).** The Describe node of the public `claim` (and of any definition the source states in words, such as an Observation that defines the object) carries the source sentence VERBATIM — typography as printed (`n ≥ 1`, `⌊n/4⌋`, `|Pd | − |diam(Jn (x))| ≤ 1`), with the page number — followed by the encoding (letters, indices, carriers) and any counting convention the paper fixes by example. The `Problems/` dossier and the `Library/` note quote the same sentences. Paraphrase in any of the three was a reject from three review seats on two lanes (op-jaco29 round 1, op-abelian4 round 1, 2026-09-18); a paraphrase after the freeze costs a prose commit, a full re-take of every delivered-head reading and one more review round.

The judge seed derives the SDK root from `dotnet --list-sdks` when `DOTNET_ROOT` is unset. If a custom SDK installation is in use, set `DOTNET_ROOT` to the host root containing `sdk/<dotnet --version>` before the scoped doors; a check that never reached the engineering stage is not a check reading.

**A settlement's dossier says what it shows.** Besides the source quotation and the witness or proof, the `Problems/` dossier states the new information the settlement yields. `Refuted`: (i) the failure mechanism (which hypothesis or structure the witness breaks), (ii) the nearest statements that survive. `Proved`: (i) the decisive mechanism (identity, invariant, estimate), (ii) how far it extends (relaxed hypotheses, sharpness, neighbouring questions the same argument settles). Both: (iii) what changes for the source's other results and questions that relied on the conjecture. Write it under `## Triage` as a `### What the settlement shows` subsection: the dossier's `##` sections are a closed set, and a new `##` heading fails the Problems catalog check. Mark each statement proved in this module, computed (with the command) or open. Do not add a new statement to this module; report it in the envelope as a follow-up candidate.

**Imports are minimal and each is consumed.** Before Stage A ends, delete each direct `import` alone (process substitution) and recompile; keep only imports whose deletion breaks the build. Tactic imports (`Mathlib.Tactic.Ring`, `Lean.Elab.Tactic.Omega`, …) are almost always already transitively provided — an unused direct import is a false ledger edge (tests-seat reject on #5537). Put the per-import EXIT table in the PR body instead of a prose "consumption" table. Never use the umbrella `import Mathlib`: import the specific `Mathlib.*` files (find them with `#min_imports` or by bisecting); an umbrella import is trivially "necessary" under single deletion and hides the real dependency edges.

**Provenance is typed, not prose (applies to the Scribe step).** Decide per public statement: does the atom / your Describe prose / the docstring call it a known result (named author, year, "classical", a cited arXiv)? Then the Scribe node uses `AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/<Area>/<key>"))` and you add the L-plane note `Library/<Area>/<key>.md` (frontmatter: bibkey, authors, year, title, doi or arxiv, claim, strata_touched, license: citation-only, triage: anchor; copy an existing note under `Library/` as the template). `FromRepo()` is only for statements genuinely first derived in this repository; mixed modules tag the literature statement FromLiterature and the new corollary FromRepo. A known result tagged FromRepo was a quality-seat reject (#5537, 2026-09-05) and costs a full redo because cover receipts bind the Scribe hash.
1. **Pre-flight dedupe (mandatory, on CURRENT dev)**: `git fetch origin && git merge origin/dev` (verify `git merge-base --is-ancestor origin/dev HEAD`); then for each public theorem AND each new `def`: `git grep -n -F '<name>' origin/dev -- D5`, a CONCLUSION-SHAPE regex grep built from the conclusion's core symbols (e.g. `git grep -n -E '<sym1>.*<sym2>.*<sym3>' origin/dev -- D5` — names and binder variables differ across buckets; the tests seat caught a miss this way on #5406), and an `exact?`-style trial application of any candidate frozen theorem in `lake env lean --stdin` (exclude `X_Frontier`), plus `grep -n -i '<key tokens>' /var/folders/q2/p1t6rgxj5fj32g1dc7dmd49r0000gn/T/in-flight research maz3yeki/ordinary/OUT_MODS` (in-flight lanes). Any hit that already covers the target ⇒ report `already-landed`/`duplicate` and STOP (no deposit). Record every command with hit/no-hit in the PR body.
1′. **Classify before implementation (`CLAUDE.md` §3.2, open-problem-resolution lane):** this lane settles an EXTERNAL NAMED open problem that was preregistered before any Lean (see the Target). Under §3.2 「开放问题结算依据」 the settling public `result` may be bind-only and still be frozen, provided conditions (a)–(d) hold: (a) the public surface is only the definitions the settlement needs plus `claim` and the one `result` — no companion theorem, no public wrapper, no public helper lemma; (b) every declaration reports its true `proof_shape` (bind-only is written as bind-only); (c) the Scribe carries `OpenProblemResolutionClaim` (Stage B) and the `Problems/` dossier; (d) the §3.3 utility header is judged as usual. So do NOT stop because `result` is bind-only; DO stop if you would need a second public theorem. Every PRIVATE theorem/lemma is still judged one by one under the bind-only ban (see the paragraph above): keep it only if it is genuine content, otherwise inline it as a `have`. Report `proof_shape`, `escape_witness` (or `none`) and `admission_basis: open-problem-resolution (#<issue>; <Proved|Refuted>)` in the module's second comment block, the PR body and the envelope.
2. **Module**: new Lean module `D5/S1/Recurrence/Invariants/TrinomialOddDiagonalRationalSeries.lean` (bucket capacity checked per SKILL.md Step 5: read `DirectoryFileLimit` from `tools/StrataLint.Engine/Rules/RepositoryRules.Structure.cs`; count `git ls-files` of the Lean dir and the Blueprint dir). DEFINITIONS: whatever the atom defines by a formula must be defined in Lean by THAT expression (or a public identity theorem to it must be exported and included in the covered statement) — never a merely equivalent replacement (cf. #5510). Header line 5 MUST be `   anchors: []` (theory-volume labels such as `PZG-6.217` are NOT canonical external anchors — SL-015 turns admission red, cf. #5485); copy header/shape from a current tracked neighbour; SEVEN-line header for a new module: `utility: <record>` on line 6 (SL-031, syntax in `tools/StrataLint.Engine/Rules/TheoryGeneration/UtilitySyntax.cs`) and line 7 ends with ` -/` (six lines only for a pre-existing module that carries no `utility:`); run `tools/scripts/agent/header-check.sh` BEFORE `make deposit` — it accepts exactly those two shapes; `generality:` = weakest import (`sed -n 2p` each D5 import; `I` if any is `I`). Bind frozen declarations (never re-prove them; every import must be consumed by a declaration — an unused import is a false ledger edge). Validate every imported `D5.*` module and the named utility inputs with the current scope report; Closed imports may be unregistered, and dependency edges come from source imports. No `sorry`, no new axiom; `#print axioms` on every public theorem = `[propext, Classical.choice, Quot.sound]`.
3. **Blueprint mirror** `Blueprint/D5/S1/Recurrence/Invariants/TrinomialOddDiagonalRationalSeries.scribe.cs` (`StatementSource.FromAuthor(<Formula>)` for Theorem/Proposition/Lemma; formula mirrors every conjunct; private `FormulaDsl` helpers are the landed convention; VISIBLE grouping must use the `Parenthesized` helper — `Grp(...)` emits TeX braces that print NO parentheses (a rendered `n·Grp(xy+xz+yz)` reads `nxy+xz+yz`); never put a relation node inside `LatexGroup.Items` (uncovered corpus shape `precedence:relation` → CI red); BEFORE the doors run `dotnet test tools/tests/StrataLint.Scribe.Tests/StrataLint.Scribe.Tests.csproj --configuration Release --filter FullyQualifiedName~FormulaCorpusInventoryTests` (must exit 0; report counts); then run `make lean-report-prepare LEAN_TARGETS="<the same list>"` and `make lean-report-scoped LEAN_TARGETS="<the same list>"` (both EXIT=0), `make emit` EXIT=0 and READ the emitted `.md` value by value, checking that every displayed parenthesis matches the atom AND that every quantified variable is emitted with the SAME symbol in binder and body — `Bound("gamma", …)` with a Greek `γ` body is a mirror defect, cf. #5464; and that ℕ/ℤ division `/`, `%` and floors are rendered as integer division (floor notation or a named operator with the convention stated in the Describe prose), NEVER as `Formula.Fraction` — a fraction for `Nat.div` is a mirror defect, cf. #5472). Run the Scribe test suite subset that renders your document (report the counts). **If this lane settles an external named open problem, the `OpenProblemResolutionClaim` node and the `Problems/` dossier are written in Stage B, after the door freezes the host — emitting them before the deposit exits 2 with `invalid-problem-resolution-source`, and no pre-freeze state satisfies that validator. The `Library/` note is the opposite: `FromLiterature` needs it in the tree during emission.**
4. `make lean LEAN_TARGETS="<the delivered modules and every frozen module you re-pin, dotted>"` EXIT=0 (the build lock is shared by every worktree). Fidelity gate (SKILL.md Step 6): compiling witness `example`s for hypothesis satisfiability and domain inhabitance; conclusion not `True`; no definitional tautology; grader-trap checklist.
5. **Deposit** (same PR, same tree; external named open problem under CLAUDE.md §3.2 「开放问题结算依据」): before any freeze, independently confirm the module's declarations and the §3.2 open-problem-resolution conditions (a)–(d): the delivered public surface is only the definitions the settlement needs plus `claim` and the one settling `result`; every private theorem/lemma is either genuine content or inlined. Then, in ONE command, `B="$(git merge-base HEAD origin/dev)" && git merge-base --is-ancestor "$B" HEAD && make deposit GID=D5/S1/Recurrence/Invariants/TrinomialOddDiagonalRationalSeries.result BASE="$B"` (`origin/dev` is shared by every worktree and moves while other seats fetch; `B` is the dev commit this tree actually merged, so pass that SHA, never the moving ref; freshness against the latest dev is the CI merge-tree check) EXIT=0 (on `LEDGER_ALIGN_FAILED` / `dependency-not-ready`: STOP, report `open`, no retry, no hand edits; on `DEPOSIT_HEADER_CHECK_INVALID … ancestor`: merge origin/dev, re-run `make lean LEAN_TARGETS="<the delivered modules and every frozen module you re-pin, dotted>"`/`make lean-report-prepare LEAN_TARGETS="<the same list>"`/`make lean-report-scoped LEAN_TARGETS="<the same list>"`, late dedupe, then repeat this step’s deposit command with a freshly computed `B` — a continuation, not a redo). Check the NEW Freeze event's `prerequisite_frozen_node_ids` (expected empty unless a D5 module is imported); report the mapping.
6. ONE builder commit: `git status --short`, `git diff --check`, `git add -A`, `git commit -F <msgfile>` with subject `A077864 mathematical research lane`; worktree clean. Skip the local full gate and name it under `not_run`; the doors choose their own scope and the required CI check supplies the full gate. Report the door exit codes and rejected rules; host noise does not stop you, but a content-level red you caused does.
5′. **Re-verify the protected-base ancestry in the SAME command as the deposit.** `make deposit` and
`make deposit` resolves `BASE=origin/dev` from the shared remote-tracking ref at the moment they run,
not at the moment you fetched. `origin/dev` advances several times an hour in this repository — other drivers
land PRs, and the orchestrator may merge a governance PR while you are mid-doors. When it moves past your lane
HEAD the header pre-check stops with `DEPOSIT_HEADER_CHECK_INVALID protected base must be an ancestor of HEAD;
merge origin/dev into the lane first` (EXIT=2). So write the check and the door as one command:

    git merge-base --is-ancestor origin/dev HEAD && make deposit GID=<gid> BASE=origin/dev

Verifying the ancestry once at the start of the run does not protect the deposit: the whole Lean build sits
between the two, and that is exactly the window in which dev moves. **This stop is mechanically recoverable and
is not a lane redo**: it writes no frozen state (`frozen_state_written: false`), touches no `Golden/Frozen/**`,
and leaves SL-008 untouched. Recovery is `git fetch origin && git merge origin/dev`, re-verify the ancestry,
re-run `make lean LEAN_TARGETS="<the delivered modules and every frozen module you re-pin, dotted>"`, `make lean-report-prepare LEAN_TARGETS="<the same list>"` and `make lean-report-scoped LEAN_TARGETS="<the same list>"`, **re-run the late dedupe of item 6′ on the fresh `origin/dev`**, then
the deposit. It does not count against the third-non-mathematical-redo stop line of CLAUDE.md §3.6 ④. Report the
stop line verbatim and the `origin/dev` SHA before and after.

6′. **Late dedupe (mandatory, right before the push):** `git fetch origin` again and re-run the Step-1 name + conclusion-shape searches against the FRESH `origin/dev` (the fleet lands modules within hours of a preregistration — #5423 froze the Erdős–Straus families one day after their atoms were preregistered and three review seats rejected the lane for re-proving them). If a frozen owner of any target statement appeared: STOP the doors for that statement, report `verdict: partial` with `collision-late` naming the GID, and do not open the PR — the orchestrator converts the lane to cover-only / bind.
6‴. **Readings anchored to the DELIVERED head, re-taken there.** After the last commit you will push — the one whose SHA the PR reports as its head — run the readings AGAIN on that commit and report those: `make lean LEAN_TARGETS="<the delivered modules and every frozen module you re-pin, dotted>"`, `make emit` (twice, second run 0 changed), the direct `lake env lean` of the module, `#print axioms` for every public declaration, the rendered-token check, the document-relevant Scribe suites. Skip the local full gate and name it under `not_run`; the required CI check supplies that reading. Reviewers compare the anchor SHA with the PR head: a Verification table anchored to any other commit, including the pre-deposit merge commit that is "byte-identical for the module", is a superseded reading, whatever the diff says. The `make lean-report-scoped LEAN_TARGETS="<the same list>"` reading may stay at the commit where the door consumed it, stated as such. If a dev merge lands after the head was pushed, do not relabel; the next commit gets its own re-taken table. Every count comes from a command you ran.

6⁗′. **The Search trace names the commit it was taken over**, as a fact about a moment, never as "fresh `origin/dev`" or "at push": write `readings over commit <40-hex> (the origin/dev tip at <UTC time>)`, with every command and its count; any open-PR search must be run AFTER this PR is open and must report this PR itself as a hit (cf. #8479 round 3, #8511 round 1).
6⁗. **No time-sensitive status, and no process narrative, in the PR body (CLAUDE.md §2.10 + §5.2).** §2.10 is explicit that 「思考转录、实施日记、评审对话、命令流水、回执副本和重复快照」 do not go into a pull request body, and it overrides this file's other retention requirements. Four shapes have each cost a review round in this lane family, all of them written by the orchestrator, and two seats blocked on them independently at 10/10 confidence (#8188, 2026-09-16):
  - a `## Post-Body Correction` section, or any sentence of the form 「上一版这里写的是 X,已改成 Y」. A correction is made by rewriting the passage into the CURRENT state together with the reason it is that way; what an earlier version said is not a result.
  - review dialogue — 「the quality seat found that …」, 「that reading is wrong and the seat is right」. The corrected table, label or reading stands on its own; the judgement account is not the PR body.
  - command chronology in the doors table — `initial git fetch`, `staged pre-freeze make emit`, `initial annotated make emit attempts (exit 2)`. **An intermediate retry is not a result.** Every row is a final reading. If a failed intermediate step reflects a constraint that still holds (e.g. the resolution claim and Problems dossier must be emitted AFTER the freeze because the validator requires their declaration to be an existing frozen-state member), state that constraint as a current property of the door — not as 「第一次跑挂了,于是……」.
  - pending-tense sentences — 「评审三席尚未运行 / to be dispatched / pending / TBD」, and any promise that something will be added later. They are false by the next round (cf. #5499, #8184, #8188, #8190).
  The test to apply to every sentence before it goes in: **delete it — can the reader still tell what the CURRENT state is?** Yes ⇒ it was about the past, remove it. No ⇒ rewrite it as a statement of current state.
  What §2.10 DOES keep: 「结论、必要读数、验证状态及未解决的问题」. An unresolved local gate stays, written as an open boundary with its readings and why it is not a pass — never as a retry story.
  §5.2 still requires the review layout to be disclosed, and it is disclosed as CURRENT STATE, written by the orchestrator once seats have returned: which seats at which head, their carriers, the approve/reject/abstain tally, which approvals are being carried forward and why, and how any disagreement was adjudicated. **Write the subsection from the first publication of the body**, as a statement of current state: a PR opened before any review round has one that reads 「Review standing at <head>: no round has returned at this head; tally approve 0 / reject 0 / abstain 0; carried-forward approvals: none.」 That is not a placeholder — it is the true current state, and it is replaced wholesale, never appended to, when a round closes. Omitting the subsection is what fails: five seats across three lanes and both carriers reported its absence as a blocking §5.2 omission on 2026-09-16 and 2026-09-17, because a reader cannot tell an unreviewed delivery from one whose review was simply not written down. What remains forbidden is a promise — 「recorded after a round closes」, 「三席待派」, any bracket left unfilled in the delivered body. A seat reported a body with no round-specific layout as a blocking §5.2 omission (#8184, 2026-09-16), so the subsection must name the round, not just say 「三席 codex-cli」.
  Two further §5.2 defects were reported as blocking on 2026-09-17 and are ruled out here by construction.
  **(a) Name the orchestrator's own carrier and model, not only its role.** 「the orchestrator read the source, derived the argument and ran the sweep」 attributes the work but leaves the reader unable to recompute the independent source count, which is the one thing §5.2 asks for. Write the carrier: 「Claude Code orchestrator on Anthropic Claude Opus 5, measured directly」.
  **(b) Do not count model families you have not established.** 「four producing carriers in three model families」 is an overclaim: the sshx `WorkerDelegationContract` itself records that whether `codex-cli` and the oracle are distinct model families is `ASSUMED-UNVERIFIED`. State the part that is verified — the number of seats, the number of distinct carriers, and the vendor split (ChatGPT Pro and codex-cli are OpenAI; the orchestrator is Anthropic) — and mark family-distinctness `ASSUMED-UNVERIFIED` in the same sentence. A smaller claim that survives is worth more than a larger one that a seat deletes.
7. `git push -u origin lane/math/op-a077864-v2` EXIT=0; write the PR message file `/var/folders/q2/p1t6rgxj5fj32g1dc7dmd49r0000gn/T/in-flight research maz3yeki/ordinary/pr-op-a077864.md` (first line = title; body = provenance triple【skill 上下文 / 载体与分工 / 混合方式】+ 「目标与来源」(open problem / atom id / issue) + 回声表(每条 clause ↔ Lean binder/hypothesis/conclusion) + 检索留痕(commands + hit/no-hit) + 「逃逸内容」表(per public theorem: `proof_shape`, direct frozen deps GID + statement_id, `escape_witness`, and module `admission_basis`) + 读数(exit codes, HEAD, `#print axioms`, Scribe counts, module state path and statement pin, source import mapping) + 「未做」). Then `make pr-open HEAD=lane/math/op-a077864-v2 MESSAGE=<that file> AUTO_MERGE=0`; report `PR_WATCH_RESULT` and the PR number. After the PR opens, do not push again.

## The PR body has a fixed skeleton, and its first section is the provenance block

Eleven blocking findings across four lanes in one day were PR-body defects, not mathematics. Every one of them
is ruled out by writing the body in this order and nothing else in the first section:

```
<title line>

question_answered: <issue number and the question>
dominating_theorem_search: <scope, method, found | not-found-in-searched-scope>

## Provenance
  skill context
  session ID (CLAUDE.md §5.2): the orchestrator's host session id with its resume command (Claude Code:
  `CLAUDE_CODE_SESSION_ID`, `claude --resume <id>`) and the implementation seat's own codex rollout UUID
  (`~/.codex/sessions/<date>/rollout-<time>-<UUID>.jsonl`, `codex resume <UUID>`) — one line under the skill-context line;
  a recovery pointer only, no transcript or log content
  carriers and roles: search (name the track that surfaced the candidate — the standing ChatGPT-Pro arXiv search
  rounds or the standing codex-cli journal-corpus rounds; a single-seat search stage is codex-cli under sshx and is
  not a fallback — writing "codex-cli because a browser seat cannot run in-repository dedupe" read as an undisclosed
  fallback and was a quality reject, #9066 round 2), the orchestrator WITH ITS OWN CARRIER AND MODEL, probe, implementation
  seat count / carrier count / vendor split — and NO model-family count
  review seat layout, mixing mode and standing, as ONE table of completed rounds:
      | round | head | seat | carrier | decision |
  tallies per round, carried-forward approvals, disagreement adjudication
  orchestrator-verified vs seat-self-reported

## Statement echo
  | source clause | Lean counterpart | fidelity |   — every clause mapped, and every binder or conjunct
  that has NO source clause listed explicitly with why it is not a weakening

## <the rest: result, declarations, placement, verification, boundary>
```

Four rules decide most of the rejections, and each was reported by seats in two carriers:

1. **§5.2 says 「正文顶部必载三项」 — at the top, and complete there.** The review-seat layout, the mixing mode,
   the tally, the carried-forward status and the adjudication are part of 「载体/分工」 and 「混合方式与核验范围」,
   so putting them in a later section leaves the top block incomplete. One lane had the block at the top and the
   standing 150 lines below it and was still blocked.
2. **The standing table exists from first publication and lists the CURRENT round's seats and carriers**, even
   though their verdicts do not exist yet — that is what lets a reader recompute the independent review-source
   count. A PR with no round yet writes the head, a zero tally, `Carried-forward approvals: none.` and
   `Disagreement adjudication: none.` **The seat-to-carrier assignment is a fact, not a placeholder**: the brief
   names which seat is nyxid-oracle for round 1 (the orchestrator draws it before dispatching you); write
   `architecture nyxid-oracle / ChatGPT Pro, quality codex-cli, tests codex-cli` (or the drawn variant) — a row
   saying "seat assignment is not established at first publication" was a blocking §5.2 finding (#8511).
3. **No sentence about what any seat found.** Not the findings, not the accepted replacements, not which round
   they were confined to, not a summary of them. The table carries seat, carrier and verdict; the corrections
   stand in the artifacts. This one has bitten hardest: the sentence that gets added is almost always written
   while trimming other narration.
4. **No claim about the work you did not measure at the delivered head.** Do not say the head's parent equals
   `origin/dev` (it stops being true when dev moves), and do not describe an edit you intended rather than the
   one you made — each of those was a separate blocking finding. Before writing 「now X is Y」, run the command
   that shows it.
5. **Every verification reading carries the head it was measured at.** Never caption a table
   「all at the delivered head」 unless every row was executed there. The pipeline makes that caption false by
   construction: Stage B measures at the builder commit, the lane then merges dev, and the delivered head is a
   later merge commit. Three lanes were blocked on exactly this in one day (#9020 rounds 1 and 2, #9037 round 2;
   six independent seat-runs across three carriers). When the lane has merged dev since measuring, write both
   halves:
   - **Per-module readings transfer, and you must show why.** Give the byte-identity command with the delivered
     paths spelled out, not a `<the paths>` placeholder:
     `git diff --quiet <measured-head> HEAD -- <path1> <path2> …` exits 0.
   - **Repository-wide readings do NOT transfer.** Counts that range over the whole tree — the Scribe graph's
     `receipt-free` / `wired` / `truth-anchor`, any tree-wide grep total — change with every dev merge. Either
     restate them at the delivered head, or keep the measured-head value and say plainly that it is a
     measured-head reading and why the difference is tree-wide growth rather than a change in this delivery.
   Do **not** rerun a freeze, a deposit or an emit merely to repair an attribution: the readings are sound, the
   label was wrong. A reading you did not run yourself is marked seat-reported (§5.2), never written as yours.

**L-plane notes need a DOI or an arXiv id (Scribe emit fails otherwise: `requires a DOI for academic citation`, EM v2 attempt 1).** For a DOI-less classic (Kotzig 1964, Laguerre 1880s, Moser 1953, Erdős 1950 …) do NOT invent or borrow a DOI: attest through a DOI/arXiv-bearing secondary source that STATES the theorem (a survey, a modern paper, a textbook chapter with DOI), make the note about THAT source (its authors/year/title/DOI), put the original attribution inside `claim`, and say in the Describe prose "X (year); literature attestation via Y (year), Theorem N". Verify the DOI online before writing it.

## Result envelope
`conclusion` = {"verdict":"success|open|already-landed","pr_number":<n>,"branch":"...","head":"...","module_path":"...","gid":"...","theorem_names":[...],"print_axioms":{...},"exit_codes":{"make_lean":n,"make_lean_report":n,"make_emit":n,"deposit":n,"gate":n,"push":n,"pr_open":n},"clause_table_empty_dropped":true|false,"search_trace":[...],"collision_check":"...","imports_used":{"<import>":"<using declaration>"},"state_path":"...","module_statement_id":"...","source_imports":["<module>"],"proof_shape":{...},"escape_witness":"...","admission_basis":"...","scribe_tests":"...","plan_deviations":[...],"assumed_unverified":[...],"open_reasons":[...],"visible_inputs":["GoalArtifact(complete)","probe envelope","worktree files","repo-prior-exposed"]}; `log_ref` = a path.
