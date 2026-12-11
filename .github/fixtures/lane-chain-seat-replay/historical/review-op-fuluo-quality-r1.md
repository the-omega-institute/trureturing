# sshx review-triplet brief — `quality` seat — PR #19277 (Refute the Fu-Luo decoherence convexity conjecture (#19026))

You are ONE of three independent, context-isolated review seats (`architecture`, `quality`, `tests`) of a `consensus-rnd:sshx` run. You do not see the other seats. Return exactly one result envelope (shape at the end / contract appended).

## GoalArtifact (complete; include in visible_inputs)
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
revisions:
  - preserved delivered-head verification
```

## What to review
- PR: https://github.com/the-omega-institute/trureturing/pull/19277 (branch `lane/math/op-fuluo`, head commit `4030f0cd03245dd58cdd6981454d49154679caa4`); diff vs dev.
- Local worktree with the branch checked out: `/Users/macstudio2/trureturing/build/roadmap-36439-recovery/root/documented-postb-readiness/tmpwy23omm8/delivery` — READ-ONLY for `architecture`/`quality` (cat/grep/git/jq only); the `tests` seat MAY run verification commands there (`make lean`, scoped `lake build <module>`, `make emit`, Scribe test subsets) but must not edit, commit, or push. Anchor every reading to `git rev-parse HEAD` = `4030f0cd03245dd58cdd6981454d49154679caa4`.
- Target (authoritative text): ---
slug: fu-luo-decoherence-convexity
bibkey: fuluo2021decoherence
doi: 10.3390/e23121594
url: https://www.mdpi.com/1099-4300/23/12/1594
triage: theorem
motivation_gids:
  - D5/S3/Quantum/Decoherence/FuLuoDecoherenceConvexityRefutation.result
---

# Fu–Luo decoherence convexity is false

## Problem

S. Fu and S. Luo, *Quantifying Decoherence via Increases in Classicality*, Entropy 23 (2021), 1594, Section 3, after Proposition 3:

> We conjecture that D(ρ_S|Π, U) is convex in ρ. It seems that a proof may require some deep mathematics.

The [source note](../Library/Entropy/fuluo2021decoherence.md) identifies DOI 10.3390/e23121594. Issue [#19026](https://github.com/the-omega-institute/trureturing/issues/19026) fixes the universally quantified reading and the literal conventions.

### Statement echo

| Source clause | Lean counterpart | Scope |
| --- | --- | --- |
| Eq. (17), $J(\rho,\Pi)=1+\sum_i\langle i|\sqrt\rho|i\rangle^2$ | `J` | Standard pointer basis of `Fin d`; real part of the squared diagonal entry. Positive matrix square roots have real diagonal entries. |
| Eq. (18), $H_E=\bigotimes_i H_{E_i}$, each $U_{E_i}$ acts only on its own part | `EnvIdx`, `liftE` | Arbitrary local dimensions `k`; equality on every other coordinate. |
| Product initial state $\rho_E=\bigotimes_i\rho_{E_i}$ | `rhoE` | Each factor is the reused `DensityState`. |
| Eq. (21), $\omega_{ij}=\operatorname{tr}(U_{E_i}\rho_EU_{E_j}^\dagger)$ | `omega` | Exact lifted-operator trace. |
| Eq. (22), $\rho'_S=\rho_S\circ\Omega$ | `finalState` | Entrywise multiplication. |
| Eq. (27), $D=J(\rho'_S,\Pi)-J(\rho_S,\Pi)$ | `D` | Same environment and detector family for each input. |
| Convexity in $\rho$ | `claim` | Every dimension, product environment, local-unitary family, two density states and $0\le t\le1$; Jensen inequality. |
| Refutation | `result` | Negation of that complete claim. |

There is no extra physical hypothesis. `CStarMatrix.ofMatrix.symm` is the coordinate equivalence from the reused density-state representation to matrices. The conventions in `claim` are the literal preregistered expressions; `DensityState` and `ProbeComponentRigidity.probe` are reused in the proof construction.

## Motivation

The conjecture asks whether the increase in the square-root classicality functional behaves convexly under mixing. A partial-decoherence example distinguishes it from complete dephasing and from the quadratic quantifier $F$.

## Gap

The literature screen recorded in #19026 found no settlement among the source, Qureshi–Qureshi (arXiv:2512.19617v4), Zhang–Wu–Fei (arXiv:2312.12800v1), Fu–Luo–Zhang (Front. Phys. 2022; arXiv:2604.20118v1), Fu–Luo (2019), and Lieb's concavity results. The Crossref record has six citing works and no recorded correction or update; Europe PMC reported zero PMC citations. These are bounded source readings, not an exhaustive priority claim.

The full texts of Luo–Sun, DOI 10.1007/s41884-023-00096-y, and Wu–Zhang–Fei, DOI 10.1007/s11128-024-04637-x, remain unread beyond previews. Literature completeness is `ASSUMED-UNVERIFIED`.

## Route

Use four system coordinates and four qubit environments, each initially $|0\rangle\langle0|$, with local detector matrices $(X,X,Z,Z)$. The overlap matrix is

$$\Omega=\begin{pmatrix}1&0&0&0\\0&1&0&0\\0&0&1&1\\0&0&1&1\end{pmatrix}.$$

Put $v_0=(1,1,\sqrt3,\sqrt3)^T$, $v_1=(1,-1,\sqrt3,-\sqrt3)^T$ and $\rho_b=v_bv_b^\dagger/8$. Their midpoint is $M=(\rho_0+\rho_1)/2$. Positive square-root certificates give

$$D(\rho_0)=D(\rho_1)=\frac5{16},\qquad D(M)=\frac38,$$

so the Jensen gap is $1/16>0$. The module's sole public theorem `result` refutes `claim`; the matrix and square-root evaluations are consumed private helpers. Each theorem is `bind-only`: finite cases, applications of existing results and normalization. The admission basis is `open-problem-resolution (#19026; Refuted)` and the computational utility is a certified refuting instance. No atom or cover is involved.

## Falsifier

A fidelity failure would be an environment lift that changes other coordinates, a non-product environment, nonunitary detectors, non-density inputs, or using a different quantifier. The public definitions retain the source's local lifts, product state, overlap trace, Hadamard final state and $J$ difference; the proof constructs the unitary and density certificates. If the exhibited midpoint satisfied the conjectured Jensen inequality, the refutation would fail.

## Evidence

Kernel evidence: `D5/S3/Quantum/Decoherence/FuLuoDecoherenceConvexityRefutation.result : ¬ claim`. Every public declaration's axiom closure is contained in `{propext, Classical.choice, Quot.sound}`. There is one public theorem and no published owner declaration.

The public result is the designated refutation result (`basis=refutes`) and is exempt from four-slot escape registration (CLAUDE.md §3.9).

Experiment: [Fu–Luo numerical and exact checks](https://github.com/the-omega-institute/trureturing-experiments/tree/eeed8ecf26ac69c7fb6632b104f8e8f5187943a7/docs/reports/fu-luo-2021-decoherence-convexity-refutation). Command: `python3 check.py` in that directory, exit 0 (`RESULT PASS 0`); script SHA-256 `70c69c3e11d14e0bf6ad278d557d2ee9d8ebaaeffe67489e0700b76ddbadc1ad`. The pinned script checks the literal controlled unitary and partial traces exactly with SymPy for $d=4$, and the finite numerical scopes below with NumPy.

## Triage

Tier 1, settlement kind `small-case`; the universal 2021 conjecture is **Refuted**.

### What the settlement shows

| Item | Evidence kind | Conclusion and boundary |
| --- | --- | --- |
| Universal convexity | Kernel-checked: `result` | A $d=4$ instance contradicts convexity. The exact values and positive square-root certificates are private steps in its proof. |
| Even-dimensional family | Computed: pinned experiment | At $p=1/4$, $m=2,3,4$ ($d=4,6,8$), degenerate-detector gaps are $0.062500$, $0.083333$, $0.093750$, agreeing to tolerance $10^{-6}$ with $(1-1/m)p(1-2p)$. The uniform formula for all $m\ge2$ and $0<p<1/2$ is open as a formalization; no general Lean theorem is delivered. |
| Full-rank and interior-overlap robustness | Computed: pinned experiment | At $p=1/4$, $d=4,6,8$, $\varepsilon=a=1-b=2^{-20}/d$, gaps are $0.062154$, $0.083004$, $0.093456$, each above $13/256$. A uniform quantitative perturbation theorem is open. |
| Moderate perturbation | Computed: pinned experiment | At $p=1/4$, $d=4,6,8$, $\varepsilon=0.01$, overlaps $(a,b)=(0.1,0.9)$, gaps are $-0.141472$, $-0.170989$, $-0.178687$. These instances do not violate convexity. |
| Dimensions two and three | Open; finite search computed by pinned experiment | Seed `20261019`, 20,000 random instances per dimension, found no positive Jensen gap. This does not prove convexity in either dimension. |
| Odd dimensions | Open | No uniform odd-dimensional statement is proved here. |
| General family proof | Open | A separate theorem requires a real consumer or settlement goal. |
| Quadratic functional $F$ | Literature reading: source Eq. (31), Proposition 4 | It is a different functional; its convexity is unaffected by this refutation. |

**Mechanism (explanation).** The overlap matrix preserves the lower two-coordinate coherence block while suppressing other off-diagonal entries. Mixing changes the square-root diagonal sums differently before and after that partial dephasing. A difference of concave classicality functionals need not be convex; the displayed instance supplies the strict violation.

**Nearest surviving statement (literature consequence, not a new Lean theorem).** Under complete dephasing the output is diagonal, so its square-root diagonal-square sum is the trace, equal to one. Thus $D=1-\sum_i\langle i|\sqrt\rho|i\rangle^2$; the concavity statement for $J$ in the source yields convexity for that complete-dephasing restriction. The source's Proposition 4 on $F$ remains outside the refuted conjecture, and the source's other proved propositions are not refuted by this instance.

## ASSUMED-UNVERIFIED

Literature completeness and worldwide priority are `ASSUMED-UNVERIFIED`, including the two unread citing full texts named above. Numerical family and robustness checks have exactly the finite scopes in Triage. Uniform family and perturbation theorems, low-dimensional convexity, and odd-dimensional classifications remain open. The complete-dephasing explanation is not delivered as a Lean theorem.
- Implementation seat's envelope (data, not authority): `/Users/macstudio2/trureturing/build/roadmap-36439-recovery/root/documented-postb-readiness/tmp7vien5na/flights/675888fa5fe51969253888b1/attempt-1/result.json`
- Files (computed with `git diff --name-status origin/dev...HEAD` at dispatch time): 
A	Blueprint/D5/S3/Quantum/Decoherence/FuLuoDecoherenceConvexityRefutation.md
A	Blueprint/D5/S3/Quantum/Decoherence/FuLuoDecoherenceConvexityRefutation.scribe.cs
A	D5/S3/Quantum/Decoherence/FuLuoDecoherenceConvexityRefutation.lean
A	Golden/Frozen/state/D5/S3/Quantum/Decoherence/FuLuoDecoherenceConvexityRefutation.lean.json
A	Library/Entropy/fuluo2021decoherence.md
A	Problems/fu-luo-decoherence-convexity.md

## Review focus (all seats) — apply `## Reasoning Discipline`: reference frame, 美不美 verdict with the specific defect, verified vs ASSUMED-UNVERIFIED, BlockingAuthority for every blocking finding (name BOTH conjuncts: the GoalArtifact term the work fails + the evidence in the work), depth-bound stops.
1. **Statement fidelity**: the public theorem(s) state exactly the target (open problem / atom clause); no weakening, no invented hypothesis, no definitional tautology; grader traps: witness-vs-universal, instance-vs-general, conditional-vs-unconditional, pointwise-vs-operator, proof-internal-vs-addressable, mechanism-vs-outcome.
2. **Escape content (CLAUDE.md §3.2)**: for every public theorem check the PR body's `proof_shape` / direct frozen dependencies (GID + statement_id) / `escape_witness` (on the LIVE proof path, not smuggled) / module `admission_basis`. The module-level admission bases are `escape-witness` and, for a preregistered, literature-checked EXTERNAL named open problem only, `open-problem-resolution` (CLAUDE.md §3.2, owner 2026-09-15: a bind-only proof does not refuse such a resolution; check its conditions (a)–(d) — only the settling declarations and consumed helpers, honest per-declaration `proof_shape`, `OpenProblemResolutionClaim` + dossier + literature check, §3.3 utility unchanged); under `escape-witness` reject every wholly bind-only first-freeze module, including upstream wrappers and atom-required bridges. Atom prose, API/coverage needs and future consumer promises grant no exception. Bind-only helpers and companions, public or private, are allowed when another declaration of the delivery or the existing tree uses them on its live proof path (a live `consumer → prerequisite` edge; §3.2 「有消费的辅助声明」); reject an unused one, and do not ask for a consumed helper to be inlined. A consumed helper never supplies the module's escape witness or admission basis; the module must still have its own valid escape witness or settle under `open-problem-resolution`.
3. **Duplicate / bind-first**: equal-or-stronger statement in D5 or pinned Mathlib? (`git grep` statement shapes; def-level duplicates too; the seat's search trace is a claim — verify it.)
4. **Artifact shape**: header shape: a NEW module (first freeze) has a SEVEN-line header — `utility:` on line 6 (SL-031) and line 7 ends with ` -/`; a pre-existing module without `utility:` keeps six lines (the field is optional in `RepositoryRules.Helpers.cs` `HeaderPattern` and is required only where `UtilityAdmissionRule` sees a first state pin). `tools/scripts/agent/header-check.sh` accepts exactly these two shapes — treat it, not this brief, as the arbiter, generality tag vs weakest import, GID = path, natural bucket + capacity (read `DirectoryFileLimit` from the owner file), Blueprint `.scribe.cs` mirror and emitted `.md` mirror every conjunct symbol by symbol, scribe formula taxonomy, every import consumed by a declaration (unused import = false ledger edge).
5. **Frozen state**: ONE builder commit carrying module + mirror + its state record; no hand edits to `Golden/Frozen/**` beyond door output; state pin and declaration inventory match the current module report, and direct dependencies are resolved from source imports.
6. **PR body**: provenance triple (skill / carriers / mixing), echo table, search trace, readings with exit codes and HEAD; no vague-word substitutes for measurements.

## Seat-specific bias
fidelity/non-hollowness: statements faithful to the cited mathematical target (clause-to-Lean correspondence); DEFINITION fidelity: every object the source defines by a formula (a kernel, an energy, a count, a predicate) must appear in Lean either as that literal defining expression or with a PUBLIC identity theorem equating the Lean definition to the source expression, and the covered statement must refer to the source-defined object — a mathematically equivalent replacement definition without an addressable public identity is a fidelity FAIL; no weakening/strengthening/added hypotheses; conclusion not True/tautology; both sides of every equation independently anchored; read the EMITTED `.md` value by value — every rendered parenthesis/grouping must match the source (a `Grp`-rendered `n·(xy+xz+yz)` reads `nxy+xz+yz`); no private helper restating a frozen theorem; proof_shape/escape_witness/admission_basis per public theorem audited against the elaborated proof; companions have honest directed edges; PR body readings (exit codes, HEAD, #print axioms) and provenance triple present.

## Publication boundary and carrier composition

**"One builder commit."** `skills/codex-formalize/SKILL.md` Step 7 introduces it as: *"Before pushing,
inspect the complete **deposit-and-cover** delta and create one builder-owned commit"*, and the Step 7
postcondition ("the complete intended delta is in one explicit builder commit") is that sentence's
postcondition. Its scope is the **door output** — the state record, the coverage moves, the
Problems dossier and any mirror the door regenerated — not the whole lane. `CLAUDE.md` §6.1 separately
requires committing and pushing each logical unit as it compiles, so a lane necessarily has earlier
content commits; reading Step 7 as "one commit for the entire lane" makes the two requirements
unsatisfiable together. Judge whether the **deposit-and-cover delta** is in one
commit; do not require the Lean module to be in it.

**Carrier composition.** `CLAUDE.md` §5.11 assigns every verification task to codex-cli: review rounds (architecture, quality and tests seats), mirror checks, judgement-form checks and completion audits. nyxid-oracle takes reasoning tasks only. A review round uses three codex-cli verification seats. §5.2 and §5.8 then require the record to state that the round was judged by a single model family and makes no model-diversity claim; a record that states this is compliant. Treat as a finding only a record that claims model diversity for such a round, or that names a carrier the round did not use.

## The PR body is part of the delivery — judge it under CLAUDE.md §2.10 and §5.2

§2.10 forbids 「思考转录、实施日记、评审对话、命令流水、回执副本和重复快照」 in a pull request body and says it
overrides this file's other retention requirements. Apply it sentence by sentence, with this test: delete the
sentence — can a reader still tell what the CURRENT state is? If yes, it was narrating the past and should not be
there; if no, it belongs, possibly rewritten as a statement of current state. The four shapes that have actually
occurred: a `Post-Body Correction` section; quoted review dialogue; `initial` / `staged` / `attempt N` rows in a
doors table (an intermediate retry is not a result — every row must be a final reading); and pending-tense
sentences such as 「to be dispatched」 or 「will be added after review」.

Do NOT over-apply it. §2.10 keeps 「结论、必要读数、验证状态及未解决的问题」. An unresolved local gate written as an
open boundary with its readings is required, not a violation. A structural constraint that a failed step once
revealed — for example that a resolution claim must be emitted after the freeze — belongs in the body stated as a
current property of the door; only the chronology has to go.

§5.2 independently requires the CURRENT review layout to be disclosed: which seats, at which head, with which
carriers, the approve/reject/abstain tally, which approvals are carried forward from an earlier round and why, and
how any disagreement was adjudicated. A body that says only 「three codex-cli seats」 with no round-specific
standing is a §5.2 omission. Carrier fallback under §5.11 (an unavailable pool) is compliance when disclosed, not
a finding.

The standing table lists EVERY completed round at every head (`tools/scripts/agent/openproblem/standing-check.py`
rule 1; a table holding only the latest round was the #8422 round-3 blocking finding). Those rows are the §5.2 tally and
carry-forward disclosure, not process history: the §2.10 deletion test does not apply to them, and asking the lane to
delete closed-round rows is not a finding (#9066 round 3, #9099 round 2 each spent a round on it). What §2.10 removes
from the standing section is narration — what a seat said, what was fixed and when — not the rows and tallies.

## Verdict set and blocking rule
`approve` / `comment` / `reject`. A `reject` must cite the exact file:line, the GoalArtifact term violated, the evidence in the work, the failure class (mistake / omission / uncertainty within the trust boundary). Advisory items go under `comment` findings and do not block.

## Result envelope (exact)
{"conclusion": {"verdict": "approve|comment|reject", "role": "quality", "head": "4030f0cd03245dd58cdd6981454d49154679caa4", "blocking_findings": [{"file_line": "...", "claim": "...", "goal_term": "...", "evidence": "...", "failure_class": "..."}], "advisory_findings": ["..."], "fidelity_check": "...", "escape_content_check": "...", "duplicate_check": "...", "artifact_shape_check": "...", "ledger_check": "...", "verified_commands": ["<cmd> → EXIT=<n>"], "assumed_unverified": ["..."], "visible_inputs": ["GoalArtifact(complete)", "PR diff @ 4030f0cd03245dd58cdd6981454d49154679caa4", "<prior label: repo-prior-exposed | external-prior-exposed>"], "reasoning_discipline_note": "..."}, "log_ref": "<path or identifier>"}

## Clarifications that bind this review (open-problem-resolution deliveries)

- **Definition fidelity and reuse.** CLAUDE.md §4.3 requires reusing an existing frozen owner rather than restating it. CLAUDE.md §3.2 condition (a) bars companion theorems from an open-problem-resolution module, including a standalone "public identity" theorem.
  - So, for these modules, a reused frozen definition satisfies definition fidelity when it is equal to the source's expression on the source's stated domain, the Scribe definition node displays the source's expression, and the equality is proved inside the proof wherever the proof relies on it. A missing public identity theorem is then not a defect.
  - A *new* definition must still be the literal source expression.
- **PR-body provenance.** The independent judgement-form/mirror seat is named once, as a carriers-and-roles fact (CLAUDE.md §5.2). The completed-round standing table is required provenance.
  - A sentence narrating an implementation sequence ("Freeze order: …", "Production order: …") is process narration under §2.10: report it if present.
  - Naming the reviewer seat in the carriers-and-roles line is not narration.

## Verdict use (sshx review truth table)
Return `approve` when no blocking finding remains, with any advisories under `advisory_findings`. Return `comment` only if you judge that another review pass is genuinely required before approval, and say why. Return `reject` only with a blocking finding that carries the required fields. A round in which every seat returns `comment` cannot finish, so do not use `comment` as a softened approval.

Read the whole delivery, including the full live PR body, in one pass, and list **every** blocking finding you see in that pass. A finding held back for a later round costs a whole extra review round.

When the preregistration issue records a convention for a source notation that Lean cannot state literally, judge the definition against that recorded convention.

## Blocking-finding contract (sshx beta.49, binding)
Each blocking finding must name both of the following:
- the GoalArtifact term the delivery fails: a `normalized_goal` clause, a `constraints` item or a `success_criteria` item, or the CLAUDE.md rule cited in this brief;
- the evidence in the delivered branch that shows the failure: file:line, a failing command with its exit code, or a wrong value.

It must also carry these fields:
- `trigger`: the state or input that causes the failure;
- `trigger_actor`: who or what created that state;
- `trigger_path`: exactly `ordinary-operation`, `nonstandard-deliberate` or `malicious`;
- `mechanism_family`: a stable label for the mechanism;
- `recorded_occurrence`: a pre-run, independently existing incident, PR verdict or documented precedent, or `none`.

A finding whose `trigger_path` is not `ordinary-operation` and whose `recorded_occurrence` is `none` is advisory, not blocking. Fixtures you create during this review show reachability only; they are not recorded occurrences. Findings that name fewer than both conjuncts are advisory.

## Worktree is read-only for review seats
Do not merge, rebase, commit, reset, stash or switch branches in this worktree, and do not push. For fresh-dev checks, `git fetch origin dev` and use pinned object reads: `git show <commit>:<path>`, `git grep <pattern> <commit> -- <path>` and `git diff <base> <head> -- <path>`.

Do not create another worktree, including under `/tmp`, `/private/tmp` or `$TMPDIR`. If a check needs another worktree, report it to the caller, who follows CLAUDE.md §6.1.

Builds and tests may run in the assigned worktree; they must leave `git status --short` empty and `git rev-parse HEAD` equal to the assigned head.

## Import rule (binding, every lane)
A direct import of the module that defines a constant the delivered module uses is correct even when that constant is also reachable transitively ("import where consumed"). A Mathlib import whose single deletion still compiles is not a blocking finding. For `D5.*` imports judge by constant ownership: an import is required exactly when some constant the module uses is defined in the imported module itself; a `D5.*` import used only as a relay for other modules' constants is a blocking finding (the freeze would record a false frozen prerequisite).
