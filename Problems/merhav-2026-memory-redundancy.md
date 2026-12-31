---
slug: merhav-2026-memory-redundancy
bibkey: merhav2026individualwork
doi: null
url: https://arxiv.org/abs/2611.33984v1
triage: theorem
motivation_gids:
  - D5/S3/StatisticalMechanics/OneBitAnswer.positive_answer
  - D5/S3/StatisticalMechanics/OneBitEngine.minimum_budget
---

# Merhav’s memory and worst-case redundancy question

## Problem

Neri Merhav, *Universal Work Extraction from Individual Sequences by
Finite–State Information Engines*, arXiv:2611.33984v1, 25 November 2026,
§7.3, printed p. 20, poses the following question immediately after equation (7.12).

> (Lemma D.7 in Appendix D). Now the Kraft–type constraint is on the whole input $x^{N}$, not on each segment separately, and the argument of Theorem 5(a) yields only a shortfall of at least $[\ln S_{N/p}(A)-\ln s]/N$, which vanishes as $N\to\infty$. Whether memory can reduce the redundancy below $[\ln S_{q}(A)]/m$ is open.

[Section 7.3](https://arxiv.org/html/2611.33984v1#S7.SS3.SSS0.Px1.p1.2)

The first open question in §9, printed p. 23, gives the physical motivation.

> In the achievability part, the structure of $x$ is exploited entirely through the segment length, with no memory. In the converse, the segment length enters only through the requirement that $\ell$ be a multiple of $m$, while the memory enters through the penalty $(\ln s)/\ell$. So the converse does not exclude that an engine with a fixed segment length exploits structure beyond its segments through memory, e.g., a one–cell ratchet that remembers previous symbols. Whether this is possible for autonomous engines with fixed energies is open; it requires copying information from the tape into the memory, which appears to be costly under detailed balance.

[Section 9](https://arxiv.org/html/2611.33984v1#S9.SS0.SSS0.Px1.p1.1)

Fix a finite alphabet $\mathcal X$ of size $d\ge2$, positive integers $p,q$
and $kT>0$. Put $m=qp$, $A=d^p$ and $B=\mathcal X^m$. All logarithms are
natural. Write $H(P)=-\sum_aP(a)\ln P(a)$ with $0\ln0=0$.
For $b\in B$, let $t(b)$ be its empirical distribution of $q$ aligned,
nonoverlapping $p$-blocks and put $h(b)=H(t(b))$. Define
$$
S=S_q(A)=\sum_{b\in B}e^{-qh(b)},\qquad R_{p,q}=\frac{\ln S}{m}.
$$

An engine in $\mathcal E(m,s)$ has finitely many stages $L\ge1$ with
nonempty finite memories $S_r$ satisfying $\prod_r|S_r|\le s$.
Stage $r$ acts on $B\times S_r$ with finite dimensionless energies
$e_r=E_r/(kT)$, a continuous-time generator $Q_r$ with nonnegative
off-diagonal rates and zero row sums, and finite time $\tau_r\ge0$.
Its detailed balance condition and transition kernel are
$$
e^{-e_r(z)}Q_r(z,z')=e^{-e_r(z')}Q_r(z',z),\qquad P_r=\exp(\tau_rQ_r).
$$
Stages pass the segment forward in order. Each retains its updated memory
across segments. Inactive memories stay fixed. Each interaction contributes
$e_r(z')-e_r(z)$ to dimensionless work. Segment replacement costs zero work.

For $J\ge1$ and $x=(b_1,\ldots,b_J)\in B^J$, let $\widehat H_p(x)$ be
the entropy of all $Jq$ aligned $p$-blocks and let $W_E(x)$ denote expected
total dimensionless work. The question is whether
$$
\exists s\ge1\;\exists E\in\mathcal E(m,s)\;\exists\varepsilon>0\;
\forall J\ge1\;\forall x\in B^J,\quad
\ln d-\frac{\widehat H_p(x)}p-\frac{W_E(x)}{mJ}\le R_{p,q}-\varepsilon.
$$
All engine parameters, including the joint initial memory law, and the
margin are fixed before the length and input are chosen.

## Motivation

Theorem 5 supplies the memoryless benchmark. The whole-input Kraft bound
leaves room for a persistent memory to improve it. The
[fixed-engine capacity result](https://github.com/the-omega-institute/trureturing/pull/35443)
excludes vanishing shortfall on every constant tape. A uniform improvement
over the positive benchmark remains compatible with that obstruction.

## Gap

This tier 2 computational-frontier question uses the
[pinned Lean4Human formulation](https://github.com/lean4human/L4H-20261210-221138-8E02-MerhavMemoryAndWorstCaseEngineRedundancy/blob/5c63c2aca7c278335b382bb353907980c2403c14/lean/targets/proposition/Target.lean).
The overlap search covered Merhav’s two passages and Theorem 5,
Shtarkov’s minimax benchmark, the capacity formalization, D5, Problems,
pinned OmegaMath, Mathlib and repository issues.
[Research #495](https://github.com/the-omega-institute/trureturing-research/issues/495) ·
[Request #4432](https://github.com/the-omega-institute/trureturing-requests/issues/4432)

## Route

For singleton memories, backward exponential estimates through the ordered
stage fold give $\sum_b\exp(W_E(b))\le |B|$. Under the normalized Shtarkov
law $\pi(b)=e^{-qh(b)}/S$, some segment therefore satisfies
$W_E(b)\le\ln|B|+\ln\pi(b)$, giving shortfall at least $R_{p,q}$.

For sufficiency, let $c$ be `classBit` applied to the aligned reader and
the all-zero $p$-word. Put $r=\min_{i\in\{0,1\}}\pi\{b:c(b)\ne i\}$.
Both classes occur, so $0<r\le1/2$. Set $\tau=r/(1000q)$.
The first stage retains one bit initialized to false. A finite sequence of
singleton-memory refresh stages realizes the continuation estimate with
loss $\eta=\tau r/600$ per segment.

For either comparison label $i$, the finite-time exponential gives a
conditional gain of at least $\tau r/300$ on matching segments and
$-3\tau$ otherwise, after accounting for a telescoping bit penalty.
Choose a majority label in the proof. Either label works in a tie.
With $k$ minority segments, empirical entropy supplies
$$
Jq\widehat H_p(x)-q\sum_jh(b_j)\ge\frac{k}{4q}
\ge k(3\tau+\tau r/300).
$$
This also covers $k=0$. The engine never needs the majority label.
The remaining gain yields the explicit attainable margin
$$
\boxed{\varepsilon=\frac{\tau r}{600m}=\frac{r^2}{600000q^2p}>0.}
$$

## Falsifier

A cap-one engine beating the benchmark uniformly would defeat necessity.
An admissible alphabet and positive $p,q$ for which every product-two
engine fails the stated margin on some positive aligned input would defeat
the explicit construction.

## Evidence

The Lean theorem `OneBitAnswer.positive_answer` has literal
type `wishpool_target_prop`. `OneBitEngine.two_states_work_explicit` gives
the margin above. `admitsImprovement_iff` and `minimum_budget` give the sharp
memory threshold. The pinned target SHA-256 is
`e50c7fd927aa16e3153b88fb74736536a4747eec039e4d2baf44a81788678b8f`.
The [construction and hand proof](https://github.com/the-omega-institute/trureturing-research/issues/495)
are attributed to Codex Research session 01a2705a with Codex CLI contributors.
The [earlier partial Lean proof of necessity and the finite-time gain estimate](https://github.com/the-omega-institute/trureturing-requests/issues/4432#issuecomment-8206792122)
preceded the complete construction and the later regression tests.

[Original problem registration](https://github.com/the-omega-institute/trureturing/issues/48270)
· [Exact target admission](https://github.com/the-omega-institute/trureturing/issues/48270#issuecomment-8253697339)
· [Two-state construction](https://github.com/the-omega-institute/trureturing/pull/48483)
· [Local target and regression checks](https://github.com/the-omega-institute/trureturing-requests/issues/4432#issuecomment-8248582405)

## Triage

The statement resolves the pinned finite-time model of the question in §7.3.
It assumes an initial memory law fixed before the tape length and all inputs.

- **Proved inside the model.** For every $d\ge2$, $p,q\ge1$ and natural
  cap $s$, uniform improvement is feasible iff $s\ge2$. The proof
  constructs one fixed finite-time cascade attaining the displayed margin.
- **Binary specialization.** For binary $p=q=1$, $S=2$, $r=1/2$ and
  $\varepsilon=1/2400000$. The general argument includes nonconstant
  segment types, ties and tapes with no minority segments.
- **Remaining questions.** Optimal improvement at a given budget and extensions
  beyond the pinned ordered cascade remain unsettled. The formal model
  specifies the stage order, credits the stated energy changes and assigns
  zero work to replacing a segment. It does not model a clock, transfer
  apparatus, work reservoir or the cost of restoring the initial law.
  Physical implementation of the entire cascade by a single autonomous
  generator remains outside this result.

## ASSUMED-UNVERIFIED

The literature search does not establish historical priority. The Lean
statement concerns the ordered cascade and work convention above. Whether a
single autonomous device can implement that cascade with the same net gain
after accounting for control and memory preparation remains unverified.
The Lean proof alone does not establish external Lean4Human acceptance.
