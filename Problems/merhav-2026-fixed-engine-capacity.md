---
slug: merhav-2026-fixed-engine-capacity
bibkey: merhav2026individualwork
doi: null
url: https://arxiv.org/abs/2611.33984v1
triage: theorem
motivation_gids:
  - D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.result
---

# Merhav’s fixed-engine capacity question

## Problem

Neri Merhav, *Universal Work Extraction from Individual Sequences by
Finite–State Information Engines*, arXiv:2611.33984v1, §9, printed p. 23,
asks:

> Can some single engine in a fixed class $\mathcal E(m,s)$ attain $C(x)$ for every $x$? We expect not.

[Section 9](https://arxiv.org/html/2611.33984v1#S9.SS0.SSS0.Px5.p1.1)

Fix a finite alphabet $A$ with $q=|A|\ge 2$ and $kT>0$. For positive
integers $m,s$, the class consists of finite cascades on aligned $m$-cell
segments. Stage $r$ acts on $A^m\times S_r$, where each memory is finite and
nonempty and $\prod_r |S_r|\le s$. Each stage uses fixed finite real energies,
a fixed finite Gibbs-reversible continuous-time generator and a fixed finite
interaction time. Inactive memories are retained, the segment is passed
between stages in order and the switch does zero work. The dimensionless
work increment is $[E_r(z')-E_r(z)]/(kT)$. The joint initial memory law
belongs to the fixed engine and can correlate the memories.
[Section 3](https://arxiv.org/html/2611.33984v1#S3) ·
[Appendix D](https://arxiv.org/html/2611.33984v1#A4.E1)

For $J\ge 1$, let $w_J(E,x)=\mathbb E_E[W_{mJ}(x)]/(mJkT)$. The registered
claim is that some positive pair $m,s$ and one fixed $E\in\mathcal E(m,s)$
satisfy $\liminf_{J\to\infty}w_J(E,x)=C(x)$ for every deterministic one-sided
tape $x\in A^{\mathbb N}$, where
$C(x)=\sup_{m,s\ge1}\liminf_{J\to\infty}\sup_{E\in\mathcal E(m,s)}w_J(E,x)$.
The capacity supremum inside the liminf ranges over engines for each tape
prefix and length. The existential chooses its engine before either.
[Definition 1](https://arxiv.org/html/2611.33984v1#S3.E3)

## Motivation

The comparison isolates the cost of fixing one engine at one resource pair.
Merhav’s Theorem 4 uses an input-independent family with a growing segment
length, so it leaves the fixed-engine question open.
[Theorem 4](https://arxiv.org/html/2611.33984v1#ThmTheorem4)

## Gap

This is a tier 1 question stated in the 2026 preprint. The preregistration
records the exact question, the full finite-time scope and a bounded
literature check. It found only v1 in the arXiv history and title search,
no exact settlement in the first eight Crossref title hits and no related
identifiers in DataCite. Semantic Scholar returned HTTP 429. The registered
repository and antecedent checks found no competing settlement within their
recorded scope.
[Preregistration #35322](https://github.com/the-omega-institute/trureturing/issues/35322)

## Route

The reversible half-time kernel gives a positive Gibbs lower bound for each
stage’s full-time diagonal. Work weighting transposes the lifted kernels,
so the product is column stochastic and the all-stay path retains a
positive diagonal floor $\delta$. Restricting incoming blocks discards
at least the diagonal mass of each other block. With $M=q^m$, the
memory-transfer column sums are bounded by
$\lambda=M-(M-1)\delta<M$. The segment-first path identity and Jensen’s
inequality then give a fixed-engine work-rate limsup at most
$\ln(\lambda)/m<\ln q$.

The class-wide upper bound uses $\lambda\le M$ and the memory budget $s$.
On any constant tape a one-stage reset generator with singleton memory
gives the matching capacity lower bound. Its Gibbs law assigns the constant
block energy zero and every other block dimensionless energy $mc$, where
$0<c<\ln q$. At finite time $t$, the work per symbol is
$(1-e^{-t})(1-p)c$, where $p=[1+(q^m-1)e^{-mc}]^{-1}$ is the constant
block’s Gibbs mass. For each target below $\ln q$, choosing $c$, then
finite $t$, then finite $m$ gives a rate above that target at every
positive aligned prefix. The reset rates between distinct states are
positive and Gibbs-reversible, so this competitor lies in the source’s
connected-stage class. The upper bound also holds over the formal class
allowing reducible generators and zero interaction time.
[Source bridge and proof](../Library/Entropy/merhav2026individualwork.md)

## Falsifier

A lawful fixed engine whose work-rate liminf attains capacity on every
deterministic tape defeats the conclusion. The two proof obligations
meet on each constant tape, where the fixed-engine limsup is strictly
below $\ln q$ and the capacity equals $\ln q$.

## Evidence

The designated theorem is
`D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation.result`,
with literal type `Not claim`. The closed `claim : Prop` quantifies over
finite alphabets in universe zero. Its proof uses the universe-polymorphic
capacity and strict-gap results. Relabeling the finite alphabet by a bijection
to $\operatorname{Fin}(|A|)$ preserves every path sum, rate and capacity
and gives the equivalent preregistered formulation. Positive $kT$ is handled by the change
of units $e_r=E_r/(kT)$. The capacity and fixed-engine liminf use
extended reals and aligned prefixes. The official Mathlib declaration
closure uses `Classical.choice`, `Quot.sound` and `propext`.

## Triage

The admission basis is `open-problem-resolution` under #35322. The
designated result refutes the universal-attainment existential within the
registered autonomous finite-time model.

### What the settlement shows

- **Proved in Lean.** At each fixed engine, the strictly positive excluded
  diagonal mass gives a gap below $\ln q$ on every input. Every constant
  tape has capacity $\ln q$, so each is a witness against universal
  attainment.
- **Proved in the source.** Theorem 4 takes an outer limit over increasing
  block sizes after the inner length liminf. Its input-independent family
  remains compatible with the gap for each fixed member.
  [Theorem 4](https://arxiv.org/html/2611.33984v1#ThmTheorem4)
- **Open here.** Section 9’s separate questions about the advantage of
  finite memory and the shortfall on most inputs lie outside this
  settlement. The fixed-engine ceiling depends on the engine.
  [Section 9](https://arxiv.org/html/2611.33984v1#S9)

## ASSUMED-UNVERIFIED

The preregistration’s literature screen leaves unindexed work and
publication priority unverified.
[Search scope](https://github.com/the-omega-institute/trureturing/issues/35322)

The local report validates escape registration for
`tapePathProbability_sum`. Typed registrations for
`blockRestriction_colSum_le`, `physical_pathSum`, `meanWork_le`,
`oneStage_meanWork`, `finiteTime_workRate_limsup_lt` and
`constant_capacity` remain unfinished. Each needs a source-bound enrolled
readout and compiled four-slot evidence.
[Task #35322](https://github.com/the-omega-institute/trureturing/issues/35322)
