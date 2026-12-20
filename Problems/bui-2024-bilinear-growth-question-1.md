---
slug: bui-2024-bilinear-growth-question-1
bibkey: bui2024growthbilinearii
doi: null
url: https://arxiv.org/abs/2110.15060v4
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/OrderedTrees/LeafGapCount
---

## Problem

For $d \ge 1$, take a strictly positive seed $s \in \mathbb{R}^d$ and
a bilinear map $\mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}^d$
with coefficients $c^{(k)}_{ij} \ge 0$. Put $s$ at each leaf of each full
ordered binary tree with $n$ leaves and apply the map at each internal
vertex. Let $g(n)$ be the maximum over all coordinates of all root
values, and let $\lambda = \lim_{n \to \infty} g(n)^{1/n}$ be the growth
rate. Question 1 asks whether every such system admits $r \in \mathbb{R}$
and $a,b > 0$ such that

$$
a n^r \lambda^n \le g(n) \le b n^r \lambda^n \qquad (n \ge 1).
$$

[Question 1](https://arxiv.org/pdf/2110.15060v4#page=4) · [Section 2 definitions](https://arxiv.org/pdf/2110.15060v4#page=5) · [Source note](../Library/LinearAlgebra/bui2024growthbilinearii.md)

## Motivation

Theorem 1 bounds $g(n)$ above and below by $\lambda^n$ times
powers of $n$ that can have different exponents. Question 1 asks whether
one exponent always suffices, as in the matrix growth comparison
preceding the question. The ordered-tree leaf-gap count gives related
context for organizing trees by their leaf data.
[Theorem 1](https://arxiv.org/pdf/2110.15060v4#page=3)

## Gap

A bound by powers gives room for logarithmic growth. A counterexample
needs a strictly positive seed and a nonnegative coefficient tensor,
with estimates on the maximum over all bracketings at the system's
actual growth rate. A single bracketing supplies only a lower bound
for that maximum.

## Route

Use $s = (1,1)$ and the product

$$
(x,y) \ast (u,v) = \left(xu,\, xu + \frac{yu+xv}{2}\right).
$$

The first coordinate is always $1$. The second starts at $1$ and
at each parent equals $1$ plus the mean of the two child values, so
it is at least $1$ and gives the largest coordinate. For child leaf
counts $p,q \ge 1$, the inequality $4pq \le (p+q)^2$ gives

$$
1 + \frac{(1+\log_2 p)+(1+\log_2 q)}{2}
\le 1+\log_2(p+q).
$$

Starting at the leaf value, induction gives an upper bound of
$1+\log_2 n$ for every tree with $n$ leaves. A complete binary tree
of height $k$ has $2^k$ leaves and gains exactly $1$ per level,
attaining the bound there.

## Falsifier

The attained maximum satisfies $g(2^k) = 1+k$ and has growth rate
$\lambda = 1$. For $r \le 0$, an eventual upper bound on the dyadic
subsequence would give $1+k \le b(2^k)^r \le b$. For $r > 0$,

$$
\frac{1+k}{(2^k)^r} \to 0 \qquad (k \to \infty),
$$

which contradicts every positive lower constant. The two cases
exclude even eventual bounds with a shared exponent.

## Evidence

For each $n \ge 1$, a comb supplies an eligible tree. Every tree with
$n$ leaves belongs to the finite collection of trees of height at most
$n$, so a maximizing tree and coordinate exist. The estimate
$1 \le g(n) \le n$ squeezes $g(n)^{1/n}$ to $1$.

Lean uses the coefficient tensor indexed by $\mathrm{Fin}(2)$ in each
slot. The coefficients of $xu$ in both outputs are $1$, and the
coefficients of $yu$ and $xv$ in the second output are $\tfrac{1}{2}$.
All other coefficients are zero. The tensor evaluation agrees with
the displayed product at every vertex. Uniqueness of the greatest
value and of the limit identifies the maximum and the rate in the
proposed bounds.
[Issue #43729](https://github.com/the-omega-institute/trureturing/issues/43729)

## Triage

Tier 1. The witness answers Question 1 in the negative under the
stated real-coefficient and strictly positive seed hypotheses, which
allow zero coefficients. The classification `proof_shape: content`
reflects the substantive proof steps. The recurrence gives the
all-bracketing upper bound, complete trees attain it on dyadic leaf
counts, and those values rule out every common exponent.

### What the settlement shows

- The private Lean lemmas `eval_fork_snd`, `complete_score`,
  `dyadic_maximum`, and `growth_rate` establish the recurrence,
  the complete-tree score, the exact dyadic maximum, and the rate,
  respectively. At rate $1$, the dyadic maximum $1+k$ grows
  unboundedly and its ratio to $(2^k)^r$ tends to zero for each $r>0$.
- For each $n \ge 1$, apply the private lemmas `eval_snd_ge_one` and
  `score_le_log` to a maximizing tree and use `score_eq` to identify
  its score. This gives $1 \le g(n) \le 1+\log_2 n$. The estimate
  $1 \le g(n) \le n$ from `score_le_leaves` also supplies a two-power
  bound of the form in Theorem 1 for this system.
- The public theorem refutes Question 1 and is the designated
  refutation under the four-slot registration exemption in CLAUDE.md §3.9.
  `D5/S3/Combinatorics/OrderedTrees/BuiQuestionOneRefutation.result`
- The pruned-tree and minimal-dominating-set estimates have their
  own proofs cited immediately after Question 1. Question 2 concerns
  decidability of comparison with the growth rate.
  [Questions 1 and 2](https://arxiv.org/pdf/2110.15060v4#page=4)

## ASSUMED-UNVERIFIED

The full dissertation was checked. Its Question 1.1 (printed p. 4)
repeats the same-exponent question. The closest example in §2.2 has a
constant coordinate and adds the two child scores, giving $g(n)=n$.
No equivalent logarithmic construction was found in the dissertation.
[Dissertation](https://doi.org/10.17169/refubium-41705) · [Full text](https://web.archive.org/web/20240812190938id_/https://refubium.fu-berlin.de/bitstream/fub188/41982/1/doktorarbeit--Vuong_Bui.pdf)

The bounded publication check found no equivalent construction in
Bui's Parts I–III (including Part II v1, v4, and the journal edition),
Bui's mixed multifold convolutions paper, Rosenfeld's undecidability
paper, or Rote's two papers on probabilistic automaton emptiness. The
check covered the full texts of those works. The citing paper
*PSI-PPER* was checked at the abstract and reference-metadata level.
Worldwide publication priority remains undetermined.
[Part II citation index](https://api.openalex.org/works?filter=cites:W3210111603) · [Dissertation citation index](https://api.openalex.org/works?filter=cites:W6962703300)
[Part I](https://arxiv.org/abs/2005.09540v2) · [Part II v1](https://arxiv.org/abs/2110.15060v1) · [Part II journal edition](https://doi.org/10.1007/s10801-024-01336-9) · [Part III](https://arxiv.org/abs/2201.09850v3) · [Mixed multifold convolutions](https://arxiv.org/abs/2410.18534v1) · [Rosenfeld](https://arxiv.org/abs/2201.07630v1) · [Rote preprint](https://arxiv.org/abs/2405.03035v2) · [Rote conference paper](https://doi.org/10.4230/LIPIcs.MFCS.2025.86) · [PSI-PPER metadata](https://api.crossref.org/works/10.1109/jiot.2025.3571034)
