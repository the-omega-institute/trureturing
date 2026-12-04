---
slug: white-2026-ternary-six-cube-double-covers
bibkey: white2026doublecovers
doi: 10.48550/arXiv.2607.09014
url: https://arxiv.org/html/2607.09014v1#S9
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/TernaryDoubleCover/LowerBoundSix.multiset_f6_ge_64
---

# The 64-box lower bound for exact double covers in dimension six

## Problem

Let $f(d)$ be the minimum number of occurrences in a finite multiset of
proper boxes that covers each point of $\{0,1,2\}^{d}$ exactly twice.
Every box is a product of nonempty proper coordinate subsets. White
conjectures in §9 that $f(d)\ge 2^d$ for every $d$. The registered question
is its dimension-six instance, $f(6)\ge64$. Equal boxes may occur more
than once and each occurrence contributes separately to the point counts
and to the size of the cover.
[White, §2 and §9](https://arxiv.org/html/2607.09014v1#S9) · [Preregistration #39558](https://github.com/the-omega-institute/trureturing/issues/39558)

## Motivation

Leader, Milićević and Tan ask in Question 4 about the threshold $2^d$
for uniform proper-box covers. Question 4.1 of *PatternBoost* asks
whether every exact double cover of an arbitrary finite
$d$-dimensional discrete box by proper sub-boxes needs at least $2^d$
occurrences. The authors restrict their computational search to
$\{0,1,2\}^d$. The registered result settles White's ternary threshold
in dimension six, the first dimension left open by his lower bounds.
[Leader–Milićević–Tan, Question 4](https://doi.org/10.1016/j.jcta.2017.08.008) · [PatternBoost, Question 4.1](https://arxiv.org/html/2411.00566#S4.Thmtheorem1) · [Ternary search](https://arxiv.org/html/2411.00566#S4.SS5.p5.1) · [White, §1.3](https://arxiv.org/html/2607.09014v1#S1.SS3)

## Gap

White's Theorem 5.2 gives $f(6)\ge60$. Equation (3) and the volume
identity restrict the possible numbers of boxes with each side-size
profile. White shows in §6 that the resulting profile constraints alone
stop at 60. The upper bound $f(6)\le81$ comes from Corollary 7.2.
[White, Theorem 5.2 and §6](https://arxiv.org/html/2607.09014v1#S5.Thmtheorem2) · [Corollary 7.2](https://arxiv.org/html/2607.09014v1#S7.Thmtheorem2)

## Route

Write $x_k$ for the number of occurrences with $k$ two-element sides.
With at most 63 occurrences, White's inequality and the volume identity
imply $110x_0+86x_1+56x_2+24x_3+32x_6\le603$. The budget gives
$x_0\le5$, and signed incidence modulo four makes $x_0$ even, leaving
0, 2 or 4. Modulo eight and coordinate avoidance
exclude the point-free profiles and the two-point profile with no
one-test boxes. For the remaining profiles, the proof chooses a
coordinate line on which the active two-test contribution is constant.
The three signed low-box bins must each be 2 modulo 4, which forces
at least six units of unsigned low-box weight. The profile bounds and
the choices of colors give strictly less than six.
[Preregistration #39558](https://github.com/the-omega-institute/trureturing/issues/39558) · [White, equation (3)](https://arxiv.org/html/2607.09014v1#S5.E3)

## Falsifier

A finite multiset of at most 63 proper boxes whose pointwise
containment count is exactly two throughout the ternary six-cube
would falsify the registered lower bound.

## Evidence

`BoxCover.f6_ge_64` proves the indexed form for every finite index
type. `BoxCover.multiset_f6_ge_64` proves the literal pointwise
`Multiset.countP` form by indexing a list representative and
preserving each occurrence. The typed `Proved` claim is attached
to the multiset endpoint. The proof uses White's unconditional
`BoxCover.aggregated_rigidity` from the MIT-licensed companion.
The four-slot registration remains open.
[Pinned Lean companion](https://github.com/pw/box-double-covers/blob/678f3041eee646f14a2adca9fde1a634acf339eb/lean/Aggregation.lean#L410-L445) · [Registration issue #39576](https://github.com/the-omega-institute/trureturing/issues/39576)

## Triage

The lower-bound theorem and White's 81-box construction give
$64\le f(6)\le81$. The exact minimum, White's threshold for all
dimensions, and the general uniform-cover question remain open.
[White, Corollary 7.2 and §9](https://arxiv.org/html/2607.09014v1#S7.Thmtheorem2) · [Leader–Milićević–Tan, Question 4](https://doi.org/10.1016/j.jcta.2017.08.008)

## ASSUMED-UNVERIFIED

The formal result is the lower bound. The existence of an 81-box
cover is taken from White's Corollary 7.2.
[White, Corollary 7.2](https://arxiv.org/html/2607.09014v1#S7.Thmtheorem2)
