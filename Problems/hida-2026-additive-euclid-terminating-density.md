---
slug: hida-2026-additive-euclid-terminating-density
bibkey: hida2026additive
doi: 10.5281/zenodo.24474166
url: https://math.colgate.edu/~integers/aag5/aag5.pdf
triage: theorem
motivation_gids:
  - D5/S3/Analysis/MeasureTheory/HidaTerminatingDensity.result
---

# Hida's density question for irrational terminating positions

## Problem

Takanori Hida, *An Additive Variant of the Game Euclid*, *Integers* **26**
(2026), G5, §4, p. 19, asks whether the set of all-play terminating
positions outside the rational plane is dense in the real initial domain.
For every real pair $p$ with $0 \le p_2 \le p_1 < 1$ and every real
$\varepsilon > 0$, the question asks for a point $q$ in the same domain
that terminates under every play, lies outside $\mathbb Q^2$, and satisfies
$$
\sqrt{(p_1-q_1)^2+(p_2-q_2)^2} < \varepsilon.
$$
[Published question](https://math.colgate.edu/~integers/aag5/aag5.pdf#page=19)
· [Existing Library note](../Library/Analysis/hida2026additive.md)
· [Exact statement and review record](https://github.com/the-omega-institute/trureturing/issues/47804)

| Source clause | Lean counterpart |
| --- | --- |
| Initial domain $0 \le y \le x < 1$ | `HidaTerminatingMeasure.positionDomain`, for both center and witness. |
| Every play terminates | `terminatingPositions` uses the finite grouped-orbit criterion from the proof of Theorem 3, pp. 14–15. The iteration count may be zero. |
| Exclude $\mathbb Q^2$ | `irrationalTerminatingPositions` removes `rationalPlane`, the joint image of rational pairs. |
| Every positive Euclidean radius | `0 < ε` and `dist (WithLp.toLp 2 p) (WithLp.toLp 2 q) < ε`. |

## Motivation

The density question concerns which starts can be approximated by
irrational starts that terminate. The same set also occurs in Hida's
planar measure question. [Measure candidate issue](https://github.com/the-omega-institute/trureturing/issues/47797)

## Gap

Rational grid descent supplies terminating rational points in arbitrary
neighborhoods. Density of the requested subset requires perturbing those
points while preserving the terminating branch sequence. The ceiling
condition is sensitive to the direction of perturbation when the reference
remainder is zero.

## Route

Move the center a small positive fraction toward $(1/2,1/4)$, then use
rational density inside the open intersection of the original ball and
the strict interior. Multiply this rational pair by a common denominator
$D>0$. At a nonterminal grid point with scaled coordinates $(a,b)$,
the grouped step has scaled coordinates $(b,a+kb-D)$. Its ceiling digit
$k$ is characterized by the remainder lying in $[0,y)$. Hence the
second numerator is nonnegative and strictly decreases while positive.

Use strong induction on the second numerator to construct a continuous
curve of starts through the reference point. The terminal curve is
$t\mapsto(t,0)$. Lift through a branch with digit $k$ using
$(u,v)\mapsto(1+v-ku,u)$. Near the reference parameter the reconstructed
point satisfies the strict interior inequalities, and $v<u$ persists.
The recursive domain condition gives $0\le v$. Together these facts
certify exactly the same ceiling digit, including at $v=0$.

The preimage of the original ball is a neighborhood of the reference
parameter. Intersect it with the neighborhood of valid branch replay
and choose an irrational $t$. Every grouped step preserves rational
pairs, and so does every finite iterate. Since the chosen point reaches
$(t,0)$, it lies outside the rational plane.

## Falsifier

For the branch-boundary check take $k=2$ and successor $(t,0)$.
The predecessor is $(1-2t,t)$ and the ceiling quotient is exactly $2$
near $t=1/4$. A strict lower bound on the remainder would discard this
valid terminal step. For the domain boundary, a center at the origin is
admitted, and the inward move has coordinates $(s/2,s/4)$ for $0<s<1$.

## Evidence

The reviewed mathematical argument constructs the local inverse curve and
uses rationality preservation to exclude the rational plane.
[Accepted proof](https://github.com/the-omega-institute/trureturing/issues/47804#issuecomment-8151208309)

The candidate theorem is `D5.S3.Analysis.MeasureTheory.HidaTerminatingDensity.result`.
The private `grid_curve` construction is used to produce its witness. Source
inspection used repository snapshot `82059f410e6210774db0625fb7015278c3a38082`
and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The imported
shared definitions come from the measure source draft for #47797.
[Lean draft](../D5/S3/Analysis/MeasureTheory/HidaTerminatingDensity.lean)
· [Scribe draft](../Blueprint/D5/S3/Analysis/MeasureTheory/HidaTerminatingDensity.scribe.cs)
· [Registration draft](../Reg/D5/S3/Analysis/MeasureTheory/HidaTerminatingDensity.lean)

## Triage

The reviewed argument answers the density question affirmatively. The Scribe
resolution binding is drafted for Stage B after the result is deposited.

## ASSUMED-UNVERIFIED

Lean elaboration, kernel verification, axiom closure, Scribe emission,
deposit and source-bound registration remain pending. The pinned base
predates the measure module. Stage the reviewed #47797 source before
the density build. The issue carries the source review and literature
screen. Fresh source and literature verification are pending.
