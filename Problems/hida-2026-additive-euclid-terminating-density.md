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
[Reviewed issue answer](https://github.com/the-omega-institute/trureturing/issues/47804#issuecomment-8151208309)

The compiled theorem is `D5.S3.Analysis.MeasureTheory.HidaTerminatingDensity.result`.
The private `grid_curve` construction is used to produce its witness. The
sole direct frozen import is `D5/S3/Analysis/MeasureTheory/HidaTerminatingMeasure`,
with module statement ID
`sha256:2448959b6cb92ea2515474adc0718d82fee6e7a1d2c80651674c174a8ad1d306`.
It supplies the allowed domain, the grouped step and the irrational
terminating set. [Frozen measure state](../Golden/Frozen/state/D5/S3/Analysis/MeasureTheory/HidaTerminatingMeasure.lean.json)

- **Fixed article.** The journal and Zenodo PDFs are byte-identical, with
  SHA-256 `c2c31ad9e4ab8ff643cfd529bbc4fcb6f7cc66b142cdcb3393513f787a60a5cb`.
  [Journal PDF](https://math.colgate.edu/~integers/aag5/aag5.pdf) · [Zenodo edition](https://doi.org/10.5281/zenodo.24474166)
- **Lean evidence.** The scoped build for both D5 and Reg passed. The
  theorem declaration `result` has statement ID
  `sha256:653cbdf565cda88086ad68b41495150921d790ddbcf77ded909fc5c060e1555a`.
  The frozen density module has statement ID
  `sha256:1203931d32990b24c92c642540c00a40b37ab62812da01db2b5ee377225088c5`.
  The theorem uses `Classical.choice`, `Quot.sound`, and `propext`.
  [Lean source](../D5/S3/Analysis/MeasureTheory/HidaTerminatingDensity.lean)
- **Registration.** The combined scoped report
  `7274eb846cf4fa2fb9b988c8a61c7b1e1cdae63e1d307a9e8ab3e6f7b51763c2`
  reports `declared_validated` for the source-equivalence binding and an
  open residual. The selector binds the center and witness to the exact
  Euclidean distance in the theorem. The Blueprint emitted successfully.
  [Registration source](../Reg/D5/S3/Analysis/MeasureTheory/HidaTerminatingDensity.lean) · [Blueprint](../Blueprint/D5/S3/Analysis/MeasureTheory/HidaTerminatingDensity.md)

## Triage

The kernel-checked theorem answers the density question affirmatively in
the Euclidean topology relative to the initial domain. The construction
gives a witness even for a center on the terminal edge or the diagonal.

## ASSUMED-UNVERIFIED

The bounded literature search leaves publication priority undetermined.
The identification between legal-play termination and finite arrival of
the grouped map at the terminal edge is taken from Hida's proof of
Theorem 3, pp. 14–15. The Lean theorem uses the grouped criterion.
