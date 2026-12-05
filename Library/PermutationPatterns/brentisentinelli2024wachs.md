---
bibkey: brentisentinelli2024wachs
authors: Francesco Brenti; Paolo Sentinelli
year: 2024
title: "Wachs permutations, Bruhat order and weak order"
doi: 10.1016/j.ejc.2023.103804
url: https://arxiv.org/abs/2212.04932v1
claim: "Conjectures 6.3 and 6.4 of arXiv v1 ask for simplicity of the ordinary and signed even Wachs window hulls for every positive m."
strata_touched:
  - D5/S3/Combinatorics/Geometry/Permutohedra/FaceFlags
license: citation-only
triage: anchor
---

# Wachs permutations, Bruhat order and weak order

## Verified locator

The arXiv record lists v1 as the only preprint revision. Its §2,
pp. 4–6, gives the Wachs definitions, §3 Proposition 3.2, p. 7,
gives the ordinary block bijection, and §4, p. 19, gives the signed
even block bijection. Conjectures 6.3 and 6.4 appear together in §6,
p. 36, with finite verification in the surrounding text on pp. 36–37.
[Versioned arXiv record](https://arxiv.org/abs/2212.04932v1) ·
[PDF, p. 36](https://arxiv.org/pdf/2212.04932v1#page=36)

*European Journal of Combinatorics* 119 (June 2024), article 103804.
Crossref created its record on 2023-10-19 at 00:36:35 UTC.
[Journal DOI](https://doi.org/10.1016/j.ejc.2023.103804) ·
[Crossref metadata](https://api.crossref.org/works/10.1016/j.ejc.2023.103804)

## Conjectures and common proof

Let $m\ge 1$, $I=\{1,\ldots,2m\}$, and $I^\pm=I\cup(-I)$.
An ordinary window is $(\sigma(1),\ldots,\sigma(2m))$ for a
permutation of $I$. A signed window uses the same positive positions
of a bijection of $I^\pm$ satisfying $\sigma(-i)=-\sigma(i)$.
In either case the window is Wachs if
$$
|\sigma^{-1}(2j-1)-\sigma^{-1}(2j)|=1 \qquad (1\le j\le m).
$$
This is the paper's condition in even size. The partner of $2j-1$ is
$2j$, and the bound $\le 1$ is equality because the inverse positions
are distinct. In the signed case the distance is the difference of the
actual integer positions. A vertex is an extreme point, an edge is a
one-dimensional face, and a polytope is simple if each vertex has
exactly $\dim\operatorname{aff}P$ incident edges.
[Brenti–Sentinelli, §2, pp. 4–6](https://arxiv.org/pdf/2212.04932v1#page=4)

**Ordinary conjecture (arXiv v1, Conjecture 6.3).** For every integer
$m\ge1$, the convex hull in $\mathbb R^{2m}$ of the ordinary Wachs
windows of size $2m$ is simple.

**Signed conjecture (arXiv v1, Conjecture 6.4).** For every integer
$m\ge1$, the convex hull in $\mathbb R^{2m}$ of the signed Wachs
windows of size $2m$ is simple.
[Both conjectures, §6, p. 36](https://arxiv.org/pdf/2212.04932v1#page=36)

Write $P_A$ and $P_B$ for those two hulls. Both conjectures hold.
The ordinary hull has dimension $2m-1$ and $m!2^m$
vertices. The signed hull has dimension $2m$ and $m!4^m$ vertices.
In pair coordinates their intrinsic normal fans have types $A_{m-1}\times A_1^m$ and
$B_m\times A_1^m$, respectively. When $m=1$ the $A_0$ factor
is zero-dimensional.

## Blocks and the full convex hull

In the ordinary case the inverse positions of the $m$ value pairs
$\{2j-1,2j\}$ form a perfect matching by path edges on $I$. At the
left end $1$ must match $2$. Repeating on the remaining path gives
the unique matching with blocks $(2i-1,2i)$.
In the signed case the negative value pairs give the reflected inverse
position pairs. All $2m$ pairs together form a perfect matching of
$I^\pm$ by edges of integer distance one. Each edge lies in one of
the two half-paths, since the closest opposite-sign positions are
$-1$ and $1$, at distance two. The positive half-path therefore has
the same unique matching. Each absolute value pair occurs in exactly
one positive position block. Its opposite-sign copy occurs at the
reflected negative positions.

Thus in each positive position block one puts the next absolute value
pair from an arbitrary permutation of the $m$ labels. In the ordinary
case one chooses either order independently in each block. In the
signed case one also chooses a common sign independently for each
block. Conversely these choices give bijections because every absolute value
occurs once in the window. In the signed case reflection supplies the
opposite signs at the negative positions. The
inverse positions of each positive value pair lie in one block of the
positive path or its negative reflection, with distance one.
[Ordinary bijection, Proposition 3.2, p. 7](https://arxiv.org/pdf/2212.04932v1#page=7) ·
[Signed bijection, §4, p. 19](https://arxiv.org/pdf/2212.04932v1#page=19)

For $1\le i\le m$ write
$$
u_i=(x_{2i-1}+x_{2i})/2,\qquad d_i=x_{2i}-x_{2i-1}.
$$
This linear map $T:x\mapsto(u,d)$ has inverse with $i$-th
block $(u_i-d_i/2,u_i+d_i/2)$. Put $a_j=2j-\tfrac12$.
The two orders of a positive block of label $j$ give $(a_j,1)$
and $(a_j,-1)$. The two orders of a negative block give
$(-a_j,1)$ and $(-a_j,-1)$. Each mean vector from the ordinary
permutation orbit $O_A=S_m a$ or signed permutation orbit $O_B=B_m a$
therefore occurs with every $d\in\{-1,1\}^m$, by choosing the
corresponding blocks and orders. Every Wachs window gives a point of
the respective product.

For finite nonempty sets $U,V$, the forward inclusion
$\operatorname{conv}(U\times V)\subseteq\operatorname{conv}U\times
\operatorname{conv}V$ follows by taking the two projections of a
convex combination. For the reverse inclusion, if the factor
combinations use coefficients $\alpha_u,\beta_v$, assign
$\alpha_u\beta_v$ to $(u,v)$. Applying this fact also to the
product of two-point sets gives
$$
 T(P_A)=\operatorname{conv}O_A\times[-1,1]^m,\qquad
 T(P_B)=\operatorname{conv}O_B\times[-1,1]^m .
$$

## Dimension and edges

Consider either product at $v=(a,\mathbf 1)$. In the mean
coordinates, for any $p\in\operatorname{conv}O_A$ or
$\operatorname{conv}O_B$ put $s_r=\sum_{j=r}^m(a_j-p_j)$.
On an orbit point, the suffix of $p$ uses $m-r+1$ distinct
absolute weights. Its sum is bounded by their absolute-value sum,
which is at most the sum of the $m-r+1$ largest weights.
Linearity extends $s_r\ge0$ to the hull. In the ordinary case
$s_1=0$ by preservation of the full sum. Subtraction of consecutive
suffix sums gives
$$
p-a=-s_1e_1+\sum_{i=1}^{m-1}s_{i+1}(e_i-e_{i+1}),
$$
where $e_i$ are the standard coordinate vectors. The cube
displacement is $\sum_{i=1}^m (1-d_i)(-e_i)$ in the second factor.
Use the adjacent differences $e_i-e_{i+1}$ for the mean factor,
with $-e_1$ added in the signed case, and the $m$ negative
coordinate vectors for the cube factor. The successive suffix sums detect the adjacent directions, the full
sum detects the added signed direction, and the cube is in a separate
factor. Hence all the directions are independent. They span all displacements by
the displayed decompositions. Each direction has a point of the
product at a positive step from $v$. Swap adjacent entries $a_i$
and $a_{i+1}$, flip $a_1$ in the signed case, or flip one cube
coordinate. The step coefficients along the stated directions are
$a_{i+1}-a_i$, $2a_1$, and $2$.

Write $R$ for the product hull and $b_1,\ldots,b_D$ for these
independent directions in the two factors. Then $D$ is the
intrinsic dimension by the spanning property and the available
positive steps. Every displacement $x-v$ in $R$ has unique
nonnegative coefficients in the $b_j$. The sum of the
coefficients is zero only at $v$, so $v$ is exposed by the
negative sum. For each $j$, the subset where all coefficients
other than $j$ are zero is an exposed face, by minimizing their
sum. It lies on a line and contains the positive step, so it is an
edge. To see that these exhaust the edges, let $F$ be an edge
through $v$ and $x\in F\setminus\{v\}$. The simplex spanned
by $v$ and the available positive step on each axis is in $R$.
For sufficiently small $t>0$, $v+t(x-v)$ lies in this simplex,
with positive coefficients at exactly the step points whose
directions occur in $x-v$, and with positive coefficient at $v$.
It also lies in $F$ for $t<1$. The defining face property forces
every step point used with positive coefficient to lie in $F$.
Since $F$ is one-dimensional, only one step direction can occur.
The exposed edge on this axis and $F$ both contain a positive
segment from $v$. Any point in the interior of this common segment
lies in the relative interior of both edges. The face property
then forces both endpoints of each edge into the other, giving equality.

A vertex of a finite convex hull belongs to the generating set,
since a convex combination of distinct points cannot be extreme.
The product orbit is transitive on the generators under independent
coordinate permutations in the ordinary mean factor, signed
permutations in the signed mean factor, and coordinate sign changes
in the cube. These linear symmetries carry the exposed vertex $v$
to every generator, so the generators are exactly the vertices and
the edge count at every one is $D$. There are $m!2^m$ ordinary
generators and $m!4^m$ signed generators because the $a_j$ are
positive and distinct. The dimensions and degrees are $D=2m-1$
and $D=2m$. The inverse $T^{-1}$ preserves faces and dimensions because it
preserves line segments and their relative interiors and is an
invertible linear map. This proves both conjectures.

## Normal fans and prior results

The same displacements give the normal cone at $v$. For a
functional $(c,z)$ to maximize at $v$, it must be nonpositive
on each available step and these inequalities suffice by the
nonnegative displacement formulas. The conditions are
$c_1\le\cdots\le c_m$ and $z_i\ge0$ in the ordinary case,
with the additional condition $c_1\ge0$ in the signed case.
The ordinary mean factor lies in $\sum u_i=\sum a_i$, so its
functionals are taken modulo constant vectors or represented by
sum-zero $c$. The other cones are the group translates of these
cones and their faces. These are the chambers and faces of the
coordinate-equality arrangement in the ordinary mean factor, of
the arrangement $c_i=0$, $c_i=\pm c_j$ in the signed mean
factor, and of the coordinate hyperplanes in the cube factor.

The affine identification also gives a direct specialization of
the published regular-orbit normal-fan theorem. After subtracting
$(m+\tfrac12)\mathbf 1$, the ordinary mean vector is regular for
$A_{m-1}$ in the sum-zero space. The signed mean vector is
regular for $B_m$ because it is strictly increasing and positive.
The cube is the $A_1^m$ orbit hull of $\mathbf 1$.
Federico Ardila, Federico Castillo, Christopher Eur and Alexander
Postnikov, *Coxeter submodular functions and deformations of
Coxeter permutohedra*, Advances in Mathematics 365 (2020), 107039,
give the orbit-fan theorem in Proposition 6.2 and its regular case
in Corollary 6.3(2). In arXiv:1904.11029v2 they are on pp. 20 and
21, with Definitions 4.2–4.3 on p. 14. The first preprint version places both results on p. 20.
Their Proposition 6.2 credits James E. Humphreys, *Reflection Groups and Coxeter Groups*
(1990), §1.12. The Wachs application uses the full block-coordinate
identification above. The earliest arXiv version of the Coxeter
paper was submitted on 2019-04-24 at 19:19:23 UTC.
[Journal DOI](https://doi.org/10.1016/j.aim.2020.107039) ·
[Proposition 6.2](https://arxiv.org/pdf/1904.11029v2#page=20) ·
[Corollary 6.3(2)](https://arxiv.org/pdf/1904.11029v2#page=21) ·
[v1, p. 20](https://arxiv.org/pdf/1904.11029v1#page=20) ·
[Humphreys](https://doi.org/10.1017/CBO9780511623646)

## Source versions and priority

The conjecture numbers above are those of arXiv:2212.04932v1,
submitted on 2022-12-09 at 15:39:52 UTC. The authors report
ordinary verification through $m=5$ on p. 36 and signed
verification through $m=3$ on p. 37. The journal article is
*European Journal of Combinatorics* 119 (June 2024), 103804, DOI
10.1016/j.ejc.2023.103804. The journal text was unavailable from
the checked publisher and repository routes, so its conjecture
numbering and the retention of the two statements remain
unverified. Issue #37053 reports retention of the ordinary
claim. The arXiv locators refer to the preprint.
[arXiv version history](https://arxiv.org/abs/2212.04932v1) ·
[pp. 36–37](https://arxiv.org/pdf/2212.04932v1#page=36) ·
[Journal DOI](https://doi.org/10.1016/j.ejc.2023.103804) ·
[Issue #37053](https://github.com/the-omega-institute/trureturing/issues/37053)

The MathDB API snapshot of 2026-12-01 at 02:32:21 UTC records
*The simplicity conjecture for convex hulls of Wachs permutations*,
post 381794 (UUID 3a064fd1-464e-4e19-ba9a-77cf3d2dc846)
created at 2026-08-12T17:34:04.824368Z and
*The simplicity conjecture for convex hulls of signed Wachs
permutations*, post 381795 (UUID 8d75df55-d81f-4924-8e0f-3a014f75981b) created at
2026-08-12T17:34:04.824374Z. Both attribute the source questions
to Francesco Brenti and Paolo Sentinelli. Both were marked open
and listed zero solutions and zero Lean formalizations. Both
entry-author fields were null and no solution authors or
timestamps were recorded. The signed entry omits the authors'
finite verification through $m=3$, which appears on p. 37.
[Ordinary MathDB post](https://mathdb.com/p/381794) ·
[Ordinary API](https://mathdb.com/api/posts/381794) ·
[Signed MathDB post](https://mathdb.com/p/381795) ·
[Signed API](https://mathdb.com/api/posts/381795) ·
[Signed verification](https://arxiv.org/pdf/2212.04932v1#page=37)

The bounded search found no earlier Wachs-specific proof or
refutation for all positive $m$. First public Wachs-specific
solution priority remains unverified. The public proof for
#37053 was posted by loning at 2026-12-01T02:59:42Z, after the
preregistration comment at 2026-12-01T02:28:59Z. The registered event
concerns exact generator equality at $m=3$ in both cases. The
argument above covers all $m\ge1$.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/37053#issuecomment-7298662265) ·
[Public proof comment](https://github.com/the-omega-institute/trureturing/issues/37053#issuecomment-7299207786)

## Related literature

Postnikov, Reiner and Williams, *Faces of Generalized
Permutohedra*, Documenta Mathematica 13 (2008), 207–273,
give the reduced normal fan criterion in Proposition 3.2
and the graphic zonotope criterion for simplicity in Propositions
5.1–5.2 (arXiv:math/0609184v2, pp. 10 and 16). The ordinary mean
orbit is the translated zonotope formed by the segments
$[-(e_j-e_i),e_j-e_i]$ for $i<j$. For strictly increasing
functionals, its maximizing coordinates are $2j-m-1$,
the centered mean weights. Permuting the functionals gives all
other chamber maxima, and continuity gives equality of the support
functions on the walls. Taking the disjoint union of $K_m$ and $m$
independent edges gives this permutohedron times $m$ segments
in the corresponding root lines. The signed specialization uses the
type-$B$ regular-orbit theorem.
[Postnikov–Reiner–Williams DOI](https://doi.org/10.4171/dm/248) ·
[Proposition 3.2](https://arxiv.org/pdf/math/0609184v2#page=10) ·
[Propositions 5.1–5.2](https://arxiv.org/pdf/math/0609184v2#page=16)

## Lean verification

A Lean 4.35.0 replay against Mathlib revision
`56a005855ea17e0b0958f73ec801ae140b0a1679` checked both
source-defined window hulls. The ordinary source uses zero-based
indices with one-based window values. The signed source represents
the signed integer labels by a block index, parity and sign.
The combined stdin check composes each exact convex-hull product
identity with the corresponding affine-image simplicity theorem.
The resulting theorems `WachsDossierReplay.ordinary_exact` and
`WachsDossierReplay.signed_exact` use only `propext`,
`Classical.choice`, and `Quot.sound`. Here an edge is a convex
extreme face of intrinsic affine dimension one.

The orbit replay checks product dimensions and per-vertex edge
counts of $2m-1$ and $2m$, plus the positive tangent-cone description.
The signed source replay also checks the dimension of the original
signed window hull and the positive increasing mean normal chamber.
The ordinary source's `product_finrank` measures its ambient target
of dimension $2m$. The intrinsic ordinary dimension comes from its
orbit product and the affine equivalence.

The finite $m=3$ integer calculation represents means by their
doubles. The ordinary Lean certificate checks all 720 permutations
and the exact 48-element product. The separate signed enumeration
checks all 46,080 signed windows and exact equality with the
384-element product. The complete Coxeter-fan identification is
established by the paper proof above. The Lean verification is
a scoped Mathlib replay of external sources.

## Problem dossiers

- Conjecture 6.3. [Ordinary Wachs polytopes](../../Problems/brenti-sentinelli-wachs-polytope-simplicity.md)
- Conjecture 6.4. [Signed Wachs polytopes](../../Problems/brenti-sentinelli-signed-wachs-polytope-simplicity.md)
