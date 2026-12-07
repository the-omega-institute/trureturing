---
bibkey: diksteinoppenheimvalentinerbranth2026cosystolic
authors: Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth
year: 2026
title: Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs
doi: null
url: https://arxiv.org/abs/2611.16295v1
claim: Proposition 3.14 gives nonabelian degree-one expansion from a chamber-transitive counted cone, Corollary 3.16 specializes its dimension factor, and Appendix B transfers counted triangular fillings through a common-vertex nerve.
strata_touched:
  - D5/S3/Topology/QuantitativeFillings/CountedDeformation
  - D5/S3/Topology/QuantitativeFillings/ThreeShortLoops
  - D5/S3/Topology/QuantitativeFillings/IndexedCover
  - D5/S3/Topology/QuantitativeFillings/MemberFillings
  - D5/S3/Topology/QuantitativeFillings/Canonicalization
  - D5/S3/Topology/QuantitativeFillings/StutterNormalization
  - D5/S3/Topology/QuantitativeFillings/CertificateTransfer
  - D5/S3/Topology/QuantitativeFillings/ChamberConeRepair
license: citation-only
triage: anchor
---

# Counted fillings and weighted cone repair

## Verified locator

https://arxiv.org/abs/2611.16295v1

[Appendix B, Definition B.1 and Lemma B.3](https://arxiv.org/html/2611.16295v1#A2)
uses an indexed cover of vertices and edges by nonempty connected subcomplexes.
Equal members with different indices remain different nerve vertices. A nerve
face means the members share a source vertex; pairwise intersections alone do
not suffice.

The member and nonempty pair-intersection diameters are bounded by natural
numbers D1 and D2, both at least one. Every member loop of length at most
2 D1 + 2 D2 + 1 has a member contraction using at most R triangle moves.
Backtracking is free and intermediate lengths are unrestricted. Canonicalizing
a source loop of length n costs at most 3 R n. Each genuine nerve triangle
costs at most 3 R: three loops inside separate members have lengths at most
2 D1 + 2 D2, using paths from pair-intersection points to a common vertex.
The six member-center paths cannot be treated as one short member loop.

The published lemma assumes connectedness and states an extended area-function
bound for positive length. The finite-certificate formulation concerns each
based source loop and a supplied contraction of its particular nerve loop;
it requires neither global connectedness nor finiteness. At R = 0 this does
not assert a convention for zero times infinite area.
The finite-certificate theorem allows all natural D1, D2 and R; the source's
positive D1 and D2 assumptions are not needed for this formulation.

## Chamber symmetry and weighted nonabelian repair

[Proposition 3.14 and Corollary 3.16](https://arxiv.org/html/2611.16295v1#S3.Thmtheorem14)
state the cone-and-symmetry estimate. For a finite pure d-dimensional complex,
d at least two, a 1-cone with finite radii and an automorphism group transitive
on chambers give

\[
h^1(X,H)\geq \frac{1}{\binom{d+1}{3}\operatorname{Rad}_1(\operatorname{Cone}_X)}.
\]

The coefficient group H is arbitrary. Corollary 3.16 applies this to links of
dimension T-2, replacing the binomial coefficient by \(\binom{T-1}{3}\).
The estimate is a substantial known theorem. The native realization in
`ChamberConeRepair.exists_weighted_common_potential` uses a finite
chamber-transitive simplicial acting group, without a coset presentation.

Section 2.1 equips unordered i-faces with Garland weights obtained by sampling
a uniform chamber and then a uniform (i+1)-element subset. In the native
cardinality convention k=i+1 this is exactly

\[
w_k(s)=\frac{\#\{c\in X(d):s\subseteq c\}}
 {|X(d)|\binom{d+1}{k}}.
\]

The repair conclusion is the product form

\[
\exists\phi:X(0)\to H,\qquad
 \sum_{e\in X(1)}w_2(e)\,1_{g(e)\ne\delta\phi(e)}
 \leq \binom{d+1}{3}R
 \sum_{t\in X(2)}w_3(t)\,1_{\partial g(t)\ne1},
\]

where the native conventions are
\(\delta\phi(a,b)=\phi(a)^{-1}\phi(b)\) and
\(\partial g(a,b,c)=g(a,b)g(b,c)g(c,a)\).
The same labeling and one whole potential occur in all summands. Only actual
vertices must be finite. All finite cone paths and their counted contractions
are fixed before the arbitrary, possibly infinite noncommutative coefficient
group is chosen. Only genuine actual triangles count toward R.

The earlier source is Yotam Dikstein and Irit Dinur,
*Swap Cosystolic Expansion*, [arXiv:2312.15325v2](https://arxiv.org/html/2312.15325v2),
Lemmas 1.6 and 4.3 and Section 4.1. Lemma 1.6 gives the symmetry consequence;
Lemma 4.3 bounds repair using a family of cones with a p-smooth triangle
distribution. Definition 2.1 fixes the direction: p times the cone law is at
most the reference triangle law, so the repair constant is R/p. Chamber
transitivity gives p equal to the reciprocal of \(\binom{d+1}{3}\), rather
than requiring transitivity on triangles. The printed Lemma 4.3 restricts
p to (0,1), excluding the d=2 value p=1. Its reciprocal conclusion also
does not specify R=0. The native finite-sum proof handles both product-form
endpoints directly: it sums fixed occurrence lists of length at most R,
without division by R or sampling from an empty list. This asserts no
radius-zero geometric inhabitant.

## Exact coefficient conventions

Section 2.2.2 of arXiv:2611.16295v1 uses
\(d_0\psi(a,b)=\psi(b)\psi(a)^{-1}\) and
\(d_1f(a,b,c)=f(a,b)f(c,a)f(b,c)\).
To compare with the native conventions, put
\(g(a,b)=f(a,b)^{-1}\) and \(\phi(x)=\psi(x)^{-1}\).
Then edge agreement is equivalent. With A=f(a,b), B=f(b,c), C=f(c,a),

\[
\partial g(a,b,c)=A^{-1}B^{-1}C^{-1}
 =A^{-1}(ACB)^{-1}A.
\]

Thus the identity indicators, and hence the weighted defect, agree.
There is no equality assertion between the two raw ordered boundary values.
Cyclic changes and orientation reversal of an actual triangle preserve the
identity indicator by conjugation and inversion; they need not preserve its
raw group value.

Section 4 of arXiv:2312.15325v2 explicitly defines
\(f(P)=f(v_{m-1},v_m)\cdots f(v_0,v_1)\), and Claim 4.1.1 concludes
\(f(u,w)=g_C(w)g_C(u)^{-1}\). For these local formulas use the same
pointwise inversion: the source path value is the inverse native forward
path value, and the source decoded potential is the inverse native potential.
Section 2.5 of that version separately displays
\(\delta_0h(a,b)=h(a)h(b)^{-1}\) and
\(\delta_1f(a,b,c)=f(a,b)f(b,c)f(c,a)\).
For those local formulas the bridge is instead g=f and
\(\phi=h^{-1}\). The opposite endpoint conventions printed in these
sections cannot be combined as an equality of raw products with unchanged
labels and potentials. Only the specified maps and identity predicates are
used in the native comparison; no antisymmetry law for raw triangle values
under all vertex permutations is needed.

## Cocycles and coboundaries

Definition 2.8 of arXiv:2611.16295v1 defines h1 by distance to cocycles.
The cone proof supplies a coboundary directly. For a flat labeling, every
actual-face relator in every comparison-loop contraction is one, so the
fixed cone path potential gives agreement on every actual edge. The same
conclusion follows from zero defect in the repair inequality: purity makes
each edge incident to a chamber, all edge weights are positive, and a zero
sum of nonnegative weighted disagreement indicators makes every indicator
zero. Conversely, the native coboundary triangle product telescopes to one.
Therefore degree-one cocycles equal coboundaries under these hypotheses.
For R positive, taking distance to this set recovers the reciprocal
degree-one bound. No quantitative degree-zero expansion estimate is part of
the native theorem.

The source of the cone method is literature-attested; its native ordered
actual-face factorization and the direct finite-sum implementation are
repository derivations. `ActualFaceRelators` supplies that factorization;
the nerve-transfer results supply counted fillings when available. Neither
is a downstream application of the weighted repair theorem.
