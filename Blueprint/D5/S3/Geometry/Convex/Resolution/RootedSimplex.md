# Minimal convex supports and the replacement test

## Abstract

An exterior rooted support can use one fibre vertex, and every fibre point can replace that vertex.

Let E be a type in an arbitrary universe with an additive commutative group structure, a real module structure and decidable equality. All point sets in this module are finite subsets of E. Write hull(A) for the real convex hull of the set underlying A. The two extreme-point tests are (T1) and (T2) in Theorem 29 of Cantone, Doignon, Giarlotta and Watson. [Published paper, p. 16](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i4p26/pdf/#page=16)

In the forward replacement proof, take a rooted support C meeting S. For each t in S, apply the contrapositive of (T2) to the menu formed by the root, C ∖ S and t. Choosing t from C ∩ S first forces C to contain only that fibre vertex by minimality. Conversely, if an outside extreme point becomes generated after filling S, minimize its support in the enlarged set with the root removed. A support missing S is already in the old menu. A support meeting S can replace its sole fibre vertex by a point of the old menu, also contradicting extremeness.

**Definition 1.1 (Extreme points).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/RootedSimplex.extreme`

*Formalization.* `D5/S3/Geometry/Convex/Resolution/RootedSimplex.extreme` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For finite A and a point r, extreme(A,r) holds exactly when r lies in A and r lies outside hull(A ∖ {r}).

**Definition 1.2 (Rooted simplex).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/RootedSimplex.RootedSimplex`

*Formalization.* `D5/S3/Geometry/Convex/Resolution/RootedSimplex.RootedSimplex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For finite X and C and a point r, require r ∈ X, r ∉ C, C ⊆ X and r ∈ hull(C). For every c ∈ C require r ∉ hull(C ∖ {c}).

**Theorem 1.3 (Affine independence of the support).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/RootedSimplex.affineIndependent`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/RootedSimplex.affineIndependent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any rooted simplex (r,C) in X, the subtype inclusion from C to E is real-affinely independent. Carathéodory's deletion lemma would otherwise contradict minimality.

**Theorem 1.4 (Positive barycentric weights).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/RootedSimplex.positive_weights`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/RootedSimplex.positive_weights` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any rooted simplex (r,C) in X there exists a function w from E to ℝ with w(c) > 0 for every c ∈ C, with sum of the weights over C equal to one and with sum of w(c) • c over C equal to r. A zero weight would permit a deletion.

**Theorem 1.5 (Existence of a minimal support).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/RootedSimplex.exists_rootedSimplex`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/RootedSimplex.exists_rootedSimplex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given r ∈ X, A ⊆ X, r ∉ A and r ∈ hull(A), there exists a finite C ⊆ A such that (r,C) is a rooted simplex in X. Choose a support of minimum cardinality.

**Definition 1.6 (Exterior extreme-point stability).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/RootedSimplex.T2`

*Formalization.* `D5/S3/Geometry/Convex/Resolution/RootedSimplex.T2` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every finite A ⊆ X with A ∩ S nonempty and every point r extreme in A with r ∉ S, the point r is extreme in A ∪ S.

**Definition 1.7 (Replacement of the sole fibre vertex).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/RootedSimplex.Replacement`

*Formalization.* `D5/S3/Geometry/Convex/Resolution/RootedSimplex.Replacement` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every rooted simplex (r,C) in X with r ∉ S and C ∩ S nonempty, there exists s ∈ E with C ∩ S = {s}, and for every t ∈ S the root r lies in hull((C ∖ {s}) ∪ {t}).

**Theorem 1.8 (Geometric form of the exterior extreme-point test).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/RootedSimplex.t2_iff_replacement`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/RootedSimplex.t2_iff_replacement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all finite X and S with S ⊆ X, T2(X,S) holds if and only if Replacement(X,S) holds.

**Definition 1.9 (Extreme points of the fibre trace).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/RootedSimplex.T1`

*Formalization.* `D5/S3/Geometry/Convex/Resolution/RootedSimplex.T1` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every finite A ⊆ X, if some s ∈ S is extreme in A, then every point r extreme in A ∩ S is extreme in A.

**Definition 1.10 (Internal rooted supports).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/RootedSimplex.Internal`

*Formalization.* `D5/S3/Geometry/Convex/Resolution/RootedSimplex.Internal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every rooted simplex (r,C) in X with r ∈ S, the entire support C lies in S.

**Theorem 1.11 (Internal supports imply the first extreme-point test).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/RootedSimplex.internal_implies_t1`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/RootedSimplex.internal_implies_t1` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all finite X and S, Internal(X,S) implies T1(X,S). Any support witnessing failure of extremeness in A would restrict to a support in A ∩ S by the internal test.

**Theorem 1.12 (Subdivision by the root).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/RootedSimplex.rooted_exchange`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/RootedSimplex.rooted_exchange` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every rooted simplex (a,C) in X and every b ∈ hull(C), there exists t ∈ C such that b lies in hull((C ∖ {t}) ∪ {a}). Compare the weights of b with the positive weights of a and choose a smallest ratio, so the residual coefficient at t vanishes.

## References

- Truth anchor: `D5/S3/Geometry/Convex/Resolution/RootedSimplex.Internal`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/RootedSimplex.Replacement`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/RootedSimplex.RootedSimplex`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/RootedSimplex.T1`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/RootedSimplex.T2`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/RootedSimplex.affineIndependent`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/RootedSimplex.exists_rootedSimplex`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/RootedSimplex.extreme`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/RootedSimplex.internal_implies_t1`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/RootedSimplex.positive_weights`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/RootedSimplex.rooted_exchange`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/RootedSimplex.t2_iff_replacement`
