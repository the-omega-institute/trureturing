# Geometric characterization of shrinkable subsets

## Abstract

Every eligible fibre is characterized by its internal and external minimal convex supports.

Problem 47 of Cantone, Doignon, Giarlotta and Watson asks when a subset of a finite affine convex geometry is shrinkable. Definition 25 requires a fibre with at least two points in a resolution with at least two base points. Theorems 26 and 29 give closed-set and extreme-point criteria, and Proposition 49 gives a proper-face formulation of (T1). The rooted-support criterion below addresses the geometric test by real convex-hull membership. [Published paper, pp. 12–16 and 26–28](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i4p26/pdf/#page=26) [Problem and proof discussion](https://github.com/the-omega-institute/trureturing/issues/37147#issuecomment-7302016048)

Let E be an arbitrary-universe additive commutative group and real module with decidable equality. All point sets are finite subsets of E. For the resolution theorems, B is an independently universe-polymorphic label type with decidable equality, R is a resolution of X with label type B, Y is its base ground, and Fᵦ is its fibre at b. The two tests `Internal` and `Replacement` quantify over every r ∈ X and every inclusion-minimal convex support C ⊆ X with r ∉ C. They require C ⊆ S when r ∈ S, and when r ∉ S and C meets S they require C ∩ S = {s} and r ∈ hull((C ∖ {s}) ∪ {t}) for every t ∈ S. These tests use all affine dependency sizes, including lower-dimensional supports. Translating an affine point configuration by a choice of origin preserves the real convex-hull relations used here.

**Theorem 1.1 (Closure restricted to the fibre).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Shrinkability.internal_closure_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Shrinkability.internal_closure_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all finite X, S and A with S ⊆ X, A ⊆ X and Internal(X,S), close(X,A) ∩ S = close(S,A ∩ S). Choose a minimal support for each newly generated point in S and apply the internal condition.

**Definition 1.2 (Collapse to a representative).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Shrinkability.collapse`

*Formalization.* `D5/S3/Geometry/Convex/Resolution/Shrinkability.collapse` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For any point type E with decidable equality, finite S and points s and x, collapse(S,s,x) is s when x ∈ S and x otherwise.

**Definition 1.3 (Projection of a finite set).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Shrinkability.projection`

*Formalization.* `D5/S3/Geometry/Convex/Resolution/Shrinkability.projection` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For any point type E with decidable equality, finite S and A and point s, projection(S,s,A) is the finite image of A under collapse(S,s,−).

**Theorem 1.4 (Membership in the collapsed image).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Shrinkability.mem_projection`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Shrinkability.mem_projection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite S and A, s ∈ S and point x, membership in projection(S,s,A) is equivalent to either x ∈ A ∖ S or both x = s and A ∩ S is nonempty.

**Theorem 1.5 (Projected subsets lie in the collapsed ground).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Shrinkability.projection_subset`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Shrinkability.projection_subset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite X, S and A with s ∈ S and A ⊆ X, projection(S,s,A) ⊆ (X ∖ S) ∪ {s}.

**Theorem 1.6 (The representative is extreme in the base).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Shrinkability.representative_extreme`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Shrinkability.representative_extreme` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite S ⊆ X, s ∈ S and Internal(X,S), s is extreme in (X ∖ S) ∪ {s}. A support for s in X ∖ S would have to be contained in S.

**Theorem 1.7 (Closure away from the fibre).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Shrinkability.external_closure_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Shrinkability.external_closure_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all finite X, S and A with S ⊆ X, A ⊆ X, s ∈ S and Replacement(X,S), close(X,A) ∖ S = close(X ∖ S,projection(S,s,A)). The replacement equivalence allows an occupied trace and the single representative to generate the same outside points.

**Theorem 1.8 (Fibre at the representative).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Shrinkability.canonical_fibre`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Shrinkability.canonical_fibre` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For S ⊆ X and s ∈ S, the fibre of collapse(S,s,−) at s equals S.

**Theorem 1.9 (Other fibres have at most one point).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Shrinkability.canonical_other_fibre`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Shrinkability.canonical_other_fibre` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For s ∈ S and b ≠ s, the fibre of collapse(S,s,−) at b is contained in {b}.

**Theorem 1.10 (Closure on a subsingleton ground).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Shrinkability.close_on_subsingleton`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Shrinkability.close_on_subsingleton` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite F ⊆ {b} and A ⊆ F, close(F,A) = A.

**Theorem 1.11 (The entire collapsed ground).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Shrinkability.canonical_projection_ground`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Shrinkability.canonical_projection_ground` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite S ⊆ X and s ∈ S, the image of X under collapse(S,s,−) equals (X ∖ S) ∪ {s}.

**Definition 1.12 (Constructing the resolution at any representative).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Shrinkability.canonical_resolution`

*Formalization.* `D5/S3/Geometry/Convex/Resolution/Shrinkability.canonical_resolution` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For S ⊆ X, s ∈ S, Internal(X,S) and Replacement(X,S), construct Resolution(X,E) with base (X ∖ S) ∪ {s} and the collapse map. Its base and every fibre use induced affine geometry. The closure identities give closedness exactly from the base image and fibre traces. Extremeness of s persists on base subsets containing it, and each other occupied fibre is a singleton, so full occupancy holds over every non-extreme projected label.

**Theorem 1.13 (A nontrivial fibre lies over an extreme label).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Shrinkability.nonsingleton_fibre_extreme`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Shrinkability.nonsingleton_fibre_extreme` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For b ∈ Y with |Fᵦ| > 1, b ∉ cl(Y ∖ {b}). If b were generated by other labels, choose two different fibre points a and c, and take a minimal convex support C for a outside the fibre. The closure over the image of C contains the whole fibre. Rooted exchange then puts c in the hull of (C ∖ {t}) ∪ {a} for some t ∈ C. Minimality for a makes b extreme in the image of this new set and in its base closure. The closed pullback with trace {a} over b contains (C ∖ {t}) ∪ {a} and excludes c, a contradiction. [Published paper, Theorem 43, p. 24](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i4p26/pdf/#page=24)

**Theorem 1.14 (An extreme fibre contains the supports of its roots).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Shrinkability.internal_of_extreme_fibre`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Shrinkability.internal_of_extreme_fibre` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For b ∈ Y with b ∉ cl(Y ∖ {b}), Internal(X,Fᵦ) holds. For a rooted support of a point in that fibre, extremeness forces the support to meet the fibre. Take the closed fibre trace generated by the intersection and retain only that trace over b in the pullback of Y. The resulting closed set contains the root. The fibre trace of close(X,C ∩ Fᵦ) contains the closure of C ∩ Fᵦ in the fibre. Thus C ∩ Fᵦ already supports the root, and minimality gives C ⊆ Fᵦ.

**Theorem 1.15 (Both support tests are necessary).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Shrinkability.necessary`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Shrinkability.necessary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For b ∈ Y with |Fᵦ| > 1, both Internal(X,Fᵦ) and Replacement(X,Fᵦ) hold. Apply the extreme-fibre result and the exterior replacement equivalence.

**Definition 1.16 (Shrinkable subset).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Shrinkability.Shrinkable`

*Formalization.* `D5/S3/Geometry/Convex/Resolution/Shrinkability.Shrinkable` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For any finite X and S in E : Type u, Shrinkable(X,S) means there exist B : Type u, an instance of decidable equality on B, a resolution R of X over B, and b ∈ R.Y with |R.Y| > 1, Fᵦ = S and |S| > 1.

**Theorem 1.17 (Characterization in the eligible size range).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Shrinkability.shrinkable_iff_internal_replacement`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Shrinkability.shrinkable_iff_internal_replacement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Domenico Cantone, Jean-Paul Doignon, Alfio Giarlotta, Stephen Watson (2021). *Resolutions of Convex Geometries*. DOI: [10.37236/10328](https://doi.org/10.37236/10328). URL: <https://arxiv.org/pdf/2103.01581v1>.

*Commentary.*

For all finite X and S with S ⊆ X, 1 < |S| and |S| < |X|, Shrinkable(X,S) is equivalent to Internal(X,S) and Replacement(X,S). The reverse implication chooses any s ∈ S and constructs an affine base with at least two points because X ∖ S is nonempty.

**Theorem 1.18 (Characterization including eligibility).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Shrinkability.shrinkable_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Shrinkability.shrinkable_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all finite X and S, Shrinkable(X,S) is equivalent to the conjunction of S ⊆ X, 1 < |S|, |S| < |X|, Internal(X,S) and Replacement(X,S). The forward direction derives the size bounds from the two nontriviality requirements and surjectivity.

**Theorem 1.19 (An arbitrary label universe yields shrinkability).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Shrinkability.shrinkable_of_fibre`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Shrinkability.shrinkable_of_fibre` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given a resolution of X with a label type B in any universe, b ∈ Y, |Y| > 1 and |Fᵦ| > 1, Shrinkable(X,Fᵦ) holds. The proof first obtains the two support tests and then constructs a resolution labelled in E, supplying the required same-universe witness.

## References

- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Shrinkability.Shrinkable`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Shrinkability.canonical_fibre`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Shrinkability.canonical_other_fibre`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Shrinkability.canonical_projection_ground`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Shrinkability.canonical_resolution`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Shrinkability.close_on_subsingleton`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Shrinkability.collapse`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Shrinkability.external_closure_identity`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Shrinkability.internal_closure_identity`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Shrinkability.internal_of_extreme_fibre`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Shrinkability.mem_projection`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Shrinkability.necessary`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Shrinkability.nonsingleton_fibre_extreme`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Shrinkability.projection`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Shrinkability.projection_subset`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Shrinkability.representative_extreme`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Shrinkability.shrinkable_iff`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Shrinkability.shrinkable_iff_internal_replacement`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Shrinkability.shrinkable_of_fibre`
- Dependency: [D5/S3/Geometry/Convex/Resolution/Basic](Basic.md)
