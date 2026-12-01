# Resolution of an affine finite geometry

## Abstract

A finite base and its fibre geometries recover the affine closed sets through three closure requirements.

The ambient point type E is an arbitrary-universe real module with an additive commutative group structure. The label type B has its own arbitrary universe and decidable equality. A resolution also uses decidable equality on E. Write Fᵦ for fibre(X,p,b), p[A] for the finite image, and cl for the base closure. Cantone, Doignon, Giarlotta and Watson give the three resolution requirements in Definition 19 and describe the resulting closure in Lemma 23. [Published paper, pp. 8–11](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i4p26/pdf/#page=8)

The source presents fibre carriers as inverse images within X. Surjectivity on X makes each fibre over Y nonempty. The paper realizes disjointness by taking pairwise disjoint fibre carriers also disjoint from the base. A disjoint copy of the labels provides that convention without changing the partition or closure conditions.

**Definition 1.1 (Fibre within the ground).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Basic.fibre`

*Formalization.* `D5/S3/Geometry/Convex/Resolution/Basic.fibre` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every finite X, total map p from E to B and label b ∈ B, fibre(X,p,b) consists of the x ∈ X with p(x) = b. The function only needs decidable equality on B and takes any point type E.

**Theorem 1.2 (Membership in a fibre).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Basic.mem_fibre`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Basic.mem_fibre` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the ambient real-module section, for all X, p, b and x, membership in fibre(X,p,b) is equivalent to x ∈ X and p(x) = b. The Lean theorem carries the ambient group and real-module instances.

**Definition 1.3 (Resolution data).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Basic.Resolution`

*Formalization.* `D5/S3/Geometry/Convex/Resolution/Basic.Resolution` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A resolution R has a finite label ground Y and a total p from E to B with p[X] = Y, a geometry on Y, and a geometry on Fᵦ for every b in B. For every finite A ⊆ X, its affine closedness is equivalent to all three conditions. The image p[A] is base closed. For every b ∈ p[A], A ∩ Fᵦ is fibre closed. For every b ∈ p[A] with b ∈ cl(p[A] ∖ {b}), Fᵦ ⊆ A.

**Definition 1.4 (Pullback within the ground).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Basic.pullback`

*Formalization.* `D5/S3/Geometry/Convex/Resolution/Basic.pullback` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each finite P in B the pullback is the set of x ∈ X with p(x) ∈ P.

**Theorem 1.5 (Membership in the pullback).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Basic.mem_pullback`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Basic.mem_pullback` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite P in B and x in E, x belongs to the pullback of P exactly when x ∈ X and p(x) ∈ P.

**Theorem 1.6 (Projection lands in the base).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Basic.image_subset`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Basic.image_subset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite A ⊆ X, p[A] ⊆ Y.

**Theorem 1.7 (Every fibre lies in the ground).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Basic.fibre_subset`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Basic.fibre_subset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every b in B, Fᵦ ⊆ X.

**Theorem 1.8 (Image of a pullback).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Basic.image_pullback`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Basic.image_pullback` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite P ⊆ Y, the image of its pullback is P.

**Theorem 1.9 (Trace on an occupied fibre).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Basic.pullback_trace`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Basic.pullback_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite P in B and every b ∈ P, the intersection of the pullback of P with Fᵦ equals Fᵦ.

**Theorem 1.10 (Closed base pullback).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Basic.pullback_closed`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Basic.pullback_closed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite base-closed P, the pullback of P is affine closed in X.

**Theorem 1.11 (Projection commutes with closure).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Basic.projection_closure`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Basic.projection_closure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite A ⊆ X, p[close(X,A)] = cl(p[A]). One inclusion uses base closedness of the image. The other uses the affine-closed pullback of the base closure.

**Theorem 1.12 (Closure fills a newly generated fibre).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Basic.whole_fibre_of_generated`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Basic.whole_fibre_of_generated` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite A ⊆ X and b ∈ cl(p[A]) with b ∉ p[A], Fᵦ ⊆ close(X,A).

**Definition 1.13 (Pullback with a selected trace).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Basic.withTrace`

*Formalization.* `D5/S3/Geometry/Convex/Resolution/Basic.withTrace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every finite P in B, b in B and finite D in E, withTrace(P,b,D) is the pullback of P with Fᵦ removed, then unioned with D.

**Theorem 1.14 (Membership with a selected trace).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Basic.mem_withTrace`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Basic.mem_withTrace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite P in B, b in B, finite D in E and x in E, x belongs exactly when either x ∈ X, p(x) ∈ P and p(x) ≠ b, or x ∈ D.

**Theorem 1.15 (Closed trace over an extreme label).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Basic.withTrace_closed`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Basic.withTrace_closed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If P is base closed, b ∈ P and b ∉ cl(P ∖ {b}), and D is closed in Fᵦ and nonempty, then withTrace(P,b,D) is affine closed in X.

**Theorem 1.16 (Singleton traces are closed).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Basic.singleton_fibre_closed`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Basic.singleton_fibre_closed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every a ∈ X, {a} is closed in the fibre geometry at p(a). Affine closedness of the singleton gives its closed trace.

**Theorem 1.17 (Filling an occupied fibre preserves closedness).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Basic.fill_closed`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Basic.fill_closed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite G ⊆ X with close(X,G) = G and every b ∈ p[G], close(X,G ∪ Fᵦ) = G ∪ Fᵦ.

**Theorem 1.18 (Every fibre satisfies the exterior extreme-point test).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Basic.t2_of_fibre`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Basic.t2_of_fibre` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every b in B, T2(X,Fᵦ) holds. For a set already meeting Fᵦ, filling it after closing the original set cannot generate new points outside Fᵦ.

**Theorem 1.19 (Fibres are proper when the base has two points).**

Lean statement: `D5/S3/Geometry/Convex/Resolution/Basic.fibre_card_lt`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/Resolution/Basic.fibre_card_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If |Y| > 1, then for every b in B, |Fᵦ| < |X|. Surjectivity provides a point of X sent to a label different from b.

## References

- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Basic.Resolution`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Basic.fibre`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Basic.fibre_card_lt`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Basic.fibre_subset`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Basic.fill_closed`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Basic.image_pullback`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Basic.image_subset`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Basic.mem_fibre`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Basic.mem_pullback`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Basic.mem_withTrace`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Basic.projection_closure`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Basic.pullback`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Basic.pullback_closed`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Basic.pullback_trace`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Basic.singleton_fibre_closed`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Basic.t2_of_fibre`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Basic.whole_fibre_of_generated`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Basic.withTrace`
- Truth anchor: `D5/S3/Geometry/Convex/Resolution/Basic.withTrace_closed`
- Dependency: [D5/S3/Geometry/Convex/Resolution/Geometry](Geometry.md)
- Dependency: [D5/S3/Geometry/Convex/Resolution/RootedSimplex](RootedSimplex.md)
