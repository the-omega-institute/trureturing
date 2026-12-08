# Molinari’s Hückel permanent identity

## Abstract

A honeycomb triangle or trapezium has equal Hückel permanent and determinant for arbitrary row weights.

**Definition 1.1 (Conjecture 3).**

$$\forall R \in \operatorname{Type},\; \operatorname{CommRing}\left(R\right) \Rightarrow \left(\forall k \in \mathbb{N},\; \forall n \in \mathbb{N},\; \forall x \in \mathbb{N} \to R,\; \forall y \in \mathbb{N} \to R,\; \operatorname{permanent}\left(\operatorname{huckel}\left(k, n, x, y\right)\right) = \operatorname{det}\left(\operatorname{huckel}\left(k, n, x, y\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Permanental/HoneycombTrapeziumHuckelPermanent.claim` (`✓ std3`).

*Citation.* L. G. Molinari (2022). *Graphene nanocones and Pascal matrices*. DOI: [10.48550/arXiv.2206.14428](https://doi.org/10.48550/arXiv.2206.14428). URL: <https://arxiv.org/abs/2206.14428v2>.

*Commentary.*

“Conjecture 3. The permanent and the determinant of Hₙ(𝐱, 𝐲) coincide. The same is true for Hₖ,ₙ(𝐱, 𝐲).” Molinari, arXiv:2206.14428v2, section 6, page 10. The existing huckel gives the triangle at k = 0 and the trapezium for k at most n. Molinari introduces free row parameters on page 2. Both weight functions in the formal statement take values in any commutative ring, including the real and complex numbers. The statement includes the empty matrix when k exceeds n.

**Theorem 1.2 (Equality of the permanent and determinant).**

$$claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permanental/HoneycombTrapeziumHuckelPermanent.result` (`✓ std3`). ∎

*Resolves.* `Problems/molinari-2022-honeycomb-trapezium-huckel-permanent` (proved) by `D5/S3/Combinatorics/Permanental/HoneycombTrapeziumHuckelPermanent.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"molinari-2022-honeycomb-trapezium-huckel-permanent","declaration_gid":"D5/S3/Combinatorics/Permanental/HoneycombTrapeziumHuckelPermanent.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* L. G. Molinari (2022). *Graphene nanocones and Pascal matrices*. DOI: [10.48550/arXiv.2206.14428](https://doi.org/10.48550/arXiv.2206.14428). URL: <https://arxiv.org/abs/2206.14428v2>.

*Commentary.*

The two permutation sums agree term by term. A permutation supported by the integer matrix with all boundary weights one has sign one by the layer criterion after comparison with the row rotations. The finite site set supplies the row bound used in the cycle argument. Any unsupported permutation has a zero weighted entry and hence contributes zero to both sums. No division or cancellation of weights is needed.

## References

- Truth anchor: `D5/S3/Combinatorics/Permanental/HoneycombTrapeziumHuckelPermanent.claim`
- Truth anchor: `D5/S3/Combinatorics/Permanental/HoneycombTrapeziumHuckelPermanent.result`
- Dependency: [D5/S3/Combinatorics/Graph/HoneycombTrapeziumHuckelDeterminant](../Graph/HoneycombTrapeziumHuckelDeterminant.md)
- Dependency: [D5/S3/Combinatorics/PerfectMatchings/LayeredCycleParity](../PerfectMatchings/LayeredCycleParity.md)
