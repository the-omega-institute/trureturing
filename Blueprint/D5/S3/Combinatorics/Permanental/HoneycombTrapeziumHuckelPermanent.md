# Molinari’s Hückel permanent identity

## Abstract

A honeycomb triangle or trapezium has equal Hückel permanent and determinant for arbitrary row weights.

**Definition 1.1 (Conjecture 3).**

$$\forall R \in \operatorname{Type},\; \operatorname{CommRing}\left(R\right) \Rightarrow \left(\forall k \in \mathbb{N},\; \forall n \in \mathbb{N},\; \forall x \in \mathbb{N} \to R,\; \forall y \in \mathbb{N} \to R,\; \operatorname{permanent}\left(\operatorname{huckel}\left(k, n, x, y\right)\right) = \operatorname{det}\left(\operatorname{huckel}\left(k, n, x, y\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Permanental/HoneycombTrapeziumHuckelPermanent.claim` (`✓ std3`).

*Citation.* L. G. Molinari (2022). *Graphene nanocones and Pascal matrices*. DOI: [10.48550/arXiv.2206.14428](https://doi.org/10.48550/arXiv.2206.14428). URL: <https://arxiv.org/abs/2206.14428v2>.

*Commentary.*

“Conjecture 3. The permanent and the determinant of Hₙ(𝐱, 𝐲) coincide. The same is true for Hₖ,ₙ(𝐱, 𝐲).” Molinari, arXiv:2206.14428v2, section 6, page 10. The existing huckel gives the triangle at k = 0 and the trapezium for k at most n. The formal statement extends the source’s free real and complex row weights to every commutative ring and includes the empty matrix when k exceeds n.

**Theorem 1.2 (Equality of the permanent and determinant).**

$$claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permanental/HoneycombTrapeziumHuckelPermanent.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* L. G. Molinari (2022). *Graphene nanocones and Pascal matrices*. DOI: [10.48550/arXiv.2206.14428](https://doi.org/10.48550/arXiv.2206.14428). URL: <https://arxiv.org/abs/2206.14428v2>.

*Commentary.*

The two permutation sums agree term by term. A permutation supported by the integer matrix with all boundary weights one has sign one. Any unsupported permutation has a zero weighted entry and hence contributes zero to both sums. No division or cancellation of weights is needed.

## References

- Truth anchor: `D5/S3/Combinatorics/Permanental/HoneycombTrapeziumHuckelPermanent.claim`
- Truth anchor: `D5/S3/Combinatorics/Permanental/HoneycombTrapeziumHuckelPermanent.result`
- Dependency: [D5/S3/Combinatorics/Graph/HoneycombTrapeziumHuckelDeterminant](../Graph/HoneycombTrapeziumHuckelDeterminant.md)
- Dependency: [D5/S3/Combinatorics/PerfectMatchings/LayeredCycleParity](../PerfectMatchings/LayeredCycleParity.md)
