# The paired digraph automorphism functor

## Abstract

The full automorphism functor of the paired digraph product over commutative rings.

Let Γ be a finite nonempty strongly connected loopless directed graph and let m ≥ 2. Over a commutative ring K, the basis has two copies eᵥ and fᵥ of each vertex. The mixed products vanish and the constant tuples give eᵥ + fᵥ + ∑ᵥ→𝑤 e𝑤 and eᵥ, respectively. The explicit block inverse makes these products a basis over every K.

**Definition 1.1 (The full group at each ring).**

$$\operatorname{Parameters}\left(A\right) \sim \operatorname{Aut}\left(A\right)$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphRingPoints.automorphismMulEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The parameters consist of a single unit ζ with ζ^(m−1) = 1 and a complete orthogonal idempotent partition q indexed by Aut(Γ). On each nonzero permutation corner, loops recognize the first copy, matching edges recover the second, and directed paths make all row units equal. The resulting corner scalars sum to ζ. This uses the original ring and includes disconnected and nonreduced rings. The zero ring gives a singleton on both sides.

**Theorem 1.2 (The linear action in coordinates).**

$$\operatorname{act}\left(z, q, x\right)\left(i\right) = z \cdot \sum_{s} {q_{s} \cdot x\left(\operatorname{row}\left(s, i\right)\right)}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphRingPoints.actionAut_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

At row i the map has value ζ times the sum, over graph automorphisms σ, of qσ times the input coordinate at the inverse paired permutation of i.

**Theorem 1.3 (Multiplication of the parameters).**

$$\operatorname{pair}\left(z, q\right) \cdot \operatorname{pair}\left(w, r\right) = \operatorname{pair}\left(z \cdot w, \operatorname{convolution}\left(q, r\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphRingPoints.parameter_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Multiply the scalar roots and convolve the partitions. The coefficient at υ is the sum of qσ rτ over στ = υ, in the order of composition of the linear maps.

**Definition 1.4 (Exact field specialization).**

$$\operatorname{transport}\left(\operatorname{act}\left(z, \operatorname{point}\left(s\right)\right)\right) = \operatorname{fieldAction}\left(z, s\right)$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphRingPoints.fieldSpecialization` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The ring construction specializes to the original multilinear product. In the field classification, the graph permutation corresponds to the partition concentrated at that permutation. Under this identification the earlier field map and the ring map give the same linear equivalence.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphRingPoints.actionAut_apply`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphRingPoints.automorphismMulEquiv`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphRingPoints.fieldSpecialization`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphRingPoints.parameter_mul`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/DiagonalRingMonomial](DiagonalRingMonomial.md)
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphEvolutionAlgebra](PairedDigraphEvolutionAlgebra.md)
