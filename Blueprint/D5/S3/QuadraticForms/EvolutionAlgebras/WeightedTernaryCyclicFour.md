# The weighted ternary realization of the cyclic group of order four

## Abstract

A weighted ternary evolution algebra realizes the cyclic group of order four.

The natural basis has two core vectors and their two partners. The core edges from 0 to 1 and from 1 to 0 have weights 1 and −1. The block map sending (x,y) to (Lx+y,x) has inverse (u,v) ↦ (v,u−Lv), so the four constant products form a basis over every commutative coefficient ring.

**Theorem 1.1 (The ternary basis table).**

$$m\left(e_{0}, e_{0}, e_{0}\right) = e_{0}+f_{0}+e_{1}, m\left(e_{1}, e_{1}, e_{1}\right) = e_{1}+f_{1}-e_{0}, m\left(f_{0}, f_{0}, f_{0}\right) = e_{0}, m\left(f_{1}, f_{1}, f_{1}\right) = e_{1}, \operatorname{mixed}\left(t\right) \Rightarrow m\left(t\right) = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedTernaryCyclicFour.multiplication_table` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The last equality applies to every basis tuple with two distinct indices.

**Theorem 1.2 (The square of the signed swap).**

$$J^{2}\left(x\right) = -x$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedTernaryCyclicFour.J_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The signed swap J sends e₀ to e₁, e₁ to −e₀, f₀ to f₁ and f₁ to −f₀. It preserves the ternary multilinear product.

**Definition 1.3 (The full automorphism group over a field).**

$$p: C_{4} \sim \operatorname{Aut}\left(m\right), \forall g, p\left(g\right) = J^{\operatorname{rep}\left(g\right)}$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedTernaryCyclicFour.fieldMulEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Over a field with 2 ≠ 0 the isomorphism sends a residue g to J raised to its representative in {0,1,2,3}. A monomial automorphism preserves the support, so it either fixes the paired indices or swaps both. The diagonal coefficients force a square-one weight and the signed edges force the relative signs. The nonidentity quotient element has only order-four lifts, so the scalar-sign extension is nonsplit.

**Theorem 1.4 (The unique idempotent partition over a ring).**

$$\exists ! q, \operatorname{Partition}\left(q\right) \land \forall x, f\left(x\right) = \sum_{n} {q\left(n\right) \cdot J^{n}\left(x\right)}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedTernaryCyclicFour.unique_idempotent_mixture` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Over any commutative ring where 2 is a unit, each automorphism has a unique complete orthogonal idempotent family indexed by the four powers of J. On the original permutation corners the action is a square-one unit times the identity or the signed swap. If u and v are the two core coordinates of the image of e₀, the four coefficients in order are (u²+u)/2, (v²+v)/2, (u²−u)/2 and (v²−v)/2. The argument includes disconnected rings, rings with nilpotents and the zero ring.

**Definition 1.5 (Each idempotent partition gives an automorphism).**

$$\operatorname{Partitions}\left(4\right) \sim \operatorname{Aut}\left(m\right), p\left(q\right)\left(x\right) = \sum_{n} {q\left(n\right) \cdot J^{n}\left(x\right)}$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedTernaryCyclicFour.ringPointsEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

For each partition, composing with the corresponding mixture of inverse powers gives the identity. On the component with idempotent qₙ the map is Jⁿ, so multilinearity gives product preservation. The equivalence assumes 2 is a unit.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedTernaryCyclicFour.J_square`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedTernaryCyclicFour.fieldMulEquiv`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedTernaryCyclicFour.multiplication_table`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedTernaryCyclicFour.ringPointsEquiv`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedTernaryCyclicFour.unique_idempotent_mixture`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphRingPoints](PairedDigraphRingPoints.md)
