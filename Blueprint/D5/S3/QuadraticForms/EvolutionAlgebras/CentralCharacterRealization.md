# Finite group realization over a field

## Abstract

A central character realizes a finite group as the full field automorphism group.

Let K be a field, m ≥ 2, H a finite group and C a central subgroup of H. The character identifies C with the full subgroup of units of K whose (m−1)st power is 1. The field-valued construction works with this hypothesis. The constant group scheme assertion concerns all commutative K-algebras and has the additional primitive-root condition that the polynomial T^(m−1)−1 splits into distinct linear factors over K.

**Definition 1.1 (The quotient subdivision).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRealization.Vertices`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRealization.Vertices` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use the quotient Q = H/C as the core. At each x there is a path to xt for every label t in Q, as well as an extra path from x to itself. The ordinary identity label and the extra label are distinct elements of Option Q. A finite enumeration assigns different codes to them and to every other label. The path for a label with code k has k+2 arrows.

**Definition 1.2 (The weighted paired product).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRealization.product`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRealization.product` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Choose a section s of the quotient map with s(1) = 1. Every nonterminal arrow has weight 1. The terminal arrow on the path from x with label t has weight χ(s(xt)⁻¹ s(x) s(t)), using t = 1 for the extra label. These weights are units. Every pair outside the edge relation has weight zero. The two tagged copies of the vertices form a natural basis, and their constant products are the weighted paired product basis.

**Definition 1.3 (The coordinate product over an extension field).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRealization.productOver`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRealization.productOver` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For an extension field L of K, use the same tagged vertices and apply algebraMap K L to each weight. This gives the coefficientwise extension in the given basis, since the remaining structure coefficients are zero and one and the first-tag diagonal coefficient adds one to the mapped weight.

**Theorem 1.4 (The realized coordinate product is simple over every extension field).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRealization.simple_over`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRealization.simple_over` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For m ≥ 2 the product over L is simple. The field embedding preserves the nonzero weight support, which is the strongly connected subdivision. Apply the weighted simplicity criterion to the L-coordinate product. This statement uses the model with coefficients mapped in the given basis.

**Definition 1.5 (The full group of field automorphisms).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRealization.automorphismMulEquiv`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRealization.automorphismMulEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An element g of H acts by left translation by its quotient image on the graph. The phase on a core x and on each internal vertex of a path starting at x is χ(s(ḡx)⁻¹ g s(x)). Phases compose by the law for successive left translations. Commutation with right multiplication by s(t) in H gives the terminal edge equation. Both endpoints of each nonterminal arrow have the same phase. The permutation and phase at core 1 distinguish elements of H. Every graph permutation is a left translation and lifts to H. Over the identity permutation, the elements of C supply every scalar root through χ. The resulting multiplicative equivalence has codomain the group of all K-linear equivalences preserving the actual m-ary product.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRealization.Vertices`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRealization.automorphismMulEquiv`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRealization.product`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRealization.productOver`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRealization.simple_over`
- Dependency: [D5/S3/FiniteGroups/CayleyDigraph/Subdivision](../../FiniteGroups/CayleyDigraph/Subdivision.md)
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra](WeightedPairedDigraphEvolutionAlgebra.md)
