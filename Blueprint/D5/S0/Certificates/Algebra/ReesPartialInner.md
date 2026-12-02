# Partial inner maps in Brandt coordinates

## Abstract

The literal partial inner maps of a Rees matrix semigroup have Brandt coordinates.

**Definition 1.1 (Rees matrix multiplication).**

Lean statement: `D5/S0/Certificates/Algebra/ReesPartialInner.Rees`

*Formalization.* `D5/S0/Certificates/Algebra/ReesPartialInner.Rees` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* João Araújo; Wolfram Bentz; Michael Kinyon; Janusz Konieczny; António Malheiro; Valentin Mercier (2026). *The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*. DOI: [10.1016/j.jalgebra.2026.04.059](https://doi.org/10.1016/j.jalgebra.2026.04.059). URL: <https://arxiv.org/abs/2605.00041v1>.

*Commentary.*

The carrier consists of triples (i,a,lambda). The product with (j,b,mu) has row i, column mu, and entry a times P(lambda,j) times b. The row and column types and the group are arbitrary, and every sandwich entry is group-valued.

**Definition 1.2 (Associative Rees product).**

Lean statement: `D5/S0/Certificates/Algebra/ReesPartialInner.reesSemigroup`

*Formalization.* `D5/S0/Certificates/Algebra/ReesPartialInner.reesSemigroup` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* João Araújo; Wolfram Bentz; Michael Kinyon; Janusz Konieczny; António Malheiro; Valentin Mercier (2026). *The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*. DOI: [10.1016/j.jalgebra.2026.04.059](https://doi.org/10.1016/j.jalgebra.2026.04.059). URL: <https://arxiv.org/abs/2605.00041v1>.

*Commentary.*

Associativity follows by expanding the two sandwich entries and using associativity in the coefficient group.

**Definition 1.3 (Partial bijections).**

Lean statement: `D5/S0/Certificates/Algebra/ReesPartialInner.PartialMaps`

*Formalization.* `D5/S0/Certificates/Algebra/ReesPartialInner.PartialMaps` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* João Araújo; Wolfram Bentz; Michael Kinyon; Janusz Konieczny; António Malheiro; Valentin Mercier (2026). *The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*. DOI: [10.1016/j.jalgebra.2026.04.059](https://doi.org/10.1016/j.jalgebra.2026.04.059). URL: <https://arxiv.org/abs/2605.00041v1>.

*Commentary.*

The underlying partial equivalence records an option-valued map and its inverse.

**Definition 1.4 (Composition in application order).**

Lean statement: `D5/S0/Certificates/Algebra/ReesPartialInner.partialMapsMonoid`

*Formalization.* `D5/S0/Certificates/Algebra/ReesPartialInner.partialMapsMonoid` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* João Araújo; Wolfram Bentz; Michael Kinyon; Janusz Konieczny; António Malheiro; Valentin Mercier (2026). *The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*. DOI: [10.1016/j.jalgebra.2026.04.059](https://doi.org/10.1016/j.jalgebra.2026.04.059). URL: <https://arxiv.org/abs/2605.00041v1>.

*Commentary.*

Multiply maps by applying the left factor first. The unit is the total identity map.

**Definition 1.5 (Domain of a partial conjugation).**

Lean statement: `D5/S0/Certificates/Algebra/ReesPartialInner.Domain`

*Formalization.* `D5/S0/Certificates/Algebra/ReesPartialInner.Domain` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* João Araújo; Wolfram Bentz; Michael Kinyon; Janusz Konieczny; António Malheiro; Valentin Mercier (2026). *The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*. DOI: [10.1016/j.jalgebra.2026.04.059](https://doi.org/10.1016/j.jalgebra.2026.04.059). URL: <https://arxiv.org/abs/2605.00041v1>.

*Commentary.*

The two domain equations are uvx=x and xuv=x inside the identity extension.

**Definition 1.6 (The partial conjugating bijection).**

Lean statement: `D5/S0/Certificates/Algebra/ReesPartialInner.generator`

*Formalization.* `D5/S0/Certificates/Algebra/ReesPartialInner.generator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* João Araújo; Wolfram Bentz; Michael Kinyon; Janusz Konieczny; António Malheiro; Valentin Mercier (2026). *The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*. DOI: [10.1016/j.jalgebra.2026.04.059](https://doi.org/10.1016/j.jalgebra.2026.04.059). URL: <https://arxiv.org/abs/2605.00041v1>.

*Commentary.*

The output on the domain is vxu. Swapping u and v gives the inverse partial bijection. The option-valued map returns none off the domain.

**Definition 1.7 (The identity convention).**

Lean statement: `D5/S0/Certificates/Algebra/ReesPartialInner.IsConjugator`

*Formalization.* `D5/S0/Certificates/Algebra/ReesPartialInner.IsConjugator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* João Araújo; Wolfram Bentz; Michael Kinyon; Janusz Konieczny; António Malheiro; Valentin Mercier (2026). *The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*. DOI: [10.1016/j.jalgebra.2026.04.059](https://doi.org/10.1016/j.jalgebra.2026.04.059). URL: <https://arxiv.org/abs/2605.00041v1>.

*Commentary.*

A conjugator is an original Rees element, or the formal added identity when the block index type is nontrivial.

**Definition 1.8 (Literal generated monoid).**

Lean statement: `D5/S0/Certificates/Algebra/ReesPartialInner.Inn`

*Formalization.* `D5/S0/Certificates/Algebra/ReesPartialInner.Inn` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* João Araújo; Wolfram Bentz; Michael Kinyon; Janusz Konieczny; António Malheiro; Valentin Mercier (2026). *The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*. DOI: [10.1016/j.jalgebra.2026.04.059](https://doi.org/10.1016/j.jalgebra.2026.04.059). URL: <https://arxiv.org/abs/2605.00041v1>.

*Commentary.*

Use multiplicative closure with total identity. The generating pairs use the original semigroup elements together with the added identity exactly when there is more than one block. Inversion preserves the closure.

**Definition 1.9 (The central quotient).**

Lean statement: `D5/S0/Certificates/Algebra/ReesPartialInner.CentralQuotient`

*Formalization.* `D5/S0/Certificates/Algebra/ReesPartialInner.CentralQuotient` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* João Araújo; Wolfram Bentz; Michael Kinyon; Janusz Konieczny; António Malheiro; Valentin Mercier (2026). *The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*. DOI: [10.1016/j.jalgebra.2026.04.059](https://doi.org/10.1016/j.jalgebra.2026.04.059). URL: <https://arxiv.org/abs/2605.00041v1>.

*Commentary.*

The group of labels is G modulo its center, the kernel of the conjugation map.

**Definition 1.10 (Brandt multiplication).**

Lean statement: `D5/S0/Certificates/Algebra/ReesPartialInner.Brandt`

*Formalization.* `D5/S0/Certificates/Algebra/ReesPartialInner.Brandt` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* João Araújo; Wolfram Bentz; Michael Kinyon; Janusz Konieczny; António Malheiro; Valentin Mercier (2026). *The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*. DOI: [10.1016/j.jalgebra.2026.04.059](https://doi.org/10.1016/j.jalgebra.2026.04.059). URL: <https://arxiv.org/abs/2605.00041v1>.

*Commentary.*

An arrow carries a source block, a label, and a target block. Products with matching middle blocks multiply the labels in application order. Mismatches give the absorbing zero. The global identity is a separate constructor when there is more than one block. In one block the identity is the loop with identity label.

**Definition 1.11 (The Brandt identity).**

Lean statement: `D5/S0/Certificates/Algebra/ReesPartialInner.unit`

*Formalization.* `D5/S0/Certificates/Algebra/ReesPartialInner.unit` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* João Araújo; Wolfram Bentz; Michael Kinyon; Janusz Konieczny; António Malheiro; Valentin Mercier (2026). *The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*. DOI: [10.1016/j.jalgebra.2026.04.059](https://doi.org/10.1016/j.jalgebra.2026.04.059). URL: <https://arxiv.org/abs/2605.00041v1>.

*Commentary.*

On multiple blocks use the global unit. On a single block use its identity loop.

**Definition 1.12 (The Brandt product).**

Lean statement: `D5/S0/Certificates/Algebra/ReesPartialInner.product`

*Formalization.* `D5/S0/Certificates/Algebra/ReesPartialInner.product` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* João Araújo; Wolfram Bentz; Michael Kinyon; Janusz Konieczny; António Malheiro; Valentin Mercier (2026). *The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*. DOI: [10.1016/j.jalgebra.2026.04.059](https://doi.org/10.1016/j.jalgebra.2026.04.059). URL: <https://arxiv.org/abs/2605.00041v1>.

*Commentary.*

Concatenate matching arrows and multiply their group labels. An unmatched pair gives zero, which absorbs on both sides.

**Definition 1.13 (The Brandt monoid with zero).**

Lean statement: `D5/S0/Certificates/Algebra/ReesPartialInner.brandtMonoidWithZero`

*Formalization.* `D5/S0/Certificates/Algebra/ReesPartialInner.brandtMonoidWithZero` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* João Araújo; Wolfram Bentz; Michael Kinyon; Janusz Konieczny; António Malheiro; Valentin Mercier (2026). *The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*. DOI: [10.1016/j.jalgebra.2026.04.059](https://doi.org/10.1016/j.jalgebra.2026.04.059). URL: <https://arxiv.org/abs/2605.00041v1>.

*Commentary.*

The Brandt product is associative and the stated unit and absorbing zero give a monoid with zero.

**Definition 1.14 (The multiplicative equivalence).**

Lean statement: `D5/S0/Certificates/Algebra/ReesPartialInner.brandtEquiv`

*Formalization.* `D5/S0/Certificates/Algebra/ReesPartialInner.brandtEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* João Araújo; Wolfram Bentz; Michael Kinyon; Janusz Konieczny; António Malheiro; Valentin Mercier (2026). *The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*. DOI: [10.1016/j.jalgebra.2026.04.059](https://doi.org/10.1016/j.jalgebra.2026.04.059). URL: <https://arxiv.org/abs/2605.00041v1>.

*Commentary.*

For nonempty index types and a nonsingleton Rees carrier, the displayed equivalence maps zero to the empty map and the separate global unit to the total identity. At block (i,lambda) use the coordinate P(lambda,i)a. An arrow labelled by c modulo the center acts in these coordinates by t -> c inverse times t times c. All local arrows occur. Partial-map composition agrees with the Brandt product, so the sandwich matrix disappears.

**Definition 1.15 (Inversion in the generated monoid).**

Lean statement: `D5/S0/Certificates/Algebra/ReesPartialInner.innInvolutiveInv`

*Formalization.* `D5/S0/Certificates/Algebra/ReesPartialInner.innInvolutiveInv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* João Araújo; Wolfram Bentz; Michael Kinyon; Janusz Konieczny; António Malheiro; Valentin Mercier (2026). *The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*. DOI: [10.1016/j.jalgebra.2026.04.059](https://doi.org/10.1016/j.jalgebra.2026.04.059). URL: <https://arxiv.org/abs/2605.00041v1>.

*Commentary.*

Inversion takes the inverse partial bijection. It swaps the inputs of a generator and reverses the order of a product.

**Theorem 1.16 (A carrier with at most one element).**

Lean statement: `D5/S0/Certificates/Algebra/ReesPartialInner.inn_subsingleton`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Algebra/ReesPartialInner.inn_subsingleton` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* João Araújo; Wolfram Bentz; Michael Kinyon; Janusz Konieczny; António Malheiro; Valentin Mercier (2026). *The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*. DOI: [10.1016/j.jalgebra.2026.04.059](https://doi.org/10.1016/j.jalgebra.2026.04.059). URL: <https://arxiv.org/abs/2605.00041v1>.

*Commentary.*

When the Rees carrier has at most one element, every allowed generator equals the identity and the generated monoid has one element.

## References

- Truth anchor: `D5/S0/Certificates/Algebra/ReesPartialInner.Brandt`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesPartialInner.CentralQuotient`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesPartialInner.Domain`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesPartialInner.Inn`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesPartialInner.IsConjugator`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesPartialInner.PartialMaps`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesPartialInner.Rees`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesPartialInner.brandtEquiv`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesPartialInner.brandtMonoidWithZero`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesPartialInner.generator`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesPartialInner.innInvolutiveInv`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesPartialInner.inn_subsingleton`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesPartialInner.partialMapsMonoid`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesPartialInner.product`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesPartialInner.reesSemigroup`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesPartialInner.unit`
