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

**Definition 1.2 (Domain of a partial conjugation).**

Lean statement: `D5/S0/Certificates/Algebra/ReesPartialInner.Domain`

*Formalization.* `D5/S0/Certificates/Algebra/ReesPartialInner.Domain` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* João Araújo; Wolfram Bentz; Michael Kinyon; Janusz Konieczny; António Malheiro; Valentin Mercier (2026). *The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*. DOI: [10.1016/j.jalgebra.2026.04.059](https://doi.org/10.1016/j.jalgebra.2026.04.059). URL: <https://arxiv.org/abs/2605.00041v1>.

*Commentary.*

The two domain equations are uvx=x and xuv=x inside the identity extension.

**Definition 1.3 (The partial conjugating bijection).**

Lean statement: `D5/S0/Certificates/Algebra/ReesPartialInner.generator`

*Formalization.* `D5/S0/Certificates/Algebra/ReesPartialInner.generator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* João Araújo; Wolfram Bentz; Michael Kinyon; Janusz Konieczny; António Malheiro; Valentin Mercier (2026). *The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*. DOI: [10.1016/j.jalgebra.2026.04.059](https://doi.org/10.1016/j.jalgebra.2026.04.059). URL: <https://arxiv.org/abs/2605.00041v1>.

*Commentary.*

The output on the domain is vxu. Swapping u and v gives the inverse partial bijection. The option-valued map returns none off the domain.

**Definition 1.4 (Literal generated monoid).**

Lean statement: `D5/S0/Certificates/Algebra/ReesPartialInner.Inn`

*Formalization.* `D5/S0/Certificates/Algebra/ReesPartialInner.Inn` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* João Araújo; Wolfram Bentz; Michael Kinyon; Janusz Konieczny; António Malheiro; Valentin Mercier (2026). *The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*. DOI: [10.1016/j.jalgebra.2026.04.059](https://doi.org/10.1016/j.jalgebra.2026.04.059). URL: <https://arxiv.org/abs/2605.00041v1>.

*Commentary.*

Use multiplicative closure with total identity. The generating pairs use the original semigroup elements together with the added identity exactly when there is more than one block. Inversion preserves the closure.

**Definition 1.5 (Brandt multiplication).**

Lean statement: `D5/S0/Certificates/Algebra/ReesPartialInner.Brandt`

*Formalization.* `D5/S0/Certificates/Algebra/ReesPartialInner.Brandt` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* João Araújo; Wolfram Bentz; Michael Kinyon; Janusz Konieczny; António Malheiro; Valentin Mercier (2026). *The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*. DOI: [10.1016/j.jalgebra.2026.04.059](https://doi.org/10.1016/j.jalgebra.2026.04.059). URL: <https://arxiv.org/abs/2605.00041v1>.

*Commentary.*

An arrow carries a source block, a label, and a target block. Products with matching middle blocks multiply the labels in application order. Mismatches give the absorbing zero. The global identity is a separate constructor when there is more than one block. In one block the identity is the loop with identity label.

**Definition 1.6 (The multiplicative equivalence).**

Lean statement: `D5/S0/Certificates/Algebra/ReesPartialInner.brandtEquiv`

*Formalization.* `D5/S0/Certificates/Algebra/ReesPartialInner.brandtEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* João Araújo; Wolfram Bentz; Michael Kinyon; Janusz Konieczny; António Malheiro; Valentin Mercier (2026). *The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*. DOI: [10.1016/j.jalgebra.2026.04.059](https://doi.org/10.1016/j.jalgebra.2026.04.059). URL: <https://arxiv.org/abs/2605.00041v1>.

*Commentary.*

For nonempty index types and a nonsingleton Rees carrier, the displayed equivalence maps zero to the empty map and the separate global unit to the total identity. At block (i,lambda) use the coordinate P(lambda,i)a. An arrow labelled by c modulo the center acts in these coordinates by t -> c inverse times t times c. All local arrows occur. Partial-map composition agrees with the Brandt product, so the sandwich matrix disappears.

**Theorem 1.7 (The singleton carrier).**

Lean statement: `D5/S0/Certificates/Algebra/ReesPartialInner.inn_subsingleton`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Algebra/ReesPartialInner.inn_subsingleton` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* João Araújo; Wolfram Bentz; Michael Kinyon; Janusz Konieczny; António Malheiro; Valentin Mercier (2026). *The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*. DOI: [10.1016/j.jalgebra.2026.04.059](https://doi.org/10.1016/j.jalgebra.2026.04.059). URL: <https://arxiv.org/abs/2605.00041v1>.

*Commentary.*

When the Rees carrier has one element, the literal generators all give the identity, and their closure has one element.

## References

- Truth anchor: `D5/S0/Certificates/Algebra/ReesPartialInner.Brandt`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesPartialInner.Domain`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesPartialInner.Inn`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesPartialInner.Rees`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesPartialInner.brandtEquiv`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesPartialInner.generator`
- Truth anchor: `D5/S0/Certificates/Algebra/ReesPartialInner.inn_subsingleton`
