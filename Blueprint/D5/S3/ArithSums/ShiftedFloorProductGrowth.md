# Shifted floor products

## Abstract

Logarithmic growth and generating-function radii of shifted floor products.

The OEIS triangle A207645 supplies the row and column bounds. Equation (5) and Corollary 2 of A direct proof and extensions of Hanna's floor-product root limit by Ma and Zhang supply the logarithmic identity, the limit, and the radii. The border sequences are A207646 and A207647. The row and antidiagonal sums are A207643 and A207644.

**Definition 1.1 (Triangle entry).**

$$\forall r \in \mathbb{N}, \forall k \in \mathbb{N}, \operatorname{triangle}\left(r, k\right) = \prod_{i \in \operatorname{range}\left(k\right)} (\operatorname{div}\left(r, i + 1\right) - 1)$$

*Formalization.* `D5/S3/ArithSums/ShiftedFloorProductGrowth.triangle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Natural subtraction and division give the source's factors on the row. An empty product is one. A prefix past the boundary contains a zero factor.

**Definition 1.2 (Right border).**

$$\forall r \in \mathbb{N}, \operatorname{fullRow}\left(r\right) = \operatorname{triangle}\left(r, \operatorname{div}\left(r, 2\right)\right)$$

*Formalization.* `D5/S3/ArithSums/ShiftedFloorProductGrowth.fullRow` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The final column is the floor of half the row index.

**Definition 1.3 (Logarithmic increments).**

$$\forall i \in \mathbb{N}, \operatorname{beta}\left(i\right) = \operatorname{log}\left((i: \mathbb{R}) + 2\right) - \operatorname{log}\left((i: \mathbb{R}) + 1\right)$$

*Formalization.* `D5/S3/ArithSums/ShiftedFloorProductGrowth.beta` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The note's weight at j = i + 2 is log(j/(j-1)).

**Definition 1.4 (Logarithmic growth constant).**

$$d = \operatorname{tsum}\left((fun (i: \mathbb{N}) \mapsto \frac{\operatorname{beta}\left(i\right)}{(i: \mathbb{R}) + 3})\right)$$

*Formalization.* `D5/S3/ArithSums/ShiftedFloorProductGrowth.d` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The denominator j+1 becomes i+3 under the same reindexing.

**Theorem 1.5 (Counting the factors at each threshold).**

$$\forall r \in \mathbb{N}, \forall k \in \mathbb{N}, k \leq \operatorname{div}\left(r, 2\right) \implies \operatorname{log}\left((\operatorname{triangle}\left(r, k\right): \mathbb{R})\right) = \operatorname{tsum}\left((fun (i: \mathbb{N}) \mapsto (\operatorname{min}\left(k, \operatorname{div}\left(r, i + 3\right)\right): \mathbb{R}) \cdot \operatorname{beta}\left(i\right))\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/ArithSums/ShiftedFloorProductGrowth.log_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A factor reaches the source threshold j precisely when its column is at most the floor of r/(j+1). The logarithmic increments telescope within each factor.

**Theorem 1.6 (Full-row logarithmic growth).**

$$(\operatorname{HasSum}\left((fun (i: \mathbb{N}) \mapsto \frac{\operatorname{beta}\left(i\right)}{(i: \mathbb{R}) + 3}), d\right)) \land ((\forall r \in \mathbb{N}, \operatorname{log}\left((\operatorname{fullRow}\left(r\right): \mathbb{R})\right) \leq (r: \mathbb{R}) \cdot d) \land (\operatorname{Tendsto}\left((fun (r: \mathbb{N}) \mapsto \frac{\operatorname{log}\left((\operatorname{fullRow}\left(r\right): \mathbb{R})\right)}{(r: \mathbb{R})}), atTop, \operatorname{nhds}\left(d\right)\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/ArithSums/ShiftedFloorProductGrowth.fullRow_growth` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The border includes all thresholds. The Pillai kernel supplies a summable majorant, and the Pillai quotient-ratio limit gives convergence at each threshold.

**Definition 1.7 (Row sum).**

$$\forall n \in \mathbb{N}, \operatorname{rowSum}\left(n\right) = \sum_{k \in \operatorname{range}\left(\operatorname{div}\left(n, 2\right) + 1\right)} (\operatorname{triangle}\left(n, k\right))$$

*Formalization.* `D5/S3/ArithSums/ShiftedFloorProductGrowth.rowSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every column through the right border is included.

**Definition 1.8 (Antidiagonal sum).**

$$\forall n \in \mathbb{N}, \operatorname{antidiagonalSum}\left(n\right) = \sum_{k \in \operatorname{range}\left(\operatorname{div}\left(n, 2\right) + 1\right)} (\operatorname{triangle}\left(n + 1 - k, k\right))$$

*Formalization.* `D5/S3/ArithSums/ShiftedFloorProductGrowth.antidiagonalSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The row and column add to n+1. The summation includes the source's zero terms.

**Theorem 1.9 (Generating-function radii).**

$$(\operatorname{radius}\left(\operatorname{ofScalars}\left(\mathbb{R}, (fun (n: \mathbb{N}) \mapsto (\operatorname{rowSum}\left(n\right): \mathbb{R}))\right)\right) = \operatorname{ofReal}\left(\operatorname{exp}\left(-(d)\right)\right)) \land (\operatorname{radius}\left(\operatorname{ofScalars}\left(\mathbb{R}, (fun (n: \mathbb{N}) \mapsto (\operatorname{antidiagonalSum}\left(n\right): \mathbb{R}))\right)\right) = \operatorname{ofReal}\left(\operatorname{exp}\left(-(\frac{3}{4} \cdot d)\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/ArithSums/ShiftedFloorProductGrowth.generating_function_radii` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full row supplies a lower bound for the row sum. On an antidiagonal, column floor((n+2)/4) already contains all nontrivial factors of its row. Each nonzero entry is bounded by exp(3(n+1)d/4). The Cauchy–Hadamard theorem gives both radii.

**Theorem 1.10 (Even and odd border roots).**

$$(\operatorname{Tendsto}\left((fun (n: \mathbb{N}) \mapsto (\operatorname{fullRow}\left(2 \cdot n\right): \mathbb{R})^{\frac{1}{(n: \mathbb{R})}}), atTop, \operatorname{nhds}\left(\operatorname{exp}\left(2 \cdot d\right)\right)\right)) \land (\operatorname{Tendsto}\left((fun (n: \mathbb{N}) \mapsto (\operatorname{fullRow}\left(2 \cdot n + 1\right): \mathbb{R})^{\frac{1}{(n: \mathbb{R})}}), atTop, \operatorname{nhds}\left(\operatorname{exp}\left(2 \cdot d\right)\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/ArithSums/ShiftedFloorProductGrowth.border_root_limits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The row index divided by the root index tends to two in both subsequences.

## References

- Truth anchor: `D5/S3/ArithSums/ShiftedFloorProductGrowth.antidiagonalSum`
- Truth anchor: `D5/S3/ArithSums/ShiftedFloorProductGrowth.beta`
- Truth anchor: `D5/S3/ArithSums/ShiftedFloorProductGrowth.border_root_limits`
- Truth anchor: `D5/S3/ArithSums/ShiftedFloorProductGrowth.d`
- Truth anchor: `D5/S3/ArithSums/ShiftedFloorProductGrowth.fullRow`
- Truth anchor: `D5/S3/ArithSums/ShiftedFloorProductGrowth.fullRow_growth`
- Truth anchor: `D5/S3/ArithSums/ShiftedFloorProductGrowth.generating_function_radii`
- Truth anchor: `D5/S3/ArithSums/ShiftedFloorProductGrowth.log_identity`
- Truth anchor: `D5/S3/ArithSums/ShiftedFloorProductGrowth.rowSum`
- Truth anchor: `D5/S3/ArithSums/ShiftedFloorProductGrowth.triangle`
- Dependency: [D5/S3/ArithSums/A400361PillaiMean](A400361PillaiMean.md)
