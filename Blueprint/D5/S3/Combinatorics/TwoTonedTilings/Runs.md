# Maximal runs in compositions

## Abstract

The second difference for individual maximal runs in compositions.

**Definition 1.1 (Marked maximal runs).**

Lean statement: `D5/S3/Combinatorics/TwoTonedTilings/Runs.R`

*Formalization.* `D5/S3/Combinatorics/TwoTonedTilings/Runs.R` (`✓ std3`).

*Citation.* Robert Davis and Gregory L. Simay (2020). *Further Combinatorics and Applications of Two-Toned Tilings (arXiv v1)*. URL: <https://arxiv.org/abs/2001.11089v1>.

*Commentary.*

A composition is an ordered list of positive parts of total n. A run is a marked start of exactly l adjacent copies of k with no equal part immediately before or after it. Each qualifying start contributes once.

**Theorem 1.2 (Davis and Simay’s second difference).**

$$\forall n \in \mathbb{N},\; \forall k \in \mathbb{N},\; \forall l \in \mathbb{N},\; 0 < k \Rightarrow \left(0 < l \Rightarrow R\left(n, k, l\right) = A\left(n - k \cdot (l)\right) - 2 \cdot (A\left(n - k \cdot (l + 1)\right)) + A\left(n - k \cdot (l + 2)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TwoTonedTilings/Runs.conjecture_3_44` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Robert Davis and Gregory L. Simay (2020). *Further Combinatorics and Applications of Two-Toned Tilings (arXiv v1)*. URL: <https://arxiv.org/abs/2001.11089v1>.

*Commentary.*

For every natural n and positive k and l, take all three residual weights in the integers. The count A at a nonnegative weight is the number of one-red-square tilings with that many white cells. It is zero at negative weights.

Cut out the marked block to obtain two ordered gaps. These gaps also describe the white tiles on either side of the unique red square. Each extension event is equivalent to a mark of length l+1 and their intersection to a mark of length l+2. Inclusion–exclusion gives the formula. The cut allows empty gaps and the mark distinguishes repeated occurrences.

## References

- Truth anchor: `D5/S3/Combinatorics/TwoTonedTilings/Runs.R`
- Truth anchor: `D5/S3/Combinatorics/TwoTonedTilings/Runs.conjecture_3_44`
- Dependency: [D5/S3/Combinatorics/TwoTonedTilings/Carrier](Carrier.md)
