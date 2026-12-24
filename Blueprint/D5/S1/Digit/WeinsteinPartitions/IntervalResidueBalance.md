# Fibonacci Partitions on an Index Interval

## Abstract

A size-preserving correspondence transfers weighted recognition to partitions on finite Fibonacci index intervals.

**Definition 1.1 (Counts of interval partitions by residue).**

Lean statement: `D5/S1/Digit/WeinsteinPartitions/IntervalResidueBalance.residueCount`

*Formalization.* `D5/S1/Digit/WeinsteinPartitions/IntervalResidueBalance.residueCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For natural shift, L, target, and residue, count the subsets of the positions i < L whose weights Nat.fib (shift + i + 2) sum to target and whose cardinality has the given remainder modulo three. Each position can be used at most once. A residue outside zero, one, and two has count zero.

**Theorem 1.2 (Weinstein's Conjecture 3.3).**

$$\begin{aligned}\forall a \in \mathbb{N}, b \in \mathbb{N}, n \in \mathbb{N},\; 0 < a \land \left(a \le b \land 0 < n\right) \Rightarrow\\\mathrm{let}\,r := \operatorname{residueCount}\left(a - 1, b - a + 1, n\right),\\(\forall i \in \mathbb{N}, j \in \mathbb{N},\; \left(i < 3 \land j < 3\right) \Rightarrow (r\left(i\right): \mathbb{Z}) - (r\left(j\right): \mathbb{Z}) \le 1) \land\\\left((r\left(0\right): \mathbb{Z}) - (r\left(1\right): \mathbb{Z})\right) \cdot \left((r\left(0\right): \mathbb{Z}) - (r\left(2\right): \mathbb{Z})\right) \cdot \left((r\left(1\right): \mathbb{Z}) - (r\left(2\right): \mathbb{Z})\right) = 0\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Digit/WeinsteinPartitions/IntervalResidueBalance.result` (`✓ std3`). ∎

*Resolves.* `Problems/weinstein-2023-interval-partition-balance` (proved) by `D5/S1/Digit/WeinsteinPartitions/IntervalResidueBalance.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"weinstein-2023-interval-partition-balance","declaration_gid":"D5/S1/Digit/WeinsteinPartitions/IntervalResidueBalance.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* F. V. Weinstein (2023). *On a theorem of J. Shallit concerning Fibonacci partitions*. DOI: [10.46298/cm.10769](https://doi.org/10.46298/cm.10769). URL: <https://arxiv.org/abs/2009.03725v5>.

*Commentary.*

Weinstein's fₖ is Nat.fib (k + 1) for k ≥ 1. With shift a − 1 and length L = b − a + 1, the available weights are exactly f_a through f_b. The bound includes both orders of each residue pair, and the product vanishes exactly when two counts agree.

The interval transfer uses the fact that equality of two finite Fibonacci subset sums is invariant under shifting every index by the same amount. Carrying adjacent positions preserves every shifted sum, and Zeckendorf uniqueness identifies the resulting nonadjacent set at any fixed shift. When a partition exists, the canonical word for its unshifted sum fits in L + 1 bits and represents n at the required shift.

The leading input bit is forced to zero to exclude the extra position. Reading it with the leading target bit starts the remaining L positions at A or B. The occupied positions give a bijection from the accepted input words to the interval partitions, preserving the number of ones as the number of parts. This identifies each residue count with the corresponding weighted recognizer count. If there is no interval partition, all three counts are zero.

## References

- Truth anchor: `D5/S1/Digit/WeinsteinPartitions/IntervalResidueBalance.residueCount`
- Truth anchor: `D5/S1/Digit/WeinsteinPartitions/IntervalResidueBalance.result`
- Dependency: [D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer](WeightedRecognizer.md)
