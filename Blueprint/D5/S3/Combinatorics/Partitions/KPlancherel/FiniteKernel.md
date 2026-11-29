# FiniteKernel

## Abstract

A strictly positive harmonic function gives a probability transition by diagonal scaling. Reversal through an involution supplies the stationary product. A maximizer of the ratio of any stationary vector to that product forces the same ratio along every positive edge.

A strictly positive harmonic function gives a probability transition by diagonal scaling. Reversal through an involution supplies the stationary product. A maximizer of the ratio of any stationary vector to that product forces the same ratio along every positive edge.

**Definition 1.1 (Stationary).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/FiniteKernel.Stationary`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/FiniteKernel.Stationary` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def Stationary (P : S → S → F) (u : S → F) : Prop

**Definition 1.2 (StationaryProbability).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/FiniteKernel.StationaryProbability`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/FiniteKernel.StationaryProbability` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def StationaryProbability (P : S → S → F) (u : S → F) : Prop

**Definition 1.3 (doob).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/FiniteKernel.doob`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/FiniteKernel.doob` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def doob (Q : S → S → F) (h : S → F) (x y : S) : F

**Theorem 1.4 (doob_row_sum).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/FiniteKernel.doob_row_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/FiniteKernel.doob_row_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem doob_row_sum (Q : S → S → F) (h : S → F) (positive : ∀ x, 0 < h x) (harmonic : ∀ x, (∑ y, Q x y * h y) = h x) (x : S) : (∑ y, doob Q h x y) = 1

**Theorem 1.5 (stationary_product).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/FiniteKernel.stationary_product`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/FiniteKernel.stationary_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem stationary_product (Q : S → S → F) (h : S → F) (c : S ≃ S) (positive : ∀ x, 0 < h x) (harmonic : ∀ x, (∑ y, Q x y * h y) = h x) (reverse : ∀ x y, Q x y = Q (c y) (c x)) : Stationary (doob Q h) (fun x => h x * h (c x))

**Theorem 1.6 (unique_normalized_product).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/FiniteKernel.unique_normalized_product`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/FiniteKernel.unique_normalized_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem unique_normalized_product [Nonempty S] (Q : S → S → F) (h : S → F) (c : S ≃ S) (involutive : Function.Involutive c) (nonnegative : ∀ x y, 0 ≤ Q x y) (positive : ∀ x, 0 < h x) (harmonic : ∀ x, (∑ y, Q x y * h y) = h x) (reverse : ∀ x y, Q x y = Q (c y) (c x)) (connected : ∀ x y, Relation.ReflTransGen (fun a b => 0 < doob Q h a b) x y) : let w := fun x => h x * h (c x) let Z := ∑ x, w x let π := fun x => w x / Z StationaryProbability (doob Q h) π ∧ (∀ u, StationaryProbability (doob Q h) u → u = π) ∧ (∀ x, π (c x) = π x)

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/FiniteKernel.Stationary`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/FiniteKernel.StationaryProbability`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/FiniteKernel.doob`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/FiniteKernel.doob_row_sum`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/FiniteKernel.stationary_product`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/FiniteKernel.unique_normalized_product`
