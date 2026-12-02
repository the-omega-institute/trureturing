# PieriRows

## Abstract

Cancellation leaves exactly the incrementable rows for positive-width weak covers. Appending a length-one row supplies the zero-index column. The column-to-target map is injective before reduction.

Cancellation leaves exactly the incrementable rows for positive-width weak covers. Appending a length-one row supplies the zero-index column. The column-to-target map is injective before reduction.

**Definition 1.1 (weakRows).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.weakRows`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.weakRows` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def weakRows (κ : YoungDiagram) (k : ℕ) (A : List ℕ) : Finset (Fin A.length)

**Theorem 1.2 (sum_incrementedRows_eq_sum_weakRows).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.sum_incrementedRows_eq_sum_weakRows`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.sum_incrementedRows_eq_sum_weakRows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem sum_incrementedRows_eq_sum_weakRows {R : Type*} [CommRing R] (f : ℤ → R) (κ : YoungDiagram) (core : IsCore k κ) {A : List ℕ} (hs : A.SortedGE) (hsize : A.length = κ.colLen 0) (hget : ∀ a : Fin A.length, A.get a = shortHookCount κ k a.val) (hw : ∀ a : Fin A.length, A.get a < k) : let Y := fun a => evalFiniteRoots f (incrementedRowRoots k A a) (integerRows A + Pi.single a 1) ∑ a ∈ incomingRows k A 0, Y a = ∑ a ∈ weakRows κ k A, Y a

**Definition 1.3 (weakCoverTargets).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.weakCoverTargets`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.weakCoverTargets` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def weakCoverTargets (m : Multiplicities k) : Finset (Multiplicities k)

**Theorem 1.4 (sourcePolynomial_oneBoxPieri_iff_signedSum).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.sourcePolynomial_oneBoxPieri_iff_signedSum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.sourcePolynomial_oneBoxPieri_iff_signedSum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem sourcePolynomial_oneBoxPieri_iff_signedSum (σ : Type*) [Fintype σ] [DecidableEq σ] (m : Multiplicities k) : MvPolynomial.hsymm σ ℚ 1 * sourcePolynomial σ m = ∑ n ∈ weakCoverTargets m, sourcePolynomial σ n ↔ raisingPolynomialRows σ k (rows m ++ [1]) + (∑ a ∈ incomingRows k (rows m) 0, evalFiniteRoots (completeAt σ) (incrementedRowRoots k (rows m) a) (integerRows (rows m) + Pi.single a 1)) = ∑ n ∈ weakCoverTargets m, sourcePolynomial σ n

**Theorem 1.5 (rows_mem_pos_le).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.rows_mem_pos_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.rows_mem_pos_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem rows_mem_pos_le {m : Multiplicities k} {p : ℕ} (hp : p ∈ rows m) : 0 < p ∧ p ≤ k

**Theorem 1.6 (rows_liftReduced_get_lt).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.rows_liftReduced_get_lt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.rows_liftReduced_get_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem rows_liftReduced_get_lt (r : Reduced k) (a : Fin (rows (liftReduced r)).length) : (rows (liftReduced r)).get a < k

**Theorem 1.7 (rows_rawColumnTarget_zero).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.rows_rawColumnTarget_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.rows_rawColumnTarget_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem rows_rawColumnTarget_zero (hk : 0 < k) (m : Multiplicities k) : rows (rawColumnTarget m ⟨0, hk⟩) = rows m ++ [1]

**Theorem 1.8 (rows_rawColumnTarget_set).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.rows_rawColumnTarget_set`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.rows_rawColumnTarget_set` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem rows_rawColumnTarget_set {m : Multiplicities k} (i : Fin k) (a : Fin (rows m).length) (hi : (rows m).get a = i.val) (hfirst : ∀ b : Fin (rows m).length, b < a → i.val < (rows m).get b) : rows (rawColumnTarget m i) = (rows m).set a.val (i.val + 1)

**Theorem 1.9 (raisingPolynomialRows_set_increase).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.raisingPolynomialRows_set_increase`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.raisingPolynomialRows_set_increase` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem raisingPolynomialRows_set_increase (σ : Type*) [Fintype σ] [DecidableEq σ] (k : ℕ) (A : List ℕ) (a : Fin A.length) : raisingPolynomialRows σ k (A.set a.val (A.get a + 1)) = evalFiniteRoots (completeAt σ) (incrementedRowRoots k A a) (integerRows A + Pi.single a 1)

**Theorem 1.10 (pieri_of_polynomial).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.pieri_of_polynomial`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.pieri_of_polynomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem pieri_of_polynomial {k : ℕ} (m : Multiplicities k) (h : let σ := Fin (degree m + 1) MvPolynomial.hsymm σ ℚ 1 * sourcePolynomial σ m = ∑ n ∈ weakCoverTargets m, sourcePolynomial σ n) : ∑ i ∈ weakCoverColumns m, sourceCoefficient (rawColumnTarget m i) = sourceCoefficient m

**Theorem 1.11 (mem_weakRows_iff).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.mem_weakRows_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.mem_weakRows_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem mem_weakRows_iff (κ : YoungDiagram) (A : List ℕ) (hget : ∀ a : Fin A.length, A.get a = shortHookCount κ k a.val) (hw : ∀ a : Fin A.length, A.get a < k) (a : Fin A.length) : a ∈ weakRows κ k A ↔ Occupied κ (abacusHole κ a.val + 1) ∧ ¬ Occupied κ (abacusHole κ (a.val + k + 1 - shortHookCount κ k a.val) + 1)

**Theorem 1.12 (first_of_mem_weakRows).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.first_of_mem_weakRows`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.first_of_mem_weakRows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem first_of_mem_weakRows (κ : YoungDiagram) (core : IsCore k κ) {A : List ℕ} (hs : A.SortedGE) (hget : ∀ a : Fin A.length, A.get a = shortHookCount κ k a.val) (hw : ∀ a : Fin A.length, A.get a < k) {a : Fin A.length} (ha : a ∈ weakRows κ k A) (b : Fin A.length) (hb : b < a) : A.get a < A.get b

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.first_of_mem_weakRows`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.mem_weakRows_iff`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.pieri_of_polynomial`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.raisingPolynomialRows_set_increase`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.rows_liftReduced_get_lt`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.rows_mem_pos_le`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.rows_rawColumnTarget_set`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.rows_rawColumnTarget_zero`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.sourcePolynomial_oneBoxPieri_iff_signedSum`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.sum_incrementedRows_eq_sum_weakRows`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.weakCoverTargets`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriRows.weakRows`
- Dependency: [D5/S3/Combinatorics/Partitions/KPlancherel/CoverColumns](CoverColumns.md)
