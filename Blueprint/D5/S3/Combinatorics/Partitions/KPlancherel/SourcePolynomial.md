# SourcePolynomial

## Abstract

The polynomial applies the signed raising set to complete homogeneous factors. Appending one row of length one separates the unchanged term from the terms with a single incoming root.

The polynomial applies the signed raising set to complete homogeneous factors. Appending one row of length one separates the unchanged term from the terms with a single incoming root.

**Definition 1.1 (shiftedRow).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.shiftedRow`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.shiftedRow` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def shiftedRow {l : List ℕ} (U : Finset (Fin l.length × Fin l.length)) (a : Fin l.length) : ℤ

**Theorem 1.2 (sum_shiftedRow).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.sum_shiftedRow`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.sum_shiftedRow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem sum_shiftedRow {l : List ℕ} (U : Finset (Fin l.length × Fin l.length)) : (∑ a, shiftedRow U a) = (l.sum : ℤ)

**Theorem 1.3 (rows_sum).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rows_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rows_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem rows_sum (m : Multiplicities k) : (rows m).sum = degree m

**Theorem 1.4 (rows_sortedGE).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rows_sortedGE`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rows_sortedGE` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem rows_sortedGE (m : Multiplicities k) : (rows m).SortedGE

**Theorem 1.5 (rows_split_at_width).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rows_split_at_width`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rows_split_at_width` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem rows_split_at_width (m : Multiplicities k) (w : ℕ) : let A := (rows m).filter fun p => decide (w ≤ p) let B := (rows m).filter fun p => decide (p < w) rows m = A ++ B

**Theorem 1.6 (rows_add_rectangle_split).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rows_add_rectangle_split`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rows_add_rectangle_split` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem rows_add_rectangle_split (m : Multiplicities k) (i : Fin k) : let w := i.val + 1 let A := (rows m).filter fun p => decide (w ≤ p) let B := (rows m).filter fun p => decide (p < w) rows (fun j => m j + rectangle i j) = A ++ List.replicate (k - i.val) w ++ B

**Definition 1.7 (leftRow).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.leftRow`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.leftRow` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def leftRow (A B : List ℕ) (u : Fin A.length) : Fin (A ++ B).length

**Definition 1.8 (rightRow).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rightRow`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rightRow` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def rightRow (A B : List ℕ) (u : Fin B.length) : Fin (A ++ B).length

**Theorem 1.9 (get_leftRow).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.get_leftRow`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.get_leftRow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

@[simp] theorem get_leftRow (A B : List ℕ) (u : Fin A.length) : (A ++ B).get (leftRow A B u) = A.get u

**Theorem 1.10 (get_rightRow).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.get_rightRow`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.get_rightRow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

@[simp] theorem get_rightRow (A B : List ℕ) (u : Fin B.length) : (A ++ B).get (rightRow A B u) = B.get u

**Theorem 1.11 (get_rectRow).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.get_rectRow`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.get_rectRow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

@[simp] theorem get_rectRow (t w : ℕ) (a : Fin (List.replicate t w).length) : (List.replicate t w).get a = w

**Definition 1.12 (crossThreshold).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.crossThreshold`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.crossThreshold` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def crossThreshold (k : ℕ) (A : List ℕ) (u : Fin A.length) : ℤ

**Theorem 1.13 (crossThreshold_strictMono).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.crossThreshold_strictMono`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.crossThreshold_strictMono` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem crossThreshold_strictMono (k : ℕ) {A : List ℕ} (hA : A.SortedGE) : StrictMono (crossThreshold k A)

**Theorem 1.14 (crossThreshold_le_height).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.crossThreshold_le_height`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.crossThreshold_le_height` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem crossThreshold_le_height (k w t : ℕ) {A : List ℕ} (hA : ∀ p ∈ A, w ≤ p) (ht : w + t = k + 1) (u : Fin A.length) : crossThreshold k A u ≤ (t : ℤ) - 1

**Definition 1.15 (incomingRows).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.incomingRows`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.incomingRows` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def incomingRows (k : ℕ) (A : List ℕ) (a : ℕ) : Finset (Fin A.length)

**Theorem 1.16 (card_incomingRows_lt).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.card_incomingRows_lt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.card_incomingRows_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem card_incomingRows_lt (k w t : ℕ) {A : List ℕ} (hs : A.SortedGE) (hA : ∀ p ∈ A, w ≤ p) (ht : w + t = k + 1) (a : Fin t) : (incomingRows k A a.val).card < t - a.val

**Theorem 1.17 (raisingPairs_append_cross).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.raisingPairs_append_cross`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.raisingPairs_append_cross` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem raisingPairs_append_cross (k : ℕ) (A B : List ℕ) (u : Fin A.length) (b : Fin B.length) : (leftRow A B u, rightRow A B b) ∈ raisingPairs k (A ++ B) ↔ (b.val : ℤ) < crossThreshold k A u

**Theorem 1.18 (raisingPairs_rectangle_edges).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.raisingPairs_rectangle_edges`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.raisingPairs_rectangle_edges` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem raisingPairs_rectangle_edges (k w t : ℕ) (A B : List ℕ) (ht : w + t = k + 1) (hA : ∀ p ∈ A, w ≤ p) : let C := List.replicate t w let u₀ := fun u : Fin A.length => leftRow (A ++ C) B (leftRow A C u) let a₀ := fun a : Fin C.length => leftRow (A ++ C) B (rightRow A C a) let b₀ := fun b : Fin B.length => rightRow (A ++ C) B b (∀ u a, (u₀ u, a₀ a) ∈ raisingPairs k (A ++ C ++ B) ↔ (a.val : ℤ) < crossThreshold k A u) ∧ (∀ a b, (a₀ a, b₀ b) ∈ raisingPairs k (A ++ C ++ B) ↔ b.val < a.val) ∧ (∀ u b, (u₀ u, b₀ b) ∉ raisingPairs k (A ++ C ++ B)) ∧ (∀ a a', (a₀ a, a₀ a') ∈ raisingPairs k (A ++ C ++ B) ↔ a < a')

**Definition 1.19 (completeAt).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.completeAt`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.completeAt` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def completeAt (z : ℤ) : MvPolynomial σ ℚ

**Theorem 1.20 (completeAt_hasValue).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.completeAt_hasValue`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.completeAt_hasValue` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem completeAt_hasValue (z : ℤ) : HasValue (completeAt σ z) z.toNat (reciprocalFactorial z)

**Definition 1.21 (raisingPolynomialRows).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.raisingPolynomialRows`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.raisingPolynomialRows` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def raisingPolynomialRows (k : ℕ) (l : List ℕ) : MvPolynomial σ ℚ

**Definition 1.22 (sourcePolynomial).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.sourcePolynomial`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.sourcePolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def sourcePolynomial (m : Multiplicities k) : MvPolynomial σ ℚ

**Definition 1.23 (rectangleSchur).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rectangleSchur`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rectangleSchur` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def rectangleSchur (i : Fin k) : MvPolynomial σ ℚ

**Theorem 1.24 (sourcePolynomial_rectangle).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.sourcePolynomial_rectangle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.sourcePolynomial_rectangle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem sourcePolynomial_rectangle (i : Fin k) : sourcePolynomial σ (rectangle i) = rectangleSchur σ i

**Definition 1.25 (rowEdge).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rowEdge`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rowEdge` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def rowEdge (k : ℕ) (l : List ℕ) (a b : Fin l.length) : Prop

**Theorem 1.26 (raisingPolynomialRows_eq_exteriorEval).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.raisingPolynomialRows_eq_exteriorEval`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.raisingPolynomialRows_eq_exteriorEval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem raisingPolynomialRows_eq_exteriorEval {α G : Type*} [Fintype α] [AddCommGroup G] (k : ℕ) (l : List ℕ) (d : α ≃ Fin l.length) (F : (Fin l.length → ℤ) →+ G) (v : α → G) (g : G → MvPolynomial σ ℚ) (hv : ∀ a, F (Pi.single (d a) 1) = v a) (hg : ∀ δ, g (F δ) = ∏ a : Fin l.length, completeAt σ ((l.get a : ℤ) + δ a)) : raisingPolynomialRows σ k l = exteriorEval g (rootFactors (fun a b => rowEdge k l (d a) (d b)) v)

**Definition 1.27 (appendRowEquiv).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.appendRowEquiv`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.appendRowEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def appendRowEquiv (A B : List ℕ) : Fin A.length ⊕ Fin B.length ≃ Fin (A ++ B).length

**Definition 1.28 (ExteriorRows).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.ExteriorRows`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.ExteriorRows` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

abbrev ExteriorRows (A B : List ℕ)

**Definition 1.29 (appendedWidth).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.appendedWidth`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.appendedWidth` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def appendedWidth (A B : List ℕ) : ExteriorRows A B → ℕ

**Definition 1.30 (rowShiftEval).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rowShiftEval`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rowShiftEval` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def rowShiftEval (A : List ℕ) (e : Fin A.length → ℤ) : MvPolynomial σ ℚ

**Definition 1.31 (rowRaisingProduct).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rowRaisingProduct`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rowRaisingProduct` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def rowRaisingProduct (k : ℕ) (A : List ℕ) : AddMonoidAlgebra (MvPolynomial σ ℚ) (Fin A.length → ℤ)

**Definition 1.32 (raisingPolynomialRowsShifted).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.raisingPolynomialRowsShifted`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.raisingPolynomialRowsShifted` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def raisingPolynomialRowsShifted (k : ℕ) (A : List ℕ) (e : Fin A.length → ℤ) : MvPolynomial σ ℚ

**Theorem 1.33 (raisingPolynomialRows_append_one).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.raisingPolynomialRows_append_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.raisingPolynomialRows_append_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem raisingPolynomialRows_append_one (k : ℕ) (A : List ℕ) : MvPolynomial.hsymm σ ℚ 1 * raisingPolynomialRows σ k A = raisingPolynomialRows σ k (A ++ [1]) + ∑ a ∈ incomingRows k A 0, raisingPolynomialRowsShifted σ k A (Pi.single a 1)

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.ExteriorRows`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.appendRowEquiv`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.appendedWidth`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.card_incomingRows_lt`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.completeAt`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.completeAt_hasValue`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.crossThreshold`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.crossThreshold_le_height`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.crossThreshold_strictMono`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.get_leftRow`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.get_rectRow`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.get_rightRow`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.incomingRows`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.leftRow`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.raisingPairs_append_cross`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.raisingPairs_rectangle_edges`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.raisingPolynomialRows`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.raisingPolynomialRowsShifted`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.raisingPolynomialRows_append_one`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.raisingPolynomialRows_eq_exteriorEval`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rectangleSchur`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rightRow`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rowEdge`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rowRaisingProduct`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rowShiftEval`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rows_add_rectangle_split`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rows_sortedGE`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rows_split_at_width`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.rows_sum`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.shiftedRow`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.sourcePolynomial`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.sourcePolynomial_rectangle`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial.sum_shiftedRow`
- Dependency: [D5/S3/Combinatorics/Partitions/KPlancherel/WeakCovers](WeakCovers.md)
- Dependency: [D5/S3/Combinatorics/Partitions/RaisingOperatorLaurent](../RaisingOperatorLaurent.md)
- Dependency: [D5/S3/Combinatorics/Partitions/SquarefreeValues](../SquarefreeValues.md)
