# RaisingOperatorDeterminant

## Abstract

The full triangular raising product evaluates to a Jacobi–Trudi determinant. Expressing the cross-root rows in a Newton basis factors their alternant.

The full triangular raising product evaluates to a Jacobi–Trudi determinant. Expressing the cross-root rows in a Newton basis factors their alternant.

**Definition 1.1 (reciprocalFactorial).**

Lean statement: `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.reciprocalFactorial`

*Formalization.* `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.reciprocalFactorial` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def reciprocalFactorial (z : ℤ) : ℚ

**Theorem 1.2 (reciprocalFactorial_det).**

Lean statement: `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.reciprocalFactorial_det`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.reciprocalFactorial_det` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem reciprocalFactorial_det (t w : ℕ) : (Matrix.of fun a b : Fin t => reciprocalFactorial ((w : ℤ) + a.val - b.val)).det = (∏ a : Fin t, ((w + a.val).factorial : ℚ)⁻¹) * (∏ a : Fin t, ∏ b ∈ Ioi a, ((b.val : ℚ) - a.val))

**Definition 1.3 (upperPairs).**

Lean statement: `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.upperPairs`

*Formalization.* `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.upperPairs` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def upperPairs (t : ℕ) : Finset (Fin t × Fin t)

**Theorem 1.4 (allPairs_rows_eq_det).**

Lean statement: `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.allPairs_rows_eq_det`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.allPairs_rows_eq_det` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem allPairs_rows_eq_det (f : ℤ → R) {t : ℕ} (row : Fin t → ℤ) : (∑ U ∈ (upperPairs t).powerset, (-1 : R) ^ U.card * ∏ a : Fin t, f (row a + ((U.filter fun p => p.1 = a).card : ℤ) - ((U.filter fun p => p.2 = a).card : ℤ))) = (Matrix.of fun a b : Fin t => f (row a + b.val - a.val)).det

**Theorem 1.5 (allPairs_eq_det).**

Lean statement: `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.allPairs_eq_det`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.allPairs_eq_det` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem allPairs_eq_det (f : ℤ → R) (t w : ℕ) : (∑ U ∈ (upperPairs t).powerset, (-1 : R) ^ U.card * ∏ a : Fin t, f ((w : ℤ) + ((U.filter fun p => p.1 = a).card : ℤ) - ((U.filter fun p => p.2 = a).card : ℤ))) = (Matrix.of fun a b : Fin t => f ((w : ℤ) + a.val - b.val)).det

**Definition 1.6 (newtonRow).**

Lean statement: `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.newtonRow`

*Formalization.* `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.newtonRow` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def newtonRow (y : ℕ → R) (a : ℕ) : R[X]

**Theorem 1.7 (det_apply_newtonRows).**

Lean statement: `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.det_apply_newtonRows`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.det_apply_newtonRows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem det_apply_newtonRows {n : ℕ} (y : ℕ → R) (q : Fin n → R[X]) (h : ∀ a : Fin n, (q a).degree < ((n - a.val : ℕ) : WithBot ℕ)) (φ : R[X] →ₗ[R] (Fin n → R)) : (Matrix.of fun a => φ (newtonRow y a.val * q a)).det = (∏ a : Fin n, (q a).eval (y a.val)) * (Matrix.of fun a : Fin n => φ (X ^ a.val)).det

**Theorem 1.8 (det_crossRaisingRows).**

Lean statement: `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.det_crossRaisingRows`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.det_crossRaisingRows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem det_crossRaisingRows {ι : Type*} {n : ℕ} (s : Fin n → Finset ι) (x : ι → R) (y : ℕ → R) (h : ∀ a, (s a).card < n - a.val) (f : ℤ → R) (w : ℤ) : (Matrix.of fun a b : Fin n => ∑ I ∈ (s a).powerset, ∑ O ∈ (range a.val).powerset, ((-1 : R) ^ (I.card + O.card) * (∏ u ∈ I, x u) * (∏ j ∈ O, y j)) * f (w + b.val - ((a.val : ℤ) + I.card - O.card))).det = (∏ a : Fin n, ∏ u ∈ s a, (1 - x u * y a.val)) * (Matrix.of fun a b : Fin n => f (w + b.val - a.val)).det

**Theorem 1.9 (sum_det_crossRaisingRows).**

Lean statement: `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.sum_det_crossRaisingRows`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.sum_det_crossRaisingRows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem sum_det_crossRaisingRows {ι : Type*} {n : ℕ} (s : Fin n → Finset ι) (x : ι → R) (y : ℕ → R) (h : ∀ a, (s a).card < n - a.val) (f : ℤ → R) (w : ℤ) : (∑ C ∈ Fintype.piFinset (fun a : Fin n => (s a).powerset ×ˢ (range a.val).powerset), (∏ a : Fin n, ((-1 : R) ^ ((C a).1.card + (C a).2.card) * (∏ u ∈ (C a).1, x u) * (∏ j ∈ (C a).2, y j))) * (Matrix.of fun a b : Fin n => f (w + b.val - ((a.val : ℤ) + (C a).1.card - (C a).2.card))).det) = (∏ a : Fin n, ∏ u ∈ s a, (1 - x u * y a.val)) * (Matrix.of fun a b : Fin n => f (w + b.val - a.val)).det

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.allPairs_eq_det`
- Truth anchor: `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.allPairs_rows_eq_det`
- Truth anchor: `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.det_apply_newtonRows`
- Truth anchor: `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.det_crossRaisingRows`
- Truth anchor: `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.newtonRow`
- Truth anchor: `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.reciprocalFactorial`
- Truth anchor: `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.reciprocalFactorial_det`
- Truth anchor: `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.sum_det_crossRaisingRows`
- Truth anchor: `D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant.upperPairs`
