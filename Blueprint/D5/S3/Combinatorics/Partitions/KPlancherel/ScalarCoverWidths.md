# ScalarCoverWidths

## Abstract

Maximizing the width of the transfer forces constant intervals and produces the terminal boundary conditions for the scalar straightening.

Maximizing the width of the transfer forces constant intervals and produces the terminal boundary conditions for the scalar straightening.

**Definition 1.1 (ConstantRows).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths.ConstantRows`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths.ConstantRows` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def ConstantRows {n : ℕ} (v : Fin n → ℤ) (a : Fin n) (h : ℕ) : Prop

**Theorem 1.2 (of_eq_before).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths.of_eq_before`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths.of_eq_before` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem ExitColumns.of_eq_before {n : ℕ} {C C' : Fin n → ℤ} (c : Fin n) (p : Fin n × Fin n) (ps : List (Fin n × Fin n)) (ho : (p :: ps).Pairwise (fun p q => q.2 < p.1)) (hadj : ∀ q ∈ p :: ps, q.2.val = q.1.val + 1) (he : ∀ i, i < p.1 → C' i = C i) (hx : ExitColumns C c (p :: ps)) : ExitColumns C' c (p :: ps)

**Theorem 1.3 (weightValue_eq_cover_on_exit).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths.weightValue_eq_cover_on_exit`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths.weightValue_eq_cover_on_exit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem weightValue_eq_cover_on_exit {n : ℕ} {v : Fin n → ℤ} (hv : boundedWeight k v) (z b c : Fin n) (ps : List (Fin n × Fin n)) (h : ℕ) (hb : b.val = z.val + 1) (heq : v z = v b) (hpos : 0 < h) (hfit : b.val + h ≤ n) (hbase : ConstantRows v b h) (ho : ((z, b) :: ps).Pairwise (fun p q => q.2 < p.1)) (ha : ∀ p ∈ (z, b) :: ps, p.2.val = p.1.val + 1) (hrows : ∀ p ∈ ps, p.2.val + h ≤ z.val ∧ ConstantRows v p.1 (h + 1)) (hsrc : c.val + h ≤ z.val) (hc : ConstantRows v c h) (hx : ExitColumns (fun i => (i.val : ℤ) + k + 1 - v i) c ((z, b) :: ps)) : (weightValue k (v - Pi.single z 1) = weightValue k (transferInterval (v - Pi.single z 1) c.val b.val h)) ∧ ∀ q ∈ (z, b) :: ps, c.val + h ≤ q.1.val

**Definition 1.4 (CoverWidth).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths.CoverWidth`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths.CoverWidth` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

structure CoverWidth {n : ℕ} (v : Fin n → ℤ) (z b c : Fin n) (ps : List (Fin n × Fin n)) (h : ℕ) : Prop

**Theorem 1.5 (source_raise).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths.source_raise`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths.source_raise` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem ExitColumns.source_raise {n : ℕ} {v : Fin n → ℤ} (hv : boundedWeight k v) (c : Fin n) (p : Fin n × Fin n) (ps : List (Fin n × Fin n)) (ha : ∀ q ∈ p :: ps, q.2.val = q.1.val + 1) (hx : ExitColumns (fun i => (i.val : ℤ) + k + 1 - v i) c (p :: ps)) : v c < k ∧ ∀ i, i < c → v c < v i

**Theorem 1.6 (max_coverWidth).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths.max_coverWidth`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths.max_coverWidth` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem max_coverWidth {n : ℕ} (v : Fin n → ℤ) (z b c : Fin n) (ps : List (Fin n × Fin n)) (ho : ((z, b) :: ps).Pairwise (fun p q => q.2 < p.1)) (ha : ∀ p ∈ (z, b) :: ps, p.2.val = p.1.val + 1) (hx : ExitColumns (fun i => (i.val : ℤ) + k + 1 - v i) c ((z, b) :: ps)) : ∃ h, CoverWidth v z b c ps h ∧ ¬ CoverWidth v z b c ps (h + 1)

**Theorem 1.7 (evalFiniteRoots_lower_nonnegative).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths.evalFiniteRoots_lower_nonnegative`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths.evalFiniteRoots_lower_nonnegative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem evalFiniteRoots_lower_nonnegative {n : ℕ} (v : Fin n → ℤ) (hw : ∀ i, v i ≤ k) (hs : ∀ i, 0 ≤ weightValue k (v - Pi.single i 1)) (i : Fin n) : weightValue k (v - Pi.single i 1) ≤ evalFiniteRoots reciprocalFactorial (weightRoots k v) (v - Pi.single i 1)

**Theorem 1.8 (evalFiniteRoots_zero_of_negative_suffix).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths.evalFiniteRoots_zero_of_negative_suffix`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths.evalFiniteRoots_zero_of_negative_suffix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem evalFiniteRoots_zero_of_negative_suffix {n : ℕ} {E : Finset (Fin n × Fin n)} (hE : ∀ p ∈ E, p.1 < p.2) (v : Fin n → ℤ) (i : Fin n) (hv : ∑ j ∈ (Finset.univ.filter fun j => i ≤ j), v j < 0) : evalFiniteRoots reciprocalFactorial E v = 0

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths.ConstantRows`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths.CoverWidth`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths.evalFiniteRoots_lower_nonnegative`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths.evalFiniteRoots_zero_of_negative_suffix`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths.max_coverWidth`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths.of_eq_before`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths.source_raise`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths.weightValue_eq_cover_on_exit`
- Dependency: [D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering](ScalarLowering.md)
