# ScalarLowering

## Abstract

Moving a constant-width block up one row interval preserves the signed value after the corresponding adjacent transfers.

Moving a constant-width block up one row interval preserves the signed value after the corresponding adjacent transfers.

**Theorem 1.1 (weightRoots_lower).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.weightRoots_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.weightRoots_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem weightRoots_lower {n : ℕ} (v : Fin n → ℤ) (i : Fin n) (hi : v i ≤ k) (d : Fin n) (hd : (d.val : ℤ) = i.val + (k : ℤ) + 1 - v i) : (i, d) ∈ weightRoots k (v - Pi.single i 1) ∧ (weightRoots k (v - Pi.single i 1)).erase (i, d) = weightRoots k v

**Theorem 1.2 (weightRoots_lower_of_outside).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.weightRoots_lower_of_outside`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.weightRoots_lower_of_outside` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem weightRoots_lower_of_outside {n : ℕ} (v : Fin n → ℤ) (i : Fin n) (hd : (n : ℤ) ≤ i.val + (k : ℤ) + 1 - v i) : weightRoots k (v - Pi.single i 1) = weightRoots k v

**Definition 1.3 (transferInterval).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.transferInterval`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.transferInterval` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def transferInterval {n : ℕ} (v : Fin n → ℤ) (c b t : ℕ) (i : Fin n) : ℤ

**Theorem 1.4 (sum_transferInterval).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.sum_transferInterval`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.sum_transferInterval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem sum_transferInterval {n : ℕ} (v : Fin n → ℤ) (c b : Fin n) (h : ℕ) (hc : c.val + h ≤ n) (hb : b.val + h ≤ n) : ∑ i, transferInterval v c.val b.val h i = ∑ i, v i

**Theorem 1.5 (boundedWeight_add_interval).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.boundedWeight_add_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.boundedWeight_add_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem boundedWeight_add_interval {n : ℕ} {v : Fin n → ℤ} (hv : boundedWeight k v) (c : Fin n) (h : ℕ) (hk : v c < k) (hstart : ∀ i, i < c → v c < v i) : boundedWeight k (fun i => v i + if c.val ≤ i.val ∧ i.val < c.val + h then 1 else 0)

**Theorem 1.6 (boundedWeight_sub_interval).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.boundedWeight_sub_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.boundedWeight_sub_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem boundedWeight_sub_interval {n : ℕ} {v : Fin n → ℤ} (hv : boundedWeight k v) (z : Fin n) (h : ℕ) (hpos : ∀ i : Fin n, z.val ≤ i.val → i.val < z.val + h → 0 < v i) (hend : ∀ i j : Fin n, z.val ≤ i.val → i.val < z.val + h → z.val + h ≤ j.val → v j < v i) : boundedWeight k (fun i => v i - if z.val ≤ i.val ∧ i.val < z.val + h then 1 else 0)

**Theorem 1.7 (coverWeight_values).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.coverWeight_values`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.coverWeight_values` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem coverWeight_values {n : ℕ} (v : Fin n → ℤ) (z b c : Fin n) (hb : b.val = z.val + 1) (h : ℕ) : transferInterval (v - Pi.single z 1) c.val b.val h = fun i => v i + (if c.val ≤ i.val ∧ i.val < c.val + h then 1 else 0) - (if z.val ≤ i.val ∧ i.val < z.val + (h + 1) then 1 else 0)

**Theorem 1.8 (coverWeight_bounded).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.coverWeight_bounded`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.coverWeight_bounded` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem coverWeight_bounded {n : ℕ} {v : Fin n → ℤ} (hv : boundedWeight k v) (z b c : Fin n) (hb : b.val = z.val + 1) (h : ℕ) (hsep : c.val + h ≤ z.val) (hc : v c < k) (hstart : ∀ i, i < c → v c < v i) (hpos : ∀ i : Fin n, z.val ≤ i.val → i.val < z.val + (h + 1) → 0 < v i) (hend : ∀ i j : Fin n, z.val ≤ i.val → i.val < z.val + (h + 1) → z.val + (h + 1) ≤ j.val → v j < v i) : boundedWeight k (transferInterval (v - Pi.single z 1) c.val b.val h)

**Theorem 1.9 (transferInterval_self).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.transferInterval_self`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.transferInterval_self` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem transferInterval_self {n : ℕ} (v : Fin n → ℤ) (b h : ℕ) : transferInterval v b b h = v

**Theorem 1.10 (weightValue_cover_step).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.weightValue_cover_step`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.weightValue_cover_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem weightValue_cover_step {n : ℕ} {v : Fin n → ℤ} (hv : boundedWeight k v) (z b a s c : Fin n) (h : ℕ) (hb : b.val = z.val + 1) (hs : s.val = a.val + 1) (hsep : c.val + h < s.val) (hsize : s.val + h ≤ n) (hlower : s = b ∨ s.val + h ≤ z.val) (heq : v a = v s) (hsbound : s ≠ b → v s < k) (hleft : ∀ i : Fin n, c.val ≤ i.val → i.val < c.val + h → v i = v c) (hright : ∀ i : Fin n, s.val ≤ i.val → i.val < s.val + h → v i = v s) (hcut : (s.val : ℤ) + v c = c.val + (k : ℤ) + 1) : weightValue k (transferInterval (v - Pi.single z 1) s.val b.val h) = weightValue k (transferInterval (v - Pi.single z 1) c.val b.val h)

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.boundedWeight_add_interval`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.boundedWeight_sub_interval`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.coverWeight_bounded`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.coverWeight_values`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.sum_transferInterval`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.transferInterval`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.transferInterval_self`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.weightRoots_lower`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.weightRoots_lower_of_outside`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering.weightValue_cover_step`
- Dependency: [D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots](ScalarRoots.md)
