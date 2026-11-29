# ScalarRoots

## Abstract

Twin and shifted-mirror cancellation isolate the boundary-root terms. The reciprocal-factorial lowering identity expands the degree times a scalar value as a sum of fixed-root lowerings.

Twin and shifted-mirror cancellation isolate the boundary-root terms. The reciprocal-factorial lowering identity expands the degree times a scalar value as a sum of fixed-root lowerings.

**Definition 1.1 (boundedWeight).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.boundedWeight`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.boundedWeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def boundedWeight {n : ℕ} (k : ℕ) (v : Fin n → ℤ) : Prop

**Definition 1.2 (weightRoots).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.weightRoots`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.weightRoots` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def weightRoots {n : ℕ} (k : ℕ) (v : Fin n → ℤ) : Finset (Fin n × Fin n)

**Definition 1.3 (weightValue).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.weightValue`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.weightValue` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def weightValue {n : ℕ} (k : ℕ) (v : Fin n → ℤ) : ℚ

**Definition 1.4 (weightBoundary).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.weightBoundary`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.weightBoundary` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def weightBoundary {n : ℕ} (k : ℕ) (v : Fin n → ℤ) (a b : Fin n) : Finset (Fin n × Fin n)

**Theorem 1.5 (weightRoots_twin_sdiff).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.weightRoots_twin_sdiff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.weightRoots_twin_sdiff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem weightRoots_twin_sdiff {n : ℕ} (v : Fin n → ℤ) {a b : Fin n} (hab : b.val = a.val + 1) (hv : v a + 1 = v b) (hb : v b ≤ k) : RootTwin (weightRoots k v \ weightBoundary k v a b) (a, b)

**Theorem 1.6 (weightValue_transfer_to_boundary).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.weightValue_transfer_to_boundary`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.weightValue_transfer_to_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem weightValue_transfer_to_boundary {n : ℕ} (v : Fin n → ℤ) {a b c : Fin n} (hab : b.val = a.val + 1) (hv : v a + 1 = v b) (hb : v b ≤ k) (hS : weightBoundary k v a b = {(c, a)}) : evalFiniteRoots reciprocalFactorial (weightRoots k v) v = evalFiniteRoots reciprocalFactorial ((weightRoots k v).erase (c, a)) (v + (Pi.single c 1 - Pi.single b 1))

**Definition 1.7 (MirrorColumns).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.MirrorColumns`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.MirrorColumns` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def MirrorColumns {n : ℕ} (cutoff : Fin n → ℤ) : List (Fin n × Fin n) → Prop | [] => False | [p] => ∀ i, i < p.1 → cutoff i ≠ p.2.val | p :: q :: qs => cutoff q.1 = p.1.val ∧ cutoff q.2 = p.2.val ∧ (∀ i, i < p.1 → cutoff i = p.2.val → i = q.2) ∧ MirrorColumns cutoff (q :: qs)

**Theorem 1.8 (weightValue_zero_of_mirror_columns).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.weightValue_zero_of_mirror_columns`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.weightValue_zero_of_mirror_columns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem weightValue_zero_of_mirror_columns {n : ℕ} (v : Fin n → ℤ) (p : Fin n × Fin n) (ps : List (Fin n × Fin n)) (ho : (p :: ps).Pairwise (fun p q => q.2 < p.1)) (hadj : ∀ q ∈ p :: ps, q.2.val = q.1.val + 1) (hdefect : v p.1 + 1 = v p.2) (hbound : v p.2 ≤ k) (hequal : ∀ q ∈ ps, v q.1 = v q.2) (hm : MirrorColumns (fun i => (i.val : ℤ) + k + 1 - v i) (p :: ps)) : weightValue k v = 0

**Definition 1.9 (ExitColumns).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.ExitColumns`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.ExitColumns` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def ExitColumns {n : ℕ} (cutoff : Fin n → ℤ) (r : Fin n) : List (Fin n × Fin n) → Prop | [] => False | [p] => r < p.1 ∧ cutoff r = p.2.val ∧ ∀ i, i.val + 1 = r.val → cutoff i < p.1.val | p :: q :: qs => cutoff q.1 = p.1.val ∧ cutoff q.2 = p.2.val ∧ ExitColumns cutoff r (q :: qs)

**Theorem 1.10 (cutoff_mirror_or_exit).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.cutoff_mirror_or_exit`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.cutoff_mirror_or_exit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem cutoff_mirror_or_exit {n : ℕ} (cutoff : Fin n → ℤ) (p : Fin n × Fin n) (hadj : p.2.val = p.1.val + 1) (hstrict : StrictMonoOn cutoff {i | i < p.1}) : ∃ ps : List (Fin n × Fin n), (p :: ps).Pairwise (fun p q => q.2 < p.1) ∧ (∀ q ∈ p :: ps, q.2.val = q.1.val + 1) ∧ (MirrorColumns cutoff (p :: ps) ∨ ∃ r, ExitColumns cutoff r (p :: ps))

**Theorem 1.11 (evalFiniteRoots_powerset).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.evalFiniteRoots_powerset`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.evalFiniteRoots_powerset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem evalFiniteRoots_powerset {R : Type*} [CommRing R] {n : ℕ} (f : ℤ → R) (E : Finset (Fin n × Fin n)) (v : Fin n → ℤ) : evalFiniteRoots f E v = ∑ U ∈ E.powerset, (-1 : R) ^ U.card * ∏ i, f (v i + (((U.filter fun p => p.1 = i).card : ℤ) - (U.filter fun p => p.2 = i).card))

**Theorem 1.12 (weightValue_integerRows).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.weightValue_integerRows`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.weightValue_integerRows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem weightValue_integerRows (m : Multiplicities k) : weightValue k (integerRows (rows m)) = sourceCoefficient m

**Theorem 1.13 (evalFiniteRoots_lower_sum).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.evalFiniteRoots_lower_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.evalFiniteRoots_lower_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem evalFiniteRoots_lower_sum {n : ℕ} (E : Finset (Fin n × Fin n)) (v : Fin n → ℤ) : ((∑ i, v i : ℤ) : ℚ) * evalFiniteRoots reciprocalFactorial E v = ∑ i, evalFiniteRoots reciprocalFactorial E (v - Pi.single i 1)

**Theorem 1.14 (RootTwin.eval_zero).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.eval_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.eval_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem RootTwin.eval_zero {R : Type*} [CommRing R] {n : ℕ} {E : Finset (Fin n × Fin n)} {p : Fin n × Fin n} (h : RootTwin E p) (f : ℤ → R) (v : Fin n → ℤ) (hv : v p.1 + 1 = v p.2) : evalFiniteRoots f E v = 0

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.ExitColumns`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.MirrorColumns`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.boundedWeight`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.cutoff_mirror_or_exit`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.evalFiniteRoots_lower_sum`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.evalFiniteRoots_powerset`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.eval_zero`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.weightBoundary`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.weightRoots`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.weightRoots_twin_sdiff`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.weightValue`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.weightValue_integerRows`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.weightValue_transfer_to_boundary`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots.weightValue_zero_of_mirror_columns`
- Dependency: [D5/S3/Combinatorics/Partitions/KPlancherel/ProjectedKernel](ProjectedKernel.md)
