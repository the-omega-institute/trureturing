# ReducedCycle

## Abstract

The reduced multiplicities encode a cyclic permutation by successive insertions. Labelled adjacent exchanges have reversal symmetry and their directed paths connect all reduced states.

The reduced multiplicities encode a cyclic permutation by successive insertions. Labelled adjacent exchanges have reversal symmetry and their directed paths connect all reduced states.

**Definition 1.1 (Multiplicities).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.Multiplicities`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.Multiplicities` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

abbrev Multiplicities (k : ℕ)

**Definition 1.2 (Reduced).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.Reduced`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.Reduced` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

abbrev Reduced (k : ℕ) := (i : Fin k) → Fin (k - i.val)

**Definition 1.3 (liftReduced).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.liftReduced`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.liftReduced` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def liftReduced {k : ℕ} (m : Reduced k) : Multiplicities k

**Definition 1.4 (degree).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.degree`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.degree` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def degree {k : ℕ} (m : Multiplicities k) : ℕ

**Definition 1.5 (rectangle).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.rectangle`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.rectangle` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def rectangle {k : ℕ} (i : Fin k) : Multiplicities k

**Definition 1.6 (reduce).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.reduce`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.reduce` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def reduce {k : ℕ} (m : Multiplicities k) : Reduced k

**Definition 1.7 (complement).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.complement`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.complement` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def complement {k : ℕ} (m : Reduced k) : Reduced k

**Theorem 1.8 (complement_value).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.complement_value`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.complement_value` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem complement_value {k : ℕ} (m : Reduced k) (i : Fin k) : (complement m i).val = k - i.val - 1 - (m i).val

**Theorem 1.9 (complement_involutive).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.complement_involutive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.complement_involutive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem complement_involutive {k : ℕ} : Function.Involutive (complement (k := k))

**Definition 1.10 (exchange).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.exchange`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.exchange` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def exchange (s : Equiv.Perm L) (i j : L) : Equiv.Perm L

**Definition 1.11 (LabelledMove).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.LabelledMove`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.LabelledMove` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def LabelledMove (s t : Equiv.Perm L) (i j : L) : Prop

**Theorem 1.12 (labelledMove_reverse_iff).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.labelledMove_reverse_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.labelledMove_reverse_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem labelledMove_reverse_iff (s t : Equiv.Perm L) (i j : L) : LabelledMove s t i j ↔ LabelledMove t.symm s.symm i j

**Definition 1.13 (labelledKernel).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.labelledKernel`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.labelledKernel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def labelledKernel (weight : L → L → F) (s t : Equiv.Perm L) : F

**Theorem 1.14 (labelledKernel_reverse).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.labelledKernel_reverse`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.labelledKernel_reverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem labelledKernel_reverse (weight : L → L → F) (s t : Equiv.Perm L) : labelledKernel weight s t = labelledKernel weight t.symm s.symm

**Definition 1.15 (cycleWord).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.cycleWord`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.cycleWord` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def cycleWord : (k : ℕ) → Reduced k → List (Fin (k + 1)) | 0, _ => [0] | k + 1, m => let larger := (cycleWord k (tailReduced m)).map Fin.succ 0 :: larger.rotate (k + 1 - (m 0).val)

**Theorem 1.16 (cycleWord_length).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.cycleWord_length`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.cycleWord_length` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem cycleWord_length (k : ℕ) (m : Reduced k) : (cycleWord k m).length = k + 1

**Theorem 1.17 (cycleWord_nodup).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.cycleWord_nodup`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.cycleWord_nodup` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem cycleWord_nodup (k : ℕ) (m : Reduced k) : (cycleWord k m).Nodup

**Definition 1.18 (reducedCycle).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.reducedCycle`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.reducedCycle` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def reducedCycle {k : ℕ} (m : Reduced k) : Equiv.Perm (Fin (k + 1))

**Theorem 1.19 (reducedCycle_isCycleOn).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.reducedCycle_isCycleOn`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.reducedCycle_isCycleOn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem reducedCycle_isCycleOn {k : ℕ} (m : Reduced k) : (reducedCycle m).IsCycleOn Set.univ

**Theorem 1.20 (reducedCycle_complement).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.reducedCycle_complement`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.reducedCycle_complement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem reducedCycle_complement {k : ℕ} (m : Reduced k) : reducedCycle (complement m) = (reducedCycle m).symm

**Theorem 1.21 (cycleWord_represents).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.cycleWord_represents`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.cycleWord_represents` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem cycleWord_represents (k : ℕ) (l : List (Fin (k + 1))) (hd : l.Nodup) (hm : ∀ i, i ∈ l) : ∃ m : Reduced k, cycleWord k m ~r l

**Theorem 1.22 (reducedCycle_injective).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.reducedCycle_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.reducedCycle_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem reducedCycle_injective {k : ℕ} : Function.Injective (@reducedCycle k)

**Theorem 1.23 (labelledMove_connected).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.labelledMove_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.labelledMove_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem labelledMove_connected {k : ℕ} (m μ : Reduced k) : Relation.ReflTransGen (fun a b => ∃ i j, LabelledMove (reducedCycle a) (reducedCycle b) i j) m μ

**Theorem 1.24 (digit_max_iff_of_edge).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.digit_max_iff_of_edge`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.digit_max_iff_of_edge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem digit_max_iff_of_edge {k : ℕ} (m : Reduced k) (i : Fin k) (j : Fin (k + 1)) (hlt : i.castSucc < j) (edge : reducedCycle m j = i.castSucc) : (m i).val + 1 = k - i.val ↔ j.val = i.val + 1

**Theorem 1.25 (cycleWord_count_arc).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.cycleWord_count_arc`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.cycleWord_count_arc` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem cycleWord_count_arc (k : ℕ) (m : Reduced k) (i : Fin k) (p q : List (Fin (k + 1))) (h : cycleWord k m ~r (i.castSucc :: p ++ i.succ :: q)) : (p.countP fun x => decide (i.succ < x)) = (m i).val

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.LabelledMove`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.Multiplicities`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.Reduced`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.complement`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.complement_involutive`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.complement_value`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.cycleWord`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.cycleWord_count_arc`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.cycleWord_length`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.cycleWord_nodup`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.cycleWord_represents`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.degree`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.digit_max_iff_of_edge`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.exchange`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.labelledKernel`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.labelledKernel_reverse`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.labelledMove_connected`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.labelledMove_reverse_iff`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.liftReduced`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.rectangle`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.reduce`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.reducedCycle`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.reducedCycle_complement`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.reducedCycle_injective`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle.reducedCycle_isCycleOn`
