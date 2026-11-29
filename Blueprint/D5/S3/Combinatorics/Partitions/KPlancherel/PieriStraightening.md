# PieriStraightening

## Abstract

Adjacent equal rows cancel by a transposition after isolating the asymmetric boundary roots. Iterating the transfer restores the earlier erasures and tracks the surviving endpoint.

Adjacent equal rows cancel by a transposition after isolating the asymmetric boundary roots. Iterating the transfer restores the earlier erasures and tracks the surviving endpoint.

**Definition 1.1 (finiteRootProduct).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.finiteRootProduct`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.finiteRootProduct` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def finiteRootProduct {R ι : Type*} [CommRing R] [DecidableEq ι] (E : Finset (ι × ι)) : AddMonoidAlgebra R (ι → ℤ)

**Definition 1.2 (evalFiniteRoots).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.evalFiniteRoots`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.evalFiniteRoots` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def evalFiniteRoots {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (f : ℤ → R) (E : Finset (ι × ι)) (v : ι → ℤ) : R

**Theorem 1.3 (evalFiniteRoots_erase).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.evalFiniteRoots_erase`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.evalFiniteRoots_erase` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem evalFiniteRoots_erase {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (f : ℤ → R) {E : Finset (ι × ι)} {p : ι × ι} (hp : p ∈ E) (v : ι → ℤ) : evalFiniteRoots f E v = evalFiniteRoots f (E.erase p) v - evalFiniteRoots f (E.erase p) (v + (Pi.single p.1 1 - Pi.single p.2 1))

**Theorem 1.4 (evalFiniteRoots_twin).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.evalFiniteRoots_twin`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.evalFiniteRoots_twin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem evalFiniteRoots_twin {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (f : ℤ → R) (E : Finset (ι × ι)) (a b : ι) (hab : a ≠ b) (hp : (a, b) ∈ E) (hs : let s := Equiv.swap a b (E.erase (a, b)).map (Equiv.prodCongr s s).toEmbedding = E.erase (a, b)) (v : ι → ℤ) : let x : ι → ℤ := Pi.single a 1 - Pi.single b 1 evalFiniteRoots f E (v ∘ Equiv.swap a b - x) = -evalFiniteRoots f E v

**Theorem 1.5 (evalFiniteRoots_twin_zero).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.evalFiniteRoots_twin_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.evalFiniteRoots_twin_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem evalFiniteRoots_twin_zero {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (f : ℤ → R) (E : Finset (ι × ι)) (a b : ι) (hab : a ≠ b) (hp : (a, b) ∈ E) (hs : let s := Equiv.swap a b (E.erase (a, b)).map (Equiv.prodCongr s s).toEmbedding = E.erase (a, b)) (v : ι → ℤ) (hv : v a + 1 = v b) : evalFiniteRoots f E v = 0

**Definition 1.6 (incrementedRowRoots).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.incrementedRowRoots`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.incrementedRowRoots` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def incrementedRowRoots (k : ℕ) (A : List ℕ) (b : Fin A.length) : Finset (Fin A.length × Fin A.length)

**Definition 1.7 (boundaryInto).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.boundaryInto`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.boundaryInto` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def boundaryInto (k : ℕ) (A : List ℕ) (a : Fin A.length) : Finset (Fin A.length × Fin A.length)

**Definition 1.8 (integerRows).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.integerRows`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.integerRows` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def integerRows (A : List ℕ) (a : Fin A.length) : ℤ

**Definition 1.9 (raisingBoundary).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.raisingBoundary`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.raisingBoundary` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def raisingBoundary (k : ℕ) (A : List ℕ) (b : Fin A.length) : ℕ

**Definition 1.10 (AdjacentRowSuffix).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.AdjacentRowSuffix`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.AdjacentRowSuffix` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

inductive AdjacentRowSuffix (k : ℕ) (A : List ℕ) : Fin A.length → Fin A.length → Prop | terminal (a b) (hab : b.val = a.val + 1) (heq : A.get a = A.get b) (h : A.length ≤ raisingBoundary k A b) : AdjacentRowSuffix k A a b | step (a b c d) (hab : b.val = a.val + 1) (heq : A.get a = A.get b) (hc : c.val = raisingBoundary k A b) (h : AdjacentRowSuffix k A c d) : AdjacentRowSuffix k A a b

**Theorem 1.11 (evalFiniteRoots_incremented_of_adjacentRowSuffix).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.evalFiniteRoots_incremented_of_adjacentRowSuffix`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.evalFiniteRoots_incremented_of_adjacentRowSuffix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem evalFiniteRoots_incremented_of_adjacentRowSuffix {R : Type*} [CommRing R] (f : ℤ → R) {k : ℕ} {A : List ℕ} (hs : A.SortedGE) (hw : ∀ b : Fin A.length, A.get b < k) {a b : Fin A.length} (h : AdjacentRowSuffix k A a b) : let Y := fun c => evalFiniteRoots f (incrementedRowRoots k A c) (integerRows A + Pi.single c 1) (boundaryInto k A a = ∅ → Y b = 0) ∧ ∀ p ∈ boundaryInto k A a, Y b = Y p.1

**Theorem 1.12 (raisingPolynomialRows_append_one_eq_incrementedRowRoots).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.raisingPolynomialRows_append_one_eq_incrementedRowRoots`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.raisingPolynomialRows_append_one_eq_incrementedRowRoots` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem raisingPolynomialRows_append_one_eq_incrementedRowRoots (k : ℕ) (A : List ℕ) : MvPolynomial.hsymm σ ℚ 1 * raisingPolynomialRows σ k A = raisingPolynomialRows σ k (A ++ [1]) + ∑ a ∈ incomingRows k A 0, evalFiniteRoots (completeAt σ) (incrementedRowRoots k A a) (integerRows A + Pi.single a 1)

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.AdjacentRowSuffix`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.boundaryInto`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.evalFiniteRoots`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.evalFiniteRoots_erase`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.evalFiniteRoots_incremented_of_adjacentRowSuffix`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.evalFiniteRoots_twin`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.evalFiniteRoots_twin_zero`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.finiteRootProduct`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.incrementedRowRoots`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.integerRows`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.raisingBoundary`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/PieriStraightening.raisingPolynomialRows_append_one_eq_incrementedRowRoots`
- Dependency: [D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial](SourcePolynomial.md)
