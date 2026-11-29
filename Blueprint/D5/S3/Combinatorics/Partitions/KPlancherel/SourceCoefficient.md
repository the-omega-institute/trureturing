# SourceCoefficient

## Abstract

The signed raising product is indexed by pairs i<j with j+λᵢ≤i+k in zero-based coordinates. Selecting a pair raises row i and lowers row j. Each signed term evaluates the shifted rows by reciprocal factorial, with zero at negative indices.

The signed raising product is indexed by pairs i<j with j+λᵢ≤i+k in zero-based coordinates. Selecting a pair raises row i and lowers row j. Each signed term evaluates the shifted rows by reciprocal factorial, with zero at negative indices.

**Definition 1.1 (rows).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourceCoefficient.rows`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/SourceCoefficient.rows` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def rows (m : Multiplicities k) : List ℕ

**Definition 1.2 (raisingPairs).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourceCoefficient.raisingPairs`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/SourceCoefficient.raisingPairs` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def raisingPairs (k : ℕ) (parts : List ℕ) : Finset (Fin parts.length × Fin parts.length)

**Definition 1.3 (reciprocalFactorial).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourceCoefficient.reciprocalFactorial`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/SourceCoefficient.reciprocalFactorial` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

abbrev reciprocalFactorial

**Definition 1.4 (sourceCoefficient).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourceCoefficient.sourceCoefficient`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/SourceCoefficient.sourceCoefficient` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def sourceCoefficient (m : Multiplicities k) : ℚ

**Theorem 1.5 (rows_rectangle).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourceCoefficient.rows_rectangle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/SourceCoefficient.rows_rectangle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem rows_rectangle {k : ℕ} (i : Fin k) : rows (rectangle i) = List.replicate (k - i.val) (i.val + 1)

**Theorem 1.6 (rectangle_raising_sum_eq_det).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourceCoefficient.rectangle_raising_sum_eq_det`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/SourceCoefficient.rectangle_raising_sum_eq_det` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem rectangle_raising_sum_eq_det {R : Type*} [CommRing R] (i : Fin k) (f : ℤ → R) : (∑ U ∈ (raisingPairs k (rows (rectangle i))).powerset, (-1 : R) ^ U.card * ∏ a : Fin (rows (rectangle i)).length, f (((rows (rectangle i)).get a : ℤ) + ((U.filter fun p => p.1 = a).card : ℤ) - ((U.filter fun p => p.2 = a).card : ℤ))) = (Matrix.of fun a b : Fin (k - i.val) => f ((i.val : ℤ) + 1 + a.val - b.val)).det

**Theorem 1.7 (sourceCoefficient_rectangle_pos).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/SourceCoefficient.sourceCoefficient_rectangle_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/SourceCoefficient.sourceCoefficient_rectangle_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem sourceCoefficient_rectangle_pos (i : Fin k) : 0 < sourceCoefficient (rectangle i)

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourceCoefficient.raisingPairs`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourceCoefficient.reciprocalFactorial`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourceCoefficient.rectangle_raising_sum_eq_det`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourceCoefficient.rows`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourceCoefficient.rows_rectangle`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourceCoefficient.sourceCoefficient`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/SourceCoefficient.sourceCoefficient_rectangle_pos`
- Dependency: [D5/S3/Combinatorics/Partitions/KPlancherel/ReducedCycle](ReducedCycle.md)
- Dependency: [D5/S3/Combinatorics/Partitions/RaisingOperatorDeterminant](../RaisingOperatorDeterminant.md)
