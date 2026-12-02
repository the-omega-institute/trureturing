# SquarefreeValues

## Abstract

A squarefree exponent splits over disjoint sets in a product. Grouping factors by size gives the multinomial coefficient and hence multiplicativity after factorial normalization.

A squarefree exponent splits over disjoint sets in a product. Grouping factors by size gives the multinomial coefficient and hence multiplicativity after factorial normalization.

**Definition 1.1 (squarefree).**

Lean statement: `D5/S3/Combinatorics/Partitions/SquarefreeValues.squarefree`

*Formalization.* `D5/S3/Combinatorics/Partitions/SquarefreeValues.squarefree` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def squarefree (S : Finset σ) : σ →₀ ℕ

**Definition 1.2 (HasValue).**

Lean statement: `D5/S3/Combinatorics/Partitions/SquarefreeValues.HasValue`

*Formalization.* `D5/S3/Combinatorics/Partitions/SquarefreeValues.HasValue` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def HasValue (p : MvPolynomial σ ℚ) (d : ℕ) (c : ℚ) : Prop

**Theorem 1.3 (one).**

Lean statement: `D5/S3/Combinatorics/Partitions/SquarefreeValues.one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/SquarefreeValues.one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem HasValue.one : HasValue (1 : MvPolynomial σ ℚ) 0 1

**Theorem 1.4 (mul).**

Lean statement: `D5/S3/Combinatorics/Partitions/SquarefreeValues.mul`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/SquarefreeValues.mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem HasValue.mul {p q : MvPolynomial σ ℚ} {a b : ℕ} {x y : ℚ} (hp : HasValue p a x) (hq : HasValue q b y) : HasValue (p * q) (a+b) (x*y)

**Theorem 1.5 (prod).**

Lean statement: `D5/S3/Combinatorics/Partitions/SquarefreeValues.prod`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/SquarefreeValues.prod` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem HasValue.prod {ι : Type*} (I : Finset ι) (p : ι → MvPolynomial σ ℚ) (d : ι → ℕ) (c : ι → ℚ) (h : ∀ i, HasValue (p i) (d i) (c i)) : HasValue (∏ i ∈ I, p i) (∑ i ∈ I, d i) (∏ i ∈ I, c i)

**Theorem 1.6 (hasValue_hsymm).**

Lean statement: `D5/S3/Combinatorics/Partitions/SquarefreeValues.hasValue_hsymm`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/SquarefreeValues.hasValue_hsymm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem hasValue_hsymm [Fintype σ] (n : ℕ) : HasValue (MvPolynomial.hsymm σ ℚ n) n ((n.factorial : ℚ)⁻¹)

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/SquarefreeValues.HasValue`
- Truth anchor: `D5/S3/Combinatorics/Partitions/SquarefreeValues.hasValue_hsymm`
- Truth anchor: `D5/S3/Combinatorics/Partitions/SquarefreeValues.mul`
- Truth anchor: `D5/S3/Combinatorics/Partitions/SquarefreeValues.one`
- Truth anchor: `D5/S3/Combinatorics/Partitions/SquarefreeValues.prod`
- Truth anchor: `D5/S3/Combinatorics/Partitions/SquarefreeValues.squarefree`
