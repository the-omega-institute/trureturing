# Rational cosines and nonnegative weights

## Abstract

Rational cosines of pairwise differences yield a common sine scale and a normalized cosine polynomial vanishing on all nonzero marked differences.

**Definition 1.1 (Rational weights at finitely many frequencies).**

Lean statement: `D5/S3/Quantum/Dynamics/SongRealization/CosineWeights.CosWeights`

*Formalization.* `D5/S3/Quantum/Dynamics/SongRealization/CosineWeights.CosWeights` (`✓ std3`).

*Citation.* Xingkun Song (2026). *Perfect state transfer on mixed graphs: complete classes and transfer times*. DOI: [10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333). URL: <https://arxiv.org/abs/2610.08333v1>.

*Commentary.*

A weight family assigns a rational coefficient to each natural-number frequency and has finite support.

**Definition 1.2 (Evaluation at a real angle).**

Lean statement: `D5/S3/Quantum/Dynamics/SongRealization/CosineWeights.cosEval`

*Formalization.* `D5/S3/Quantum/Dynamics/SongRealization/CosineWeights.cosEval` (`✓ std3`).

*Citation.* Xingkun Song (2026). *Perfect state transfer on mixed graphs: complete classes and transfer times*. DOI: [10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333). URL: <https://arxiv.org/abs/2610.08333v1>.

*Commentary.*

At a fixed angle t, the rational-linear map sends a unit weight at frequency n to cos(nt).

**Theorem 1.3 (Evaluation as a finite cosine sum).**

Lean statement: `D5/S3/Quantum/Dynamics/SongRealization/CosineWeights.cosEval_eq_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/SongRealization/CosineWeights.cosEval_eq_sum` (`✓ std3`). ∎

*Citation.* Xingkun Song (2026). *Perfect state transfer on mixed graphs: complete classes and transfer times*. DOI: [10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333). URL: <https://arxiv.org/abs/2610.08333v1>.

*Commentary.*

The evaluation is the sum over the support of each coefficient, cast to the reals, multiplied by its cosine. The orbit construction uses this formula to evaluate its marked amplitudes.

**Theorem 1.4 (A common sine scale and a cosine polynomial).**

Lean statement: `D5/S3/Quantum/Dynamics/SongRealization/CosineWeights.songArithmeticAndWeights`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/SongRealization/CosineWeights.songArithmeticAndWeights` (`✓ std3`). ∎

*Citation.* Xingkun Song (2026). *Perfect state transfer on mixed graphs: complete classes and transfer times*. DOI: [10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333). URL: <https://arxiv.org/abs/2610.08333v1>.

*Commentary.*

Song’s proof of Theorem 1.1 in §5.3 shows that a nonzero marked sine gives a common sine scale. Its square is positive and rational, and the ratios of the remaining sines to it are rational by the cosine subtraction formula. When every marked sine vanishes, scale one suffices. Chebyshev identities give the corresponding rational data at every harmonic.

Use Song’s Lemma 5.1 and equation (5.2). For each distinct marked difference choose a harmonic with negative rational cosine. Its normalized cosine factor vanishes at that difference and has nonnegative rational coefficients. Start from (2 + cos t)/3. The product-to-sum identity realizes multiplication as a finite convolution indexed by the sum and absolute difference of frequencies. The coefficients at zero and one stay positive and the total mass is one, including when the marked set consists of zero alone.

The next module uses the rational harmonic data as entries of the exponential blocks and the zeros as the off-diagonal entries of the marked Gram matrix.

**Theorem 1.5 (Exact phase-one locus of the cosine polynomial).**

Lean statement: `D5/S3/Quantum/Dynamics/SongRealization/CosineWeights.cosEval_normalized_shift`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/SongRealization/CosineWeights.cosEval_normalized_shift` (`✓ std3`). ∎

*Citation.* Xingkun Song (2026). *Perfect state transfer on mixed graphs: complete classes and transfer times*. DOI: [10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333). URL: <https://arxiv.org/abs/2610.08333v1>.

*Commentary.*

Specialize the phase-one case of Song’s Lemma 5.4 to the positive weights at frequencies zero and one supplied by Lemma 5.1. A normalized nonnegative cosine sum has modulus one only if all contributing cosines have the same extremal value. Frequency zero forces the value +1 and frequency one forces the difference of normalized classes to be zero. The converse follows by periodicity.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/SongRealization/CosineWeights.CosWeights`
- Truth anchor: `D5/S3/Quantum/Dynamics/SongRealization/CosineWeights.cosEval`
- Truth anchor: `D5/S3/Quantum/Dynamics/SongRealization/CosineWeights.cosEval_eq_sum`
- Truth anchor: `D5/S3/Quantum/Dynamics/SongRealization/CosineWeights.cosEval_normalized_shift`
- Truth anchor: `D5/S3/Quantum/Dynamics/SongRealization/CosineWeights.songArithmeticAndWeights`
