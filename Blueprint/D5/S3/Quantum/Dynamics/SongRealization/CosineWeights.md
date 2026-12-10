# Rational cosines and nonnegative weights

## Abstract

Rational cosines of pairwise differences yield a common sine scale and a normalized cosine polynomial vanishing on all nonzero marked differences.

**Theorem 1.1 (A common sine scale and a cosine polynomial).**

Lean statement: `D5/S3/Quantum/Dynamics/SongRealization/CosineWeights.songArithmeticAndWeights`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/SongRealization/CosineWeights.songArithmeticAndWeights` (`✓ std3`). ∎

*Citation.* Xingkun Song (2026). *Perfect state transfer on mixed graphs: complete classes and transfer times*. DOI: [10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333). URL: <https://arxiv.org/abs/2610.08333v1>.

*Commentary.*

Song’s proof of Theorem 1.1 in §5.3 shows that a nonzero marked sine gives a common sine scale. Its square is positive and rational, and the ratios of the remaining sines to it are rational by the cosine subtraction formula. When every marked sine vanishes, scale one suffices. Chebyshev identities give the corresponding rational data at every harmonic.

Use Song’s Lemma 5.1 and equation (5.2). For each distinct marked difference choose a harmonic with negative rational cosine. Its normalized cosine factor vanishes at that difference and has nonnegative rational coefficients. Start from (2 + cos t)/3. The product-to-sum identity realizes multiplication as a finite convolution indexed by the sum and absolute difference of frequencies. The coefficients at zero and one stay positive and the total mass is one, including when the marked set consists of zero alone.

The next module uses the rational harmonic data as entries of the exponential blocks and the zeros as the off-diagonal entries of the marked Gram matrix.

**Theorem 1.2 (Exact phase-one locus of the cosine polynomial).**

Lean statement: `D5/S3/Quantum/Dynamics/SongRealization/CosineWeights.cosEval_normalized_shift`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/SongRealization/CosineWeights.cosEval_normalized_shift` (`✓ std3`). ∎

*Citation.* Xingkun Song (2026). *Perfect state transfer on mixed graphs: complete classes and transfer times*. DOI: [10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333). URL: <https://arxiv.org/abs/2610.08333v1>.

*Commentary.*

Specialize the phase-one case of Song’s Lemma 5.4 to the positive weights at frequencies zero and one supplied by Lemma 5.1. A normalized nonnegative cosine sum has modulus one only if all contributing cosines have the same extremal value. Frequency zero forces the value +1 and frequency one forces the difference of normalized classes to be zero. The converse follows by periodicity.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/SongRealization/CosineWeights.cosEval_normalized_shift`
- Truth anchor: `D5/S3/Quantum/Dynamics/SongRealization/CosineWeights.songArithmeticAndWeights`
