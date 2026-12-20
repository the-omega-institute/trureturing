# A fourth-power obstruction at exponent 25

## Abstract

Kalinin's Gaussian higher-power congruence fails at p = 29 and k = 25.

**Definition 1.1 (Kalinin's displayed congruence).**

Lean statement: `D5/S3/ArithSums/KalininGaussianHigherPowerRefutation.claim`

*Formalization.* `D5/S3/ArithSums/KalininGaussianHigherPowerRefutation.claim` (`✓ std3`).

*Citation.* Nikita Kalinin (2025). *Wolstenholme's theorem over Gaussian integers*. DOI: [10.48550/arXiv.2504.07978](https://doi.org/10.48550/arXiv.2504.07978). URL: <https://arxiv.org/abs/2504.07978v1>.

*Commentary.*

In arXiv:2504.07978v1, §3, Conjecture 1, display (5), the sum ranges over 1 ≤ n, m < p with p coprime to n² + m². For each integer k ≥ 1 and prime p > 17, it asserts that the sum of (n + mi)⁻ᵏ vanishes in ℤ[i]/(p^e), where e = 4 − ((k − 1) mod 4).

The paragraph following display (5) separately suggests that a bound p > ck for some absolute constant c may be required.

**Theorem 1.2 (The counterexample at p = 29 and k = 25).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/ArithSums/KalininGaussianHigherPowerRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/kalinin-2025-gaussian-higher-power-congruence-refutation` (refuted) by `D5/S3/ArithSums/KalininGaussianHigherPowerRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kalinin-2025-gaussian-higher-power-congruence-refutation","declaration_gid":"D5/S3/ArithSums/KalininGaussianHigherPowerRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Nikita Kalinin (2025). *Wolstenholme's theorem over Gaussian integers*. DOI: [10.48550/arXiv.2504.07978](https://doi.org/10.48550/arXiv.2504.07978). URL: <https://arxiv.org/abs/2504.07978v1>.

*Commentary.*

Reducing the real and imaginary coordinates identifies the Gaussian quotient with the quadratic algebra over ℤ/(p^e) where i² = −1. For each admitted pair, the kernel-checked inverse in the quotient is (n − mi) times the modular inverse of n² + m².

At p = 29 and k = 25 the modulus is 707281. Each of the 28 rows has 26 admitted pairs. The certificate checks the norm inverses and the row sums at i = 34522 and i = −34522, giving residues 97556 and 463391. The two evaluations yield the Gaussian residue 634114 + 73167i. The first evaluation alone contradicts vanishing.

Jiang and Sun's Theorem 1.1 gives a related obstruction at exponent 28 modulo 29 by specializing the split root polynomial. The certificate here concerns exponent 25 modulo 29⁴.

## References

- Truth anchor: `D5/S3/ArithSums/KalininGaussianHigherPowerRefutation.claim`
- Truth anchor: `D5/S3/ArithSums/KalininGaussianHigherPowerRefutation.result`
