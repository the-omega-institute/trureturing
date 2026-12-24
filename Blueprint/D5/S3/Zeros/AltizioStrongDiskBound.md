# Altizio's geometric-sum lower bound on the disk

## Abstract

On the closed disk of radius one centered at two, the modulus of the length-n geometric sum is at least min(n, 2π).

**Definition 1.1 (Remark 3(2)).**

$$claim \Leftrightarrow (\forall n \in \mathbb{N},\; 0 < n \Rightarrow \left(\forall z \in \mathbb{C},\; \left\lVert z - 2 \right\rVert \le 1 \Rightarrow \operatorname{min}\left((n: \mathbb{R}), 2 \cdot \pi\right) \le \left\lVert \sum_{k \in \operatorname{Finset}.\operatorname{range}\left(n\right)} z^{k} \right\rVert\right))$$

*Formalization.* `D5/S3/Zeros/AltizioStrongDiskBound.claim` (`✓ std3`).

*Citation.* David Altizio (2025). *Zeros of Stern polynomials in the complex plane*. DOI: [10.48550/arXiv.2511.03847](https://doi.org/10.48550/arXiv.2511.03847). URL: <https://arxiv.org/abs/2511.03847v1>.

*Commentary.*

Altizio poses this bound in arXiv:2511.03847v1, Section 4.3, p. 19, Remark 3(2). The length n is a positive natural number, and the minimum is taken in the reals. Section 2 defines (z)_n as the sum of z^k for k = 0, …, n−1, with value n at z = 1. The disk B in Section 3 includes every complex z with ‖z−2‖ ≤ 1, including its boundary.

**Theorem 1.2 (The lower bound for every positive length).**

$$\forall n \in \mathbb{N},\; 0 < n \Rightarrow \left(\forall z \in \mathbb{C},\; \left\lVert z - 2 \right\rVert \le 1 \Rightarrow \operatorname{min}\left((n: \mathbb{R}), 2 \cdot \pi\right) \le \left\lVert \sum_{k \in \operatorname{Finset}.\operatorname{range}\left(n\right)} z^{k} \right\rVert\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/AltizioStrongDiskBound.result` (`✓ std3`). ∎

*Resolves.* `Problems/altizio-2025-strong-geometric-sum-disk-bound` (proved) by `D5/S3/Zeros/AltizioStrongDiskBound.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"altizio-2025-strong-geometric-sum-disk-bound","declaration_gid":"D5/S3/Zeros/AltizioStrongDiskBound.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* David Altizio (2025). *Zeros of Stern polynomials in the complex plane*. DOI: [10.48550/arXiv.2511.03847](https://doi.org/10.48550/arXiv.2511.03847). URL: <https://arxiv.org/abs/2511.03847v1>.

*Commentary.*

The disk meets the unit circle only at z = 1, where the geometric sum equals n. Every zero of the sum would be an nth root of unity, so its reciprocal is holomorphic in the open disk and continuous on the closed disk. The maximum modulus principle gives a boundary point where the sum's modulus is at most its modulus at the given point.

On the circle, put u = ‖z−1‖². Through n = 15 the squared modulus is the evaluation of an integer polynomial in u. Exact coefficient certificates give a bound of n² for 1 ≤ n ≤ 11. For 12 ≤ n ≤ 15, completing the square in the constant, linear and quadratic terms gives a bound strictly above 100, with a nonnegative higher-degree remainder.

For n ≥ 16, conjugation reduces the boundary estimate to the upper semicircle. At z = 1 the sum is n. Elsewhere, set x = n‖z−1‖. The proof splits at 4π/3 and 2π. A sine lower bound handles x ≤ 4π/3, a combined radial and angular estimate handles 4π/3 < x < 2π, and the radial term suffices for x ≥ 2π. Each case gives a modulus strictly above 2π. Remark 4 concerns the separate degree classification for the bound n‖z‖.

## References

- Truth anchor: `D5/S3/Zeros/AltizioStrongDiskBound.claim`
- Truth anchor: `D5/S3/Zeros/AltizioStrongDiskBound.result`
- Dependency: [D5/S3/Zeros/AltizioGeometricSumDisk](AltizioGeometricSumDisk.md)
