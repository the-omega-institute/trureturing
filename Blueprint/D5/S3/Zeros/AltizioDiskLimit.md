# The limit in Altizio’s Remark 4

## Abstract

The minimum modulus of the normalized geometric sum on Altizio’s disk tends to 2π.

**Definition 1.1 (Normalized modulus).**

Lean statement: `D5/S3/Zeros/AltizioDiskLimit.score`

*Formalization.* `D5/S3/Zeros/AltizioDiskLimit.score` (`✓ std3`).

*Citation.* David Altizio (2025). *Zeros of Stern polynomials in the complex plane*. DOI: [10.48550/arXiv.2511.03847](https://doi.org/10.48550/arXiv.2511.03847). URL: <https://arxiv.org/abs/2511.03847v1>.

*Commentary.*

Divide the length n geometric sum by its argument and take the modulus. The closed disk of radius one centered at two avoids zero, so continuity and compactness give a minimum at every length.

**Theorem 1.2 (Convergence to twice pi).**

Lean statement: `D5/S3/Zeros/AltizioDiskLimit.result`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/AltizioDiskLimit.result` (`✓ std3`). ∎

*Resolves.* `Problems/altizio-normalized-disk-limit` (proved) by `D5/S3/Zeros/AltizioDiskLimit.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"altizio-normalized-disk-limit","declaration_gid":"D5/S3/Zeros/AltizioDiskLimit.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* David Altizio (2025). *Zeros of Stern polynomials in the complex plane*. DOI: [10.48550/arXiv.2511.03847](https://doi.org/10.48550/arXiv.2511.03847). URL: <https://arxiv.org/abs/2511.03847v1>.

*Commentary.*

Write A for twice pi and t for A divided by n. At a minimum no greater than A, the geometric sum identity and Bernoulli’s inequality bound the modulus of the argument by 1 + 6t. For n at least A, the lower bound from Remark 3(2) now gives at least A divided by 1 + 6t. The same bound holds if the minimum exceeds A. For the upper bound choose argument t and radius 1 + t²/(1 − 2t²). The cosine bound places this point in the disk for small t. Its nth power is real. Summing the radial geometric progression and bounding the distance to one by the imaginary part give an upper bound of A divided by (1 − 2t² − At)(1 − t²/6). Both bounds tend to A.

## References

- Truth anchor: `D5/S3/Zeros/AltizioDiskLimit.result`
- Truth anchor: `D5/S3/Zeros/AltizioDiskLimit.score`
- Dependency: [D5/S3/Zeros/AltizioStrongDiskBound](AltizioStrongDiskBound.md)
