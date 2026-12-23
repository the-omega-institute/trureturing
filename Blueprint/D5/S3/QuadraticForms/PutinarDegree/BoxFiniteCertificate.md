# Finite sums of squares for the box family

## Abstract

Finite sums of squares for the box family

**Theorem 1.1 (Existence of finite SOS degree for every positive pair).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxFiniteCertificate.box_family_has_finite_certificate`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxFiniteCertificate.box_family_has_finite_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For every ε ≥ 0 and δ > 0 there exists a natural d such that the box polynomial belongs to the degree-d truncated quadratic module. Choose N ≥ 1/√δ and c = 1/(N+1). The square generators split into a tail t²ᴺ(1 − t²) and a sum-of-squares geometric part. The weighted geometric identity expresses c minus the tail as a sum of squares. Combining the two coordinates with the nonnegative constant δ − c² gives a finite certificate for the shifted square product. Lift it to the box, multiply its SOS terms by z² and include ε(1 − z)²(x² + y²) and the third generator. The maximum of the unweighted degree and the sum of the three weighted degrees is a finite cap.

## References

- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxFiniteCertificate.box_family_has_finite_certificate`
- Dependency: [D5/S3/QuadraticForms/PutinarDegree/BoxFamily](BoxFamily.md)
