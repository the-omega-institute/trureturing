# Phase duality and the cost of a missing direction

## Abstract

How much common diagonal can a complex correlation matrix retain after one direction is lost?

Let B be a positive definite complex matrix of finite positive dimension. A phase vector has modulus one in every coordinate. Write H for the maximum of the inverse energy z*B⁻¹z on these vectors and R for the supremum of the squared coordinate one-norm divided by x*Bx over nonzero vectors x. The prefix-fidelity application takes B to be the residual correlation matrix of several delayed inputs. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7332407507

**Theorem 1.1 (The phase and Rayleigh maxima are attained).**

$$H = R$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/PhaseDualDefect.phase_duality` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The phase torus is compact. Align a phase vector with a trial vector coordinate by coordinate, choosing phase one at its zero coordinates. Cauchy–Schwarz for the B inner product bounds the squared one-norm by H times the B energy. For a maximizing phase z choose x=B⁻¹z. The pairing of z and x equals H, and the same bound becomes equality.

Now suppose B has diagonal one. Let r be a common real diagonal of a positive semidefinite matrix C such that B−C is positive semidefinite and C has a nonzero kernel vector. Write T for the greatest feasible r.

**Theorem 1.2 (The largest common diagonal under a singular compression).**

$$T = 1 - \frac{1}{H}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/PhaseDualDefect.defect_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write D=B−C. Positivity and its common diagonal 1−r bound every entry of D in modulus by 1−r. A nonzero kernel vector x of C therefore satisfies x*Bx=x*Dx≤(1−r)‖x‖₁², and phase duality gives the upper bound on r. To attain it, subtract zz*/H from B using a maximizing phase z. The subtracted matrix is positive semidefinite, and Cauchy–Schwarz gives positivity of the remainder. Its diagonal is 1−1/H and it kills B⁻¹z. The ordered spectral limits and the formulas specific to delayed prefixes are developed in the source.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/PhaseDualDefect.defect_bound`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/PhaseDualDefect.phase_duality`
