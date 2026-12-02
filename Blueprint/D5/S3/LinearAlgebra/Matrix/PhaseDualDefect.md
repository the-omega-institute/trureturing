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

Now suppose all diagonal entries of B have the same real value d. Let r be a common real diagonal of a positive semidefinite matrix C such that B−C is positive semidefinite and C has a nonzero kernel vector. The feasible values form the entire closed interval from zero to T.

**Theorem 1.2 (The largest common diagonal under a singular compression).**

$$T = d - \frac{1}{H}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/PhaseDualDefect.defect_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write D=B−C. Positivity and its common diagonal d−r bound every entry of D in modulus by d−r. A nonzero kernel vector x of C therefore satisfies x*Bx=x*Dx≤(d−r)‖x‖₁², and phase duality gives the upper bound on r. To attain it, subtract zz*/H from B using a maximizing phase z. The subtracted matrix is positive semidefinite, and Cauchy–Schwarz gives positivity of the remainder. Its diagonal is d−1/H and it kills B⁻¹z. Scaling this matrix by any number in [0,1] preserves a kernel direction and realizes every intermediate diagonal. For a concrete non-unit example take B with diagonal 3 and upper right entry i, so its lower left entry is −i. Its least eigenvalue is 2 and the phase vector z=(1,i) attains H=1. Subtracting zz* gives a positive semidefinite rank-one matrix with diagonal 2 which kills z. Both the diagonal and the absolute off-diagonal entries of B−C are 1 at this endpoint. The unit-diagonal application sets d=1. The ordered spectral limits and the formulas specific to delayed prefixes are developed in the source.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/PhaseDualDefect.defect_bound`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/PhaseDualDefect.phase_duality`
