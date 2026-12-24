# Signed singularity test for odd skew families

## Abstract

A continuous odd real skew family of order two modulo four has a continuous odd function whose zeros imply singularity.

**Theorem 1.1 (A continuous odd function detects singular parameters).**

$$\operatorname{Odd}\left(m\right) \land \operatorname{EntrywiseContinuous}\left(A\right) \land (\forall x, \operatorname{Skew}\left(\operatorname{A}\left(x\right)\right) \land A(-x) = -\operatorname{A}\left(x\right)) \longrightarrow \exists f: X \Rightarrow \mathbb{R}, \operatorname{Continuous}\left(f\right) \land (\forall x, f(-x) = -\operatorname{f}\left(x\right)) \land (\forall x, \operatorname{f}\left(x\right) = 0 \Rightarrow \operatorname{det}\left(\operatorname{A}\left(x\right)\right) = 0)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/SignedSkewPolynomial.exists_continuous_odd_of_skewFamily` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let X be a topological space equipped with negation. Let m be odd and let A map X to real matrices of order 2m. Assume that every entry is continuous, every matrix is skew-symmetric and A(-x) = -A(x). There is a continuous odd function f from X to the reals such that at every x with f(x) = 0 the matrix A(x) is singular.

Alternate the product of m adjacent bilinear pairings. Each term has odd degree in the matrix entries. On a symplectic basis the terms with nonzero product all have the same positive signed value, including the identity listing. The alternating evaluation is therefore nonzero for an invertible skew matrix.

## References

- Truth anchor: `D5/S3/QuadraticForms/SignedSkewPolynomial.exists_continuous_odd_of_skewFamily`
- Dependency: [D5/S0/Certificates/Combinatorics/NormalizedPfaffian](../../S0/Certificates/Combinatorics/NormalizedPfaffian.md)
- Dependency: [D5/S3/QuadraticForms/SymplecticBasis](SymplecticBasis.md)
