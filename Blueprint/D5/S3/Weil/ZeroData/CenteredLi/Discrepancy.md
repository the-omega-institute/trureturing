# Finite square means of differentiated Fourier coefficients

## Abstract

Parseval controls a boundary term and two discrepancy Fourier densities.

**Definition 1.1 (AngleCoefficient).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Discrepancy.angleCoefficient`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Discrepancy.angleCoefficient` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a complex function f on the real line and natural n, A(f,n) is 2 pi times the normalized Fourier coefficient at the negative integer -n on (-pi,pi].

**Theorem 1.2 (AngleCoefficient eq integral).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Discrepancy.angleCoefficient_eq_integral`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Discrepancy.angleCoefficient_eq_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every complex f and natural n, A(f,n) equals the oriented integral from -pi to pi of f(x)exp(i n x).

**Theorem 1.3 (AngleCoefficient real sum sq le).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Discrepancy.angleCoefficient_real_sum_sq_le`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Discrepancy.angleCoefficient_real_sum_sq_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every complex f belonging to L2 on (-pi,pi] and natural N, sum_(n<N) Re(A(f,n)) squared is at most 2 pi times the squared norm integral of f from -pi to pi.

**Theorem 1.4 (Differentiated angle parseval).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Discrepancy.differentiated_angle_parseval`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Discrepancy.differentiated_angle_parseval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let f and g belong to L2 on (-pi,pi], let N>=1 be natural and B real, and let b and r be real sequences. Assume that the absolute value of b(n) is at most B and r(n)=b(n)-Re(A(f,n))-n Re(A(g,n)) for all n<N. The bound at n=0 implies B>=0. Then the root mean square of r is at most B+sqrt(2 pi integral of the squared norm of f/N)+(N-1)sqrt(2 pi integral of the squared norm of g/N), with both integrals from -pi to pi.

## References

- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Discrepancy.angleCoefficient`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Discrepancy.angleCoefficient_eq_integral`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Discrepancy.angleCoefficient_real_sum_sq_le`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Discrepancy.differentiated_angle_parseval`
- Dependency: [D5/S3/Analytic/Oscillation/OrdinateCounting](../../../Analytic/Oscillation/OrdinateCounting.md)
