# Finite Balazard factorization

## Abstract

A complete finite backward recurrence bounds the Dirichlet energy and its rank-one correction.

Let M be natural, let e and a be real sequences indexed by the natural numbers, and let z be a complex sequence with z_0=z_(M+1)=0. Write Rec_M(e,a) for a_(j+1)+(3/5)a_(j+2)=e_(j+1) for every 0<=j<M. Put B_M(a)=(3/5)sum from j=0 to M of a_(j+1)^2, A_M(z)=sum from j=1 to M of |z_j|^2, and Q_M(e,z) equal to sum from j=0 to M of |z_(j+1)-z_j|^2 plus the squared absolute value of sum from j=1 to M of e_j z_j.

**Theorem 1.1 (The complete recurrence criterion).**

$$\forall M\in\mathbb{N}, \forall e,a:\mathbb{N}\to\mathbb{R}, \forall z:\mathbb{N}\to\mathbb{C}, Rec_{M}(e,a)\land B_{M}(a)\le1\land z_{0}=0\land z_{M+1}=0 \Rightarrow Q_{M}(e,z)\le\frac{64}{15}A_{M}(z)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/BalazardFiniteFactorization.gram_le_sixtyfour_fifteenths_of_recurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Set w_j=z_j+(3/5)z_(j-1) for 1<=j<=M+1. The terminal value is w_(M+1)=(3/5)z_M and remains in the sum. The recurrence gives sum e_j z_j=sum a_j w_j. Expanding the two finite square sums gives D+(5/3)sum |w_j|^2=(64/15)A_M(z), where D is the difference energy. Finite Cauchy-Schwarz and B_M(a)<=1 bound the rank-one term by (5/3)sum |w_j|^2. The real and imaginary components give the complex result. The assertion includes M=0 and makes no sign assumption on e, a or z.

## References

- Truth anchor: `D5/S3/Observer/Hilbert/BalazardFiniteFactorization.gram_le_sixtyfour_fifteenths_of_recurrence`
