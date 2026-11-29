# Cauchy Control of Exponential Gram Energy

## Abstract

Inverse-square Cauchy rows control exponential Gram energy in every finite dimension.

For n natural, real frequencies x indexed by Fin n, complex coefficients c, and real t, write S(x,c,t)=sum_j c_j exp(i*x_j*t), where i is the imaginary unit, and E(c)=sum_j |c_j|^2. Every sum ranges over Fin n. Reciprocals are totalized: 0^(-1)=0, so the diagonal term in each inverse-square row is zero.

**Theorem 1.1 (One common coefficient family on every oriented interval).**

$$\forall n\in \mathbb{N}, \forall x\in (Fin(n)\to \mathbb{R}), \forall K\in \mathbb{R}, \forall c\in (Fin(n)\to \mathbb{C}), \forall a\in \mathbb{R}, \forall b\in \mathbb{R}, (Injective(x)\land 0\le K\land (\forall r\in Fin(n), 3\sum_{s\in Fin(n)} (x_{r}-x_{s})^{-2}\le K^{2}))\Rightarrow \lvert \int_{a}^{b} \Vert S(x, c, t)\Vert^{2} dt-(b-a)E(c)\rvert \le2KE(c)$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/Repulsion/CauchyGramBound.exponential_gram_distortion_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A_rs=(x_r-x_s)^(-1), B_rs=A_rs^2, r_r=sum_s A_rs and s_r=sum_s B_rs, with R=diag(r) and T=diag(s). Partial fractions with both diagonal corrections give A^2=RA-AR-T-2B. The matrix H=-i*A is Hermitian. Its commutator expectation vanishes on every eigenvector, and symmetry and nonnegative entries of B give the eigenvalue estimate theta^2 <= K^2 under the stated row hypothesis. Consequently this bounds the Euclidean operator norm of A by K. The spectral argument also covers the empty index set without choosing a maximum.

For v_r(t)=c_r exp(i*x_r*t), the off-diagonal Gram integral is exactly i*(v(b)^*A*v(b)-v(a)^*A*v(a)). This follows by integrating each complex exponential and retaining the diagonal contribution (b-a)*E(c). Modulation preserves E(c), so the quadratic-form bound at the two endpoints proves the displayed constant 2K. No ordering of a and b and no positive lower bound on n or E(c) is needed.

The same coefficients occur in the integral and in both endpoint forms. This estimate supplies frequency-family Gram control for subsequent zero-cluster arguments. A separation-to-row packing bound, derivative envelopes, actual zero-jet realization and arithmetic remainder bounds remain separate mathematical inputs. The estimate alone determines neither zeta-zero multiplicities nor their pair correlation.

## References

- Truth anchor: `D5/S3/Zeros/Repulsion/CauchyGramBound.exponential_gram_distortion_le`
