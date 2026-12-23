# Fifth-power tensor estimate and supplied Gram span

## Abstract

Two weighted second-moment bounds control a fifth-power real tensor sum; a strict scalar gap gives positive definiteness and full span for a supplied Gram decomposition.

**Theorem 1.1 (Quadratic bound from both second moments).**

$$\left|\operatorname{quadratic}\left(x, \operatorname{fifthTensor}\left(E, l\right)\right)\right| \le c \cdot nu^{3} \cdot \operatorname{dot}\left(x, x\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/FiveFoldChoiPositivity.abs_fifthTensor_quadratic_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let n and iota be finite index types, E_i real n by n matrices and l_i real weights. Write Q_x(M)=x dot (M x), R=sum_i l_i^2 E_i E_i^T, C=sum_i l_i^2 E_i^T E_i and T=sum_i l_i^5 (E_i tensor E_i), with row-major vectorization on n times n. Assume nu>=0, |l_i|<=nu, and that cI-R and cI-C are positive semidefinite. Then |Q_x(T)|<=c nu^3 (x dot x) for every real vector x. Neither the E_i nor T need be symmetric for this quadratic estimate.

Factor each tensor as (E_i tensor I)(I tensor E_i). Put u_i=(E_i tensor I)^T x and v_i=(I tensor E_i)x, so Q_x(E_i tensor E_i)=u_i dot v_i. Use 2|u_i dot v_i|<=u_i dot u_i+v_i dot v_i and |l_i|^5<=nu^3 l_i^2. The weighted energy sums are Q_x(R tensor I) and Q_x(I tensor C), each at most c(x dot x) by the positive-semidefinite moment bounds. Summing and applying the triangle inequality proves the estimate without assuming a Choi lower bound.

**Theorem 1.2 (Strict gap and a supplied Gram decomposition).**

$$\operatorname{PosDef}\left(G\right) \land \operatorname{span}\left(\mathbb{R}, \operatorname{range}\left(W\right)\right) = top$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/FiveFoldChoiPositivity.fifthTensor_gram_span` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same moment and weight bounds, assume c nu^3<B and supply a finite family of real matrices W_k satisfying G=BI+T=sum_k vec(W_k) vec(W_k)^T. The conclusion is that G is positive definite and the real linear span of the actual matrices W_k is the entire matrix space, denoted top. The Gram equality is a hypothesis; the theorem does not construct the family or its decomposition.

The tensor estimate gives Q_x(G)>=(B-c nu^3)(x dot x). The strict gap makes this positive for nonzero x, while the supplied sum of real outer products makes G symmetric. Thus G is positive definite and invertible. For any matrix X choose y with Gy=vec(X); expanding the Gram sum expresses X as sum_k (vec(W_k) dot y) W_k, proving full real span.

The c=72 specialization takes nu=c72SpectralRadius, B=c72IdentityCoefficient and c=c72SecondMoment-B. The exact rational inequality c72_scalar_gap supplies the strict gap in c72_posDef_and_span. The eigenvalue bounds, both moment identities and the Gram equality remain explicit inputs. Their VOA origin and the identification of W_k with five-fold products are not established here; these finite-matrix declarations do not construct an extremal c=72 VOA.

## References

- Truth anchor: `D5/S3/Quantum/QuantumChannels/FiveFoldChoiPositivity.abs_fifthTensor_quadratic_le`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/FiveFoldChoiPositivity.fifthTensor_gram_span`
