# Frobenius companion descent

## Abstract

Cyclic companion products and an affine lift for the sparse S3 coefficient equation.

Let K be a field, tau a field automorphism, M a two by two matrix and u a two-coordinate vector. Set S(v)=tau inverse applied coordinatewise to Mv+u. No invertibility of M is assumed. The forward recurrences start at P_0=I and q_0=0, with P_(i+1)=tau^i(M)P_i and q_(i+1)=tau^i(M)q_i+tau^i(u). Matrix twisting is entrywise; the multiplication order is part of the construction.

McGuire and Sheekey give the homogeneous companion product and root counts in arXiv:1806.05853, sections 2.3 and 3.3. The column convention transposes their homogeneous product. The affine forcing and explicit lift are derived here.

**Theorem 1.1 (Forward cyclic companion induction).**

$$S^{i}(v)=tau^{-i}(P_{i}v+q_{i})$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/Galois/FrobeniusCompanionDescent.iterate_eq_inverse_twist` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The proof inducts on i and applies tau^i to the actual semilinear iterate. It gives S^i(v)=tau^(-i)(P_i v+q_i), rather than assuming a monodromy formula. The new twisted matrix multiplies the previous product on the left.

**Theorem 1.2 (The full-period ordinary system).**

$$tau^{n}=1\Rightarrow (S^{n}(v)=v\iff (I-P_{n})v=q_{n})$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/Galois/FrobeniusCompanionDescent.periodic_iff_linear_system` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If tau^n is the identity, the periodic locus is exactly the solution set of (I-P_n)v=q_n over K. This is an ordinary system with two coordinates, including singular and inconsistent cases.

For the affine lift assume explicitly that n is nonzero in K, equivalently that the field characteristic does not divide n. Define a(v)=n^(-1) times the sum of S^i(v) for 0<=i<n. This is the trace-one special case alpha=1/n. A trace-one lift in characteristic dividing n is outside this formal result.

**Theorem 1.3 (Every periodic state has a fixed affine average).**

$$n\neq 0\land S^{n}(v)=v\Rightarrow S(a(v))=a(v)$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/Galois/FrobeniusCompanionDescent.step_orbit_average` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The orbit sum shifts by one place because S^n(v)=v. The average weights sum to one and 1/n is fixed by every field automorphism, so the affine forcing is preserved. This proof works even for singular M and does not require tau itself to have period n.

For W x+A tau(x)+B tau(tau(x))=t with B nonzero, choose M with rows (0,1) and (-W/B,-A/B), and u=(0,t/B). The negative signs disappear in characteristic two. There is no nonvanishing premise on W or A.

**Theorem 1.4 (Fixed companion states identify scalar roots).**

$$B\neq 0\Rightarrow (S(v)=v\iff v_{1}=tau(v_{0})\land Wv_{0}+Atau(v_{0})+Btau(tau(v_{0}))=t)$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/Galois/FrobeniusCompanionDescent.companion_fixed_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first coordinate equation forces v_1=tau(v_0), and the second is exactly the original scalar equation after multiplying by B. Every scalar root therefore supplies its unique companion fixed state (x,tau(x)).

**Theorem 1.5 (The explicit scalar lift from every ordinary solution).**

$$B\neq 0\land tau^{n}=1\land n\neq 0\land (I-P_{n})v=q_{n}\Rightarrow a_{1}=tau(a_{0})\land Wa_{0}+Atau(a_{0})+Btau(tau(a_{0}))=t$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/Galois/FrobeniusCompanionDescent.companion_average_solves` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here a=a(v) is the displayed orbit average. For each v solving the ordinary system, its average has consecutive conjugate coordinates and its first coordinate is a scalar root. This theorem is used in the reverse implication of the solvability equivalence.

**Theorem 1.6 (Scalar solvability equals consistency of the two-coordinate system).**

$$B\neq 0\land tau^{n}=1\land n\neq 0\Rightarrow ((\exists x,Wx+Atau(x)+Btau(tau(x))=t)\iff (\exists v,(I-P_{n})v=q_{n}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/Galois/FrobeniusCompanionDescent.scalar_solvable_iff_linear_system` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A scalar root gives a fixed and hence periodic companion state. Conversely average any solution of the full-period ordinary system and take its first coordinate. The preceding theorems provide the explicit lift, rather than a criterion whose affine compatibility is assumed.

In the normalized six-term support S3={0,1,2,3,5,8} for the Castello et al. arXiv:2501.03802v1 section 9(2) search, take K=GF(4^17), tau=sigma^3, x=c_3, W=b_9+d_6 d_9, A=d_1 d_9, B=d_1 d_4+b_4 and t=d_1+d_9. Subscripts denote sigma conjugates. Either Frobenius direction has period 17. Since K has characteristic two, 17 equals one in K and the average is the unscaled orbit sum. Thus the nonzero-period premise preserves the intended application. The B=0 branch is not part of this two-coordinate theorem.

This formalizes the companion reduction and affine lift used by the exact support census; it does not formalize the numerical census or settle the paper's overall open problem. The separate computation excludes distance twelve for this support and its reflection. Homogeneous invariant bases and dimension descent are already available in GaloisVectorDescent.exists_invariant_basis and GaloisVectorDescent.descentEquiv; those general results are not reproved or claimed as new here. Root counting and characteristic-dividing-period trace-one weights are not conclusions of this module.

## References

- Truth anchor: `D5/S3/Factorization/Galois/FrobeniusCompanionDescent.companion_average_solves`
- Truth anchor: `D5/S3/Factorization/Galois/FrobeniusCompanionDescent.companion_fixed_iff`
- Truth anchor: `D5/S3/Factorization/Galois/FrobeniusCompanionDescent.iterate_eq_inverse_twist`
- Truth anchor: `D5/S3/Factorization/Galois/FrobeniusCompanionDescent.periodic_iff_linear_system`
- Truth anchor: `D5/S3/Factorization/Galois/FrobeniusCompanionDescent.scalar_solvable_iff_linear_system`
- Truth anchor: `D5/S3/Factorization/Galois/FrobeniusCompanionDescent.step_orbit_average`
