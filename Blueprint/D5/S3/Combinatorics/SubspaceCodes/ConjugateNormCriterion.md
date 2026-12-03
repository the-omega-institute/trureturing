# A conjugate coefficient in trace and norm coordinates

## Abstract

Trace and norm characterize fixed conjugate Ore coefficients.

**Theorem 1.1 (Fixedness and reconstruction).**

$$\forall K \in Type,\; [\operatorname{Field}\left(K\right)] [\operatorname{CharP}\left(K, 2\right)] \forall rho \in \operatorname{RingEquiv}\left(K, K\right),\; \operatorname{Involutive}\left(rho\right) \Rightarrow \left(\forall a \in K,\; a \ne rho\left(a\right) \Rightarrow (let s := a + rho\left(a\right); (let r := \frac{a}{s}; (let w := r \cdot rho\left(r\right); (let beta := a^{5} + rho\left(a\right)^{2}; \left(rho\left(beta\right) = beta \Leftrightarrow s^{3} \cdot \left(w^{2} + w + 1\right) = 1\right) \land \left(rho\left(beta\right) = beta \Rightarrow beta = s^{5} \cdot \left(w^{3} + w + 1\right)\right)))))\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/ConjugateNormCriterion.conjugate_norm_criterion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let K be any field of characteristic two, rho an involutive ring automorphism, and a an element not fixed by rho. Set s = a + rho(a), r = a/s, w = r rho(r), and beta = a^5 + rho(a)^2. Then beta is fixed exactly when s^3(w^2 + w + 1) = 1, and in that case beta = s^5(w^3 + w + 1). No finiteness or prescribed fixed-field hypothesis is needed.

The trace s is nonzero and fixed, rho(r) = r + 1, and w is fixed. The norm relation gives r^2 = r + w, hence r^4 = r + w + w^2 and r^5 = r(w^2 + w + 1) + w. Thus beta = s^5[r(w^2 + w + 1) + w] + s^2(r + w + 1). Adding its conjugate gives s^2[s^3(w^2 + w + 1) + 1]; cancelling the nonzero s^2 proves the equivalence. Under this condition s^5(w^2 + w + 1) = s^2, so the coefficient of r cancels. The identity (w^2 + w + 1)(w + 1) = w^3 + 1 gives the reconstruction.

This is a trace and norm reduction for the binary-subfield coefficient slice in the quaternary cyclic subspace-code search associated with Castello et al., arXiv:2501.03802v1, Section 9(2), https://arxiv.org/html/2501.03802v1#S9. It does not establish existence of the requested codes.

## References

- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/ConjugateNormCriterion.conjugate_norm_criterion`
