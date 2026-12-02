# Annihilator geometry and a global pairing

## Abstract

In a scalar-commuting cyclic representation, complementary coefficient subspaces that annihilate a functional and a vector certify a nonzero pairing. A nonzero pairing together with the dimension balance gives the converse.

Let K be any field, V a finite-dimensional K-vector space, and W any K-vector space. A linear map Gamma sends a coefficient v in V to an endomorphism of W. Fix q in K and a scalar function kappa on V×V such that Gamma(a)Gamma(b)z + q Gamma(b)Gamma(a)z = kappa(a,b)z for every a,b in V and z in W. Left nondegeneracy means that kappa(a,b)=0 for every b forces a=0. No separate bilinearity assumption on kappa is needed.

Choose a cyclic vector r: the K-linear span of all finite ordered Gamma-words applied to r is W. The empty word acts as the identity. Choose a nonzero linear functional ell on W and coefficient subspaces A,B of V. For every a in A and every z in W require ell(Gamma(a)z)=0; for every b in B require Gamma(b)r=0. The left condition kills the whole functional, rather than asserting a condition on an unrelated ket representing it.

**Theorem 1.1 (Complementarity exactly detects a nonzero pairing and dimension balance).**

$$\forall K \in \mathit{Fields},\; \forall V \in \operatorname{FiniteDimensionalVectorSpaces}\left(K\right),\; \forall W \in \operatorname{VectorSpaces}\left(K\right),\; \forall Gamma \in \operatorname{LinearOperatorFamilies}\left(K, V, W\right),\; \forall kappa \in \operatorname{ScalarCoefficientFunctions}\left(K, V\right),\; \forall q \in K,\; \forall A \in \operatorname{Submodules}\left(K, V\right),\; \forall B \in \operatorname{Submodules}\left(K, V\right),\; \forall r \in W,\; \forall ell \in \operatorname{LinearFunctionals}\left(K, W\right),\; \left(\operatorname{ScalarCommutation}\left(\mathit{Gamma}, \mathit{kappa}, q\right) \land \left(\operatorname{LeftNondegenerate}\left(\mathit{kappa}\right) \land \left(\operatorname{LeftAnnihilates}\left(\mathit{ell}, \mathit{Gamma}, A\right) \land \left(\operatorname{RightAnnihilates}\left(\mathit{Gamma}, B, r\right) \land \left(\operatorname{Cyclic}\left(\mathit{Gamma}, r\right) \land \mathit{ell} \ne 0\right)\right)\right)\right)\right) \Rightarrow \left(\operatorname{IsCompl}\left(A, B\right) \Leftrightarrow \left(\operatorname{ell}\left(r\right) \ne 0 \land \operatorname{finrank}\left(K, A\right) + \operatorname{finrank}\left(K, B\right) = \operatorname{finrank}\left(K, V\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/LinearMap/CyclicAnnihilatorPairing.annihilator_complement_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The subspaces A and B are complementary in V if and only if ell(r) is nonzero and dim(A)+dim(B)=dim(V). The formula predicates ScalarCommutation, LeftNondegenerate, LeftAnnihilates, RightAnnihilates and Cyclic have exactly the quantified meanings given above. Only the coefficient space V is required to be finite-dimensional.

To obtain the nonzero pairing from complementarity, let S be the span of all words with letters in A applied to r. It contains r and is preserved by each Gamma(a), since an A-letter can be prefixed to a word. A letter b in B can be moved through an A-word by the scalar commutation law. Each commutation leaves a shorter word and a term with b moved one position to the right. At the right end Gamma(b)r=0. Induction on word length therefore proves that Gamma(b) preserves S. When A+B=V, every Gamma(v) preserves S, so cyclicity implies S=W.

If ell(r)=0, ell vanishes on the empty A-word and on every nonempty A-word: its first letter belongs to A and kills ell. It then vanishes on S=W, contradicting ell being nonzero. This argument uses neither finite-dimensionality nor nondegeneracy of kappa, and it never divides by q.

For the other direction, let a lie in A∩B and apply ell to the scalar commutation law evaluated on r. Both operator terms vanish, giving kappa(a,b)ell(r)=0 for every b. Nonzero ell(r) and left nondegeneracy force a=0. Thus A and B are disjoint; the dimension balance makes their sum all of V. The usual dimension formula for complementary subspaces supplies the remaining implication.

The subspaces may be chosen inside the full left-functional and right-vector annihilators. Taking the two full kernels gives the corresponding exact-annihilator criterion. With q=1 the commutation law has the CAR form; with q=−1 it has the CCR form. These are algebraic uses of the same statement. A concrete fermionic or polynomial representation must still supply its actual operators, cyclicity and annihilation laws.

The cyclicity assumption matters. In a direct sum of two identical fermionic representations, put r in the first copy and support ell on the second. Their pairing is zero, while the coefficient annihilators can remain the complementary creation and annihilation subspaces. The operator orbit of r stays in the first copy, so it does not satisfy cyclicity on the direct sum.

The pure-spinor transversality criterion for the bilinear Mukai pairing is a related classical instance; see `D5/L/LinearAlgebra/gualtieri2004generalizedcomplex`. Applying the present criterion to an actual Hilbert bra and ket requires their correct functional and coefficient-space correspondence. The theorem assumes no Hilbert norm, positivity, adjoint splitting, topological closure or finite-dimensionality of W, and makes no empirical or physical-realization claim.

## References

- Truth anchor: `D5/S3/LinearAlgebra/LinearMap/CyclicAnnihilatorPairing.annihilator_complement_iff`
