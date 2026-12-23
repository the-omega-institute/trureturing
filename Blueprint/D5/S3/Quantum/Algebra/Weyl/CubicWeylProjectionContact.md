# Cubic Weyl spectral projection contact

## Abstract

Character polynomials of cubic Weyl unitaries give exact spectral projections, two-sided compression by one third, complete matrix units, and explicit right-ideal coordinates.

Let A be any complex unital associative star algebra: Ring A, Algebra C A, StarRing A and StarModule C A. No dimension, topology, norm, faithfulness or nontriviality assumption is required. Scalar multiplication below is the given complex algebra action. Define E(X,lambda)=(1+lambda inverse times X+(lambda inverse times X) squared)/3, and P(X,Y,lambda,nu)=sqrt(3) times E(Y,nu) E(X,lambda). These are precisely spectralProjection and polarContact in the Lean source.

$$
\operatorname{E}\left(X, lambda\right) = \frac{1 + \operatorname{smul}\left(\frac{1}{lambda}, X\right) + (\operatorname{smul}\left(\frac{1}{lambda}, X\right))^{2}}{3}
$$

$$
\operatorname{P}\left(X, Y, lambda, nu\right) = \operatorname{smul}\left(\sqrt{3}, \operatorname{E}\left(Y, nu\right) \cdot \operatorname{E}\left(X, lambda\right)\right)
$$

**Theorem 1.1 (The actual marked spectral projection).**

$$\forall A \in Type,\; ((\operatorname{Ring}\left(A\right)) \land ((\operatorname{Algebra}\left(\mathbb{C}, A\right)) \land ((\operatorname{StarRing}\left(A\right)) \land (\operatorname{StarModule}\left(\mathbb{C}, A\right))))) \Rightarrow (\forall X \in A,\; \forall lambda \in \mathbb{C},\; (((X)^{3} = 1) \land (((\operatorname{star}\left(X\right) \cdot X = 1) \land (X \cdot \operatorname{star}\left(X\right) = 1)) \land ((lambda)^{3} = 1))) \Rightarrow (((\operatorname{E}\left(X, lambda\right) \cdot \operatorname{E}\left(X, lambda\right) = \operatorname{E}\left(X, lambda\right)) \land (\operatorname{star}\left(\operatorname{E}\left(X, lambda\right)\right) = \operatorname{E}\left(X, lambda\right))) \land ((X \cdot \operatorname{E}\left(X, lambda\right) = \operatorname{smul}\left(lambda, \operatorname{E}\left(X, lambda\right)\right)) \land ((\operatorname{E}\left(X, lambda\right) \cdot X = \operatorname{smul}\left(lambda, \operatorname{E}\left(X, lambda\right)\right)) \land (\forall a \in A,\; (\operatorname{E}\left(X, lambda\right) \cdot a = a) \Leftrightarrow (X \cdot a = \operatorname{smul}\left(lambda, a\right)))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact.spectralProjection_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every complex mark whose cube is one is allowed, including the trivial mark. The polynomial is a self-adjoint idempotent, is a left and right eigenvector for multiplication by X with that mark, and its right ideal EA, the range of left multiplication by E, is exactly the corresponding eigenspace of left multiplication on A. Thus the construction has the spectral range property, including a zero eigenspace. For U=lambda inverse times X, U cubed is one. Its average (1+U+U squared)/3 is fixed by multiplication by U on both sides. Unitarity gives star U=U squared, proving self-adjointness; the fixed-average identity proves idempotence.

**Theorem 1.2 (Exact compression and normalized partial isometry).**

$$\forall A \in Type,\; ((\operatorname{Ring}\left(A\right)) \land ((\operatorname{Algebra}\left(\mathbb{C}, A\right)) \land ((\operatorname{StarRing}\left(A\right)) \land (\operatorname{StarModule}\left(\mathbb{C}, A\right))))) \Rightarrow (\forall X \in A,\; \forall Y \in A,\; \forall zeta \in \mathbb{C},\; \forall lambda \in \mathbb{C},\; \forall nu \in \mathbb{C},\; (((X)^{3} = 1) \land (((Y)^{3} = 1) \land (((\operatorname{star}\left(X\right) \cdot X = 1) \land (X \cdot \operatorname{star}\left(X\right) = 1)) \land (((\operatorname{star}\left(Y\right) \cdot Y = 1) \land (Y \cdot \operatorname{star}\left(Y\right) = 1)) \land ((\operatorname{IsPrimitiveRoot}\left(zeta, 3\right)) \land ((X \cdot Y = \operatorname{smul}\left(zeta, Y \cdot X\right)) \land (((lambda)^{3} = 1) \land ((nu)^{3} = 1)))))))) \Rightarrow (((\operatorname{E}\left(X, lambda\right) \cdot \operatorname{E}\left(X, lambda\right) = \operatorname{E}\left(X, lambda\right)) \land (\operatorname{star}\left(\operatorname{E}\left(X, lambda\right)\right) = \operatorname{E}\left(X, lambda\right))) \land (((\operatorname{E}\left(Y, nu\right) \cdot \operatorname{E}\left(Y, nu\right) = \operatorname{E}\left(Y, nu\right)) \land (\operatorname{star}\left(\operatorname{E}\left(Y, nu\right)\right) = \operatorname{E}\left(Y, nu\right))) \land ((\forall a \in A,\; (\operatorname{E}\left(X, lambda\right) \cdot a = a) \Leftrightarrow (X \cdot a = \operatorname{smul}\left(lambda, a\right))) \land ((\forall a \in A,\; (\operatorname{E}\left(Y, nu\right) \cdot a = a) \Leftrightarrow (Y \cdot a = \operatorname{smul}\left(nu, a\right))) \land ((\operatorname{E}\left(X, lambda\right) \cdot \operatorname{E}\left(Y, nu\right) \cdot \operatorname{E}\left(X, lambda\right) = \operatorname{smul}\left(\frac{1}{3}, \operatorname{E}\left(X, lambda\right)\right)) \land ((\operatorname{E}\left(Y, nu\right) \cdot \operatorname{E}\left(X, lambda\right) \cdot \operatorname{E}\left(Y, nu\right) = \operatorname{smul}\left(\frac{1}{3}, \operatorname{E}\left(Y, nu\right)\right)) \land ((\operatorname{star}\left(\operatorname{P}\left(X, Y, lambda, nu\right)\right) \cdot \operatorname{P}\left(X, Y, lambda, nu\right) = \operatorname{E}\left(X, lambda\right)) \land (\operatorname{P}\left(X, Y, lambda, nu\right) \cdot \operatorname{star}\left(\operatorname{P}\left(X, Y, lambda, nu\right)\right) = \operatorname{E}\left(Y, nu\right))))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact.contact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write E=E(X,lambda), F=E(Y,nu) and P=sqrt(3)FE. The statement includes both star projections and both exact spectral range characterizations, then EFE=E/3, FEF=F/3, star(P)P=E and P star(P)=F. The only mixed hypothesis is XY=zeta YX for a primitive third root zeta. Neither compression is assumed.

Normalize U=lambda inverse times X and V=nu inverse times Y. The same Weyl relation holds. If B is the average of U, BU=UB=B, so B V B=zeta B V B. Since zeta differs from one, this compressed mode is zero. The relation U V squared=zeta squared times V squared U annihilates B V squared B as well, because the square of a primitive cubic root also differs from one. Expanding only the three-term character polynomial of V leaves B/3. The reversed Weyl relation uses zeta squared and gives the other compression. Self-adjointness and idempotence reduce the two normalized contact products to these compressions, with sqrt(3) squared=3.

This is the classical Weyl--Heisenberg character-projection argument. No open-problem or originality claim is made. The theorem supplies the abstract operator step of the marked Moonshine comparison. It does not identify the original geometric half incidences, compute ground ranks, or assert that P itself is a positive element. On Hilbert-space operator realizations the two final identities describe the normalized contact partial isometry from the E range onto the F range.

**Theorem 1.3 (Orthogonal cubic characters resolve the identity).**

Lean statement: `D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact.spectral_resolution`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact.spectral_resolution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every complex unital star algebra A, every unitary X with X cubed equal to one, and every primitive cubic root zeta, set E(i)=spectralProjection(X,zeta to the natural value of i), for i in Fin 3. For all distinct i,j, E(i)E(j)=0, and the sum of the three E(i) is one. Distinct eigenvalues annihilate mixed products. The actual character identity 1+zeta+zeta squared=0, together with zeta inverse=zeta squared, cancels the two nonconstant modes in the sum of the projections.

**Theorem 1.4 (The complete contact frame).**

Lean statement: `D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact.contact_frame`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact.contact_frame` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every A,X,Y,zeta,nu satisfying the contact hypotheses above, with X cubed=Y cubed=nu cubed=1, both X,Y unitary, zeta a primitive cubic root and XY=zeta times YX, define F=spectralProjection(Y,nu) and V(i)=star(polarContact(X,Y,zeta to the natural value of i,nu)). Then V(i)=sqrt(3)E(i)F. For every i, star(V(i))V(i)=F, V(i)star(V(i))=E(i), E(i)V(i)=V(i), and V(i)F=V(i). For every i,j, star(V(i))V(j) is F if i=j and zero otherwise. The sum of V(i)star(V(i)) is one. The two diagonal products directly use contact. Orthogonality uses the actual E(i), and completeness uses spectral_resolution. These identities require no positive star order.

**Theorem 1.5 (Actual complete star matrix units in A).**

Lean statement: `D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact.matrix_unit_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact.matrix_unit_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same universally quantified Weyl hypotheses, matrixUnit(X,Y,zeta,nu,i,j) is M(i,j)=V(i)star(V(j)), an actual element of A. For every i,j,k,l in Fin 3, M(i,j)M(k,l)=M(i,l) if j=k and zero otherwise. For every i,j, star(M(i,j))=M(j,i). The sum of M(i,i) is one. This completeness identity is consumed by the inverse proof of weylLinearEquiv. Nontriviality is not assumed, so no nonzero-rank claim is implicit.

**Theorem 1.6 (Corner coefficients, reconstruction, and multiplication).**

Lean statement: `D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact.operator_coordinates`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact.operator_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same Weyl hypotheses, for every a in A define C(a,i,j)=star(V(i))aV(j), the function operatorCoordinates. For all a,i,j, F C(a,i,j)=C(a,i,j) and C(a,i,j)F=C(a,i,j), so the coefficients lie in the corner F A F. Every a is exactly the double sum over i,j of V(i)C(a,i,j)star(V(j)). For all a,b,i,j, C(ab,i,j) is the sum over k of C(a,i,k)C(b,k,j). Also C(star(a),i,j)=star(C(a,j,i)). Both reconstruction and multiplication insert the proved completeness sum, and preserve the order of every factor.

**Definition 1.7 (An explicit complex linear equivalence).**

Lean statement: `D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact.weylLinearEquiv`

*Formalization.* `D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact.weylLinearEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every A,X,Y,zeta,nu and proofs of the same Weyl hypotheses, weylLinearEquiv constructs a Mathlib LinearEquiv over C from A to Fin 3 -> fixedRightIdeal(F). The actual Submodule fixedRightIdeal(F) has carrier {a in A : F a=a}; because F is idempotent it is the right ideal F A and the range of left multiplication by F. The forward map sends a to the tuple whose ith entry is star(V(i))a. Membership follows by taking adjoints of V(i)F=V(i). The inverse sends x to the sum over i of V(i)x(i). For a, inverse-after-forward is the completeness sum multiplied on the right by a. For x, forward-after-inverse annihilates every off-diagonal summand, and the remaining F x(i) equals x(i). Both inverse proofs and the additive and scalar laws are Lean proof fields of this concrete equivalence; no finite dimension is assumed.

**Theorem 1.8 (Constructive decomposition and operator reconstruction).**

Lean statement: `D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact.weyl_decomposition`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact.weyl_decomposition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every complex unital star algebra A, every X,Y in A with X cubed=Y cubed=1 and X,Y unitary, every primitive cubic root zeta, and every complex nu with nu cubed=1, assume XY=zeta times YX. There exists a complex linear equivalence e from A to Fin 3 -> fixedRightIdeal(spectralProjection(Y,nu)). For all a,i its ith value, coerced to A, is star(V(i))a. For every tuple x its inverse value is the sum over i of V(i)x(i). Every a is the double sum over i,j of V(i)C(a,i,j)star(V(j)). For every a,b,i,j, C(ab,i,j) is the sum over k of C(a,i,k)C(b,k,j). Here V and C are the actual contact vectors and operator coefficients defined above. The witness is the explicit weylLinearEquiv, with both inverses proved from orthogonality and completeness. This is a classical algebraic construction for the four-arc comparison; geometric incidence and ground ranks remain outside its conclusion.

**Theorem 1.9 (Joint invariants recovered from measured cubic defects).**

Lean statement: `D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact.joint_invariant_defect_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact.joint_invariant_defect_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A be any complex unital star algebra, with Ring A, Algebra C A, StarRing A and StarModule C A. Let U,V be unitary elements with U cubed=V cubed=1 and UV=VU. Define E=spectralProjection(U,1), F=spectralProjection(V,1), P=EF, Q=(1-E)F+E(1-F), R=(1-E)(1-F), and the measured defect D=star(1-U)(1-U)+star(1-V)(1-V). The hypotheses allow order dividing three and zero sectors; exact order three is unnecessary.

E and F commute. P,Q,R are star projections with PQ=PR=QR=0 and P+Q+R=1. The individual squared defects equal 3(1-E) and 3(1-F). Consequently D=3Q+6R, D squared=9Q+36R, and P=1-D/2+D squared/18. Thus P is recovered from the measured sum without access to the individual charge labels. For every a in A, Pa=a if and only if Ua=a and Va=a, and Da=0 if and only if Pa=a. The proof uses spectralProjection_spec at the actual mark one, and derives star(U)=U squared from unitarity and the cubic relation.

Both sharp gap remainders have explicit single-star-square certificates: D-3(1-P)=3R=star(sqrt(3)R)(sqrt(3)R), and 6(1-P)-D=3Q=star(sqrt(3)Q)(sqrt(3)Q). All scalars use the given complex algebra action. These identities imply 3(1-P) <= D <= 6(1-P) in any star representation whose order makes star squares nonnegative. The theorem itself assumes no order, norm or topology. It includes Da=0, Da=3a and Da=6a for every a fixed by P,Q,R, respectively. Hence a nonzero vector in the Q or R sector attains the corresponding endpoint; existence of such a vector is a separate condition, and sharpness in a particular representation is conditional on the relevant sector being nonzero.

For the marked Leech-Monster comparison, use the actual charge returns U_g=star(L(lambda_g)) R_cut(lambda_g) on the closed neutral balance space. Cancellation of the left and opposite-right cocycles must supply a unitary representation of the two-generator group F_3 squared; its generators provide U,V here. This source identity is an application hypothesis, not a consequence of the algebraic theorem. If J denotes the prescribed Jones cap, a separate geometric covariance identity R_cut(lambda_g) J star(R_cut(lambda_g))=L(lambda_g) J star(L(lambda_g)) for every g is sufficient to keep the joint invariant average in the cap. The observable D detects joint invariance, but does not supply that covariance, the primitive mixed E/Q reflection identity, cutting compatibility, or physical outgoing conjugation. No resolution of that original geometric problem or literature novelty is claimed.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact.contact`
- Truth anchor: `D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact.contact_frame`
- Truth anchor: `D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact.joint_invariant_defect_spec`
- Truth anchor: `D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact.matrix_unit_spec`
- Truth anchor: `D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact.operator_coordinates`
- Truth anchor: `D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact.spectralProjection_spec`
- Truth anchor: `D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact.spectral_resolution`
- Truth anchor: `D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact.weylLinearEquiv`
- Truth anchor: `D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact.weyl_decomposition`
