# Companion Charge Readout

## Abstract

Companion Charge Readout

Let H be any complete complex Hilbert space with Hilbert basis b. Assign each basis index a label (m,e) in ZMod 3 squared. The label fibres may have arbitrary multiplicity, including infinitely many energies and spectators. A LabelShift supplies a linear isometric equivalence D, a permutation of the basis indices, its exact coefficient action, and the specified additive change of label. These are spectral and shift inputs. The bounded multipliers use DiagonalHeat through BoundedStressFilters.

Write chi(t)=exp(2 pi i t/3). Define Q(m,e)=m e and let Z be the diagonal multiplier chi(Q). The character C(j,k) has multiplier chi(j m+k e). The electric shift De adds (0,1), while the magnetic shift Dm adds (1,0). The companion readout is the ordered bounded word Z* D* Z D, with the star denoting the Hilbert space adjoint.

**Theorem 1.1 (Two characters from one cubic twist).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/CompanionChargeReadout.twist_readouts`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/CompanionChargeReadout.twist_readouts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every such H, b and label family and every supplied De and Dm with these shifts, Z cubed is the identity. The two literal words satisfy Xe=Z* De* Z De=C(1,0) and Xm=Z* Dm* Z Dm=C(0,1). Thus Xe reads magnetic charge and Xm reads electric charge. The proof derives Q(s+(0,1))-Q(s)=m and Q(s+(1,0))-Q(s)=e, rather than assuming either readout phase.

**Theorem 1.2 (Separate negative companion phases).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/CompanionChargeReadout.companion_commutators`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/CompanionChargeReadout.companion_commutators` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every delta=(delta_m,delta_e) and every supplied isometric companion transfer V that subtracts delta from the label, Xe V Xe* V*=chi(-delta_m) I and Xm V Xm* V*=chi(-delta_e) I. These are equalities of bounded operators on H. In particular a diagonal transfer delta=(sigma,sigma) has the same negative phase in both separate loops. The negative sign comes from the direction of the companion shift. No ground state or finite multiplicity restriction occurs.

**Theorem 1.3 (Joint nine-return Fourier projection).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/CompanionChargeReadout.joint_projector_certificate`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/CompanionChargeReadout.joint_projector_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every target s=(s_m,s_e), jointFourier is one ninth of the sum over j,k in ZMod 3 of chi(-(j s_m+k s_e)) C(1,0)^(j.val) C(0,1)^(k.val). It equals the whole-space diagonal sector projection, whose coefficient is one exactly when the label is s and zero otherwise. The theorem also proves self-adjoint idempotence and operator norm at most one. Substituting the two derived rotation words gives the same nine-return formula in Xe and Xm. At s=(-sigma,-sigma), the weight is chi(sigma(j+k)); the selecting sign for a general s remains negative. The sum uses Mathlib character orthogonality.

**Theorem 1.4 (Either preserved coordinate excludes a nonzero diagonal target).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/CompanionChargeReadout.one_axis_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/CompanionChargeReadout.one_axis_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let sigma be nonzero in ZMod 3, so sigma is one or two. Choose either the magnetic or the electric coordinate, and let E be the projection onto its coordinate-zero subspace. For every bounded operator A satisfying A E=E A, the exact compressed operator P(-sigma,-sigma) A P(0,0) is zero. Both coordinates of the target are nonzero, whereas the joint vacuum lies in E. Thus a transfer that preserves the other coordinate misses this target regardless of what it does to the first coordinate.

The construction formalizes the specified spectral labels, cubic twist and bounded shifts. It does not construct physical fields, identify the original Q134 attachment, prove a source-to-output intertwining, or evaluate an exterior-cap coefficient. Realizing the inputs on that carrier is a separate obligation. The finite character method is classical; no literature novelty is claimed.

## References

- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/CompanionChargeReadout.companion_commutators`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/CompanionChargeReadout.joint_projector_certificate`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/CompanionChargeReadout.one_axis_obstruction`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/CompanionChargeReadout.twist_readouts`
- Dependency: [D5/S3/VertexAlgebra/TwistedGround/FiniteMode/BoundedStressFilters](BoundedStressFilters.md)
