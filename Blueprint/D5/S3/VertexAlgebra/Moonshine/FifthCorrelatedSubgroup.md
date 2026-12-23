# The fifth correlated coordinate subgroup

## Abstract

The fifth correlated coordinate subgroup

Work in the actual field F₄=GaloisField 2 2, with the root ω supplied by ThreeBLocalCover. Put a=(1,1,0,0,0), u=(0,1,1,ω,ω), and v=(1,0,ω,1,ω). The subspace W consists of triples wᵢ=αu+βv+mᵢa with Σmᵢ=0. The parity plane E consists of binary triples with even sum. D is the subgroup of the genuine cube (V⋊F₂)³ whose vectors lie in W and parities lie in E. S is its full preimage under the product of the existing vectorParity homomorphisms from the genuine local central covers. No new abstract group law is imposed.

**Theorem 1.1 (The moved pair).**

Lean statement: `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.moved_pair`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.moved_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every deleted word w and binary parity e, tᵉw=w+eℓ(w)a. The binary scalar is mapped into F₄ by its algebra map. The proof checks only the two binary parities and five vector coordinates.

**Theorem 1.2 (Even swaps preserve correlation).**

Lean statement: `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.even_action_preserves`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.even_action_preserves` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every coordinate has the same ℓ-value α+β. An even simultaneous swap changes mᵢ to mᵢ+eᵢ(α+β), so the sum remains zero. This explicitly constructs the new correlation parameters and proves invariance of W. Additive and scalar closure make W a submodule; invariance supplies multiplication and inverse closure for the actual subgroup D.

**Theorem 1.3 (The full preimage projection).**

Lean statement: `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.q_surjective`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.q_surjective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The homomorphism q:S→D is the restriction of the product of vectorParity. Coordinatewise zero-center lifts give its surjectivity.

**Theorem 1.4 (The actual kernel).**

Lean statement: `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.kernel_properties`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.kernel_properties` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every element of the kernel of q commutes with every element of S and has square one. These facts follow coordinatewise from the actual local cover kernel theorem, and restrict to every subgroup of S.

**Theorem 1.5 (The two quotient squares).**

Lean statement: `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.quotient_square`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.quotient_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Define d by the vector triple (u,u,u) and parity 110, and d′ by (u+ωa,u,u+ωa) with the same parity. Their correlation parameters are (α,β,m)=(1,0,(0,0,0)) and (1,0,(ω,0,ω)). Both squares are the zero-parity vector triple (a,a,0).

**Theorem 1.6 (Fourth powers of every lift).**

Lean statement: `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.arbitrary_lift_fourth`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.arbitrary_lift_fourth` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every lift of either d or d′ in the actual cover cube has fourth power c=((0,1,0,0),(0,1,0,0),1), using the local coordinate order (vector,z,k,parity). The existing local_fourth_power formula removes all central choices; the remaining calculation uses ℓ(u)=ℓ(u+ωa)=1 and the parity 110. It does not enumerate S.

**Theorem 1.7 (The common ambient fourth power).**

Lean statement: `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.common_fourth_properties`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.common_fourth_properties` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicitly defined c is nonidentity, has square one, and projects to the identity in the quotient cube. In particular the actual lifts have a nonzero fourth power.

**Theorem 1.8 (A commutator inside D).**

Lean statement: `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.witness_commutator`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.witness_commutator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let h have diagonal vector ωu and parity 000, and let p have zero vectors and parity 101. Both are constructed as elements of D. The exact identity is d′d⁻¹=hph⁻¹p⁻¹. Its vector difference is (ωa,0,ωa); the ratio orientation is d′d⁻¹.

**Theorem 1.9 (Identical binary characters).**

Lean statement: `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.same_binary`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.same_binary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Mapping the explicit commutator to the multiplicative form of any additive commutative coefficient group kills the ratio. Thus every binary character has the same value on d and d′; the proof in fact needs no exponent-two restriction on the character.

**Theorem 1.10 (Surjective partial preimages).**

Lean statement: `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.partial_preimage_lifts`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.partial_preimage_lifts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any subgroup R of S whose restriction of q surjects onto D, choose lifts of d,d′ in R. The universal ambient fourth-power calculation proves equal fourth powers in R, with the same ambient value c, projecting to the identity in D. R need not contain the whole central kernel.

**Theorem 1.11 (Conditional nonvanishing of an actual class).**

Lean statement: `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.partial_preimage_nonvanishing`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.partial_preimage_nonvanishing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let M be any additive commutative group and z an actual degree-three cocycle of Mathlib's trivial integer representation of D on M. Suppose its inhomogeneous three-cochain f is normalized and its length-four cyclic evaluations at d and d′ are unequal. For every surjective partial preimage R, inflation of the class of z along q restricted to R is nonzero in Mathlib's actual third group cohomology. The proof constructs the lifts in R, restricts kernel centrality and exponent two, and applies the merged obstruction. For S itself the same conclusion follows directly using q and its surjectivity. All cover hypotheses are derived from the explicit coordinate construction.

No Monster embedding, Moonshine class descent, normalized Moonshine cocycle, or unequal evaluation of such a cocycle is proved here. The proposed coefficient pair (2,0) in H⁴(C₄,ℤ), and its conversion to actual bar evaluations, require separate realization and descent evidence. The conditional theorem never supplies those premises. Four-slot escape registration is not part of this worker delivery.

## References

- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.arbitrary_lift_fourth`
- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.common_fourth_properties`
- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.even_action_preserves`
- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.kernel_properties`
- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.moved_pair`
- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.partial_preimage_lifts`
- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.partial_preimage_nonvanishing`
- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.q_surjective`
- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.quotient_square`
- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.same_binary`
- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/FifthCorrelatedSubgroup.witness_commutator`
- Dependency: [D5/S3/HomologicalAlgebra/CentralInflationObstruction](../../HomologicalAlgebra/CentralInflationObstruction.md)
- Dependency: [D5/S3/VertexAlgebra/Moonshine/ThreeBLocalCover](ThreeBLocalCover.md)
