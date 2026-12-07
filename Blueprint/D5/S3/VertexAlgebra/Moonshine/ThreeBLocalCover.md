# The local 3B coordinate cover

## Abstract

The local 3B coordinate cover

Let K be a characteristic-two field with its algebra over F₂. Use the deleted five-coordinate vector space V and swap its first two entries by t. The quotient is the actual semidirect product V ⋊ F₂. Put ℓ(v)=v₀+v₁, η(v)=v₀v₁, cq(v,w)=Σᵢ<ⱼ vᵢwⱼ and cf(v,w)=Tr(K/F₂)(ωΣᵢ vᵢwᵢ²). The parameter ω is arbitrary for the group construction and power theorem; the four-element specialization uses a root of X²+X+1 in Mathlib's GaloisField 2 2.

**Theorem 1.1 (The explicit cocycle).**

Lean statement: `D5/S3/VertexAlgebra/Moonshine/ThreeBLocalCover.center_cocycle_identity`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/ThreeBLocalCover.center_cocycle_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For labels d=(v,e), h=(w,r), the central cocycle is (cq(v,tᵉw)+eη(w), cf(v,tᵉw)+er). Its identity follows from bilinearity, the η coboundary of cq under t, invariance of cf, and the binary carry identity. The proof expands coordinate polynomials and the eight parity triples, without enumerating vectors or group elements.

**Theorem 1.2 (The group law).**

Lean statement: `D5/S3/VertexAlgebra/Moonshine/ThreeBLocalCover.coordinate_mul`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/ThreeBLocalCover.coordinate_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In coordinates (v,z,k,e), multiply by (w,z′,k′,r) to obtain (v+tᵉw, z+z′+eη(w)+cq(v,tᵉw), k+k′+cf(v,tᵉw)+er, e+r). The Group instance is proved from the explicit cocycle, including inverses.

**Theorem 1.3 (The vector-parity quotient).**

Lean statement: `D5/S3/VertexAlgebra/Moonshine/ThreeBLocalCover.vectorParity_surjective`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/ThreeBLocalCover.vectorParity_surjective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every quotient label has the zero-center lift (v,0,0,e). The projection is a group homomorphism for the constructed multiplication.

**Theorem 1.4 (Surjection and kernel).**

Lean statement: `D5/S3/VertexAlgebra/Moonshine/ThreeBLocalCover.vectorParity_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/ThreeBLocalCover.vectorParity_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The projection to V ⋊ F₂ is surjective by the zero-center section. Its kernel consists exactly of (0,z,k,0); all these elements are central and square to the identity.

**Theorem 1.5 (The canonical transposition).**

Lean statement: `D5/S3/VertexAlgebra/Moonshine/ThreeBLocalCover.lift_transposition_square`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/ThreeBLocalCover.lift_transposition_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The canonical pure transposition (0,0,0,1) squares to τ=(0,0,1,0), which is nonidentity and has square one. The er term in the actual multiplication is essential to this identity.

**Theorem 1.6 (Universal fourth powers).**

Lean statement: `D5/S3/VertexAlgebra/Moonshine/ThreeBLocalCover.local_fourth_power`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/ThreeBLocalCover.local_fourth_power` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every element (v,z,k,e) has fourth power (0, eℓ(v)², 0, 0), independently of its two central coordinates. For e=0 its square is already central. For e=1 the square has vector ℓ(v)(1,1,0,0,0), whose cq diagonal is ℓ(v)² and whose trace diagonal is zero. This gives the group foundations for comparing all lifts of the two fifth-orbit witnesses; the correlated subgroup and class evaluations are further tasks.

**Theorem 1.7 (The exact F₄ trace orientation).**

Lean statement: `D5/S3/VertexAlgebra/Moonshine/ThreeBLocalCover.binary_path_formula`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Moonshine/ThreeBLocalCover.binary_path_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the actual field GaloisField 2 2, the chosen ω satisfies ω²+ω+1=0, with existence proved from the field's cardinality. Writing x=A+ωB and y=C+ωD for binary A,B,C,D, the scalar trace is Tr(ωxy²)=AC+BD+BC. Summing this identity gives the literal binary cocycle used in the coordinate replay; its orientation is BC, rather than AD.

The construction formalizes the coordinate presentation, not its embedding in the Monster. The source-bound realization argument uses the 3B centralizer, the transposition fibre and normalization of its central correction. Those bridges, Moonshine class descent and anomaly coefficients are not conclusions of this module. The four-slot escape registration remains unfinished.

## References

- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/ThreeBLocalCover.binary_path_formula`
- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/ThreeBLocalCover.center_cocycle_identity`
- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/ThreeBLocalCover.coordinate_mul`
- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/ThreeBLocalCover.lift_transposition_square`
- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/ThreeBLocalCover.local_fourth_power`
- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/ThreeBLocalCover.vectorParity_kernel`
- Truth anchor: `D5/S3/VertexAlgebra/Moonshine/ThreeBLocalCover.vectorParity_surjective`
- Dependency: [D5/S3/VertexAlgebra/Moonshine/QuaternionFourierWitness](QuaternionFourierWitness.md)
