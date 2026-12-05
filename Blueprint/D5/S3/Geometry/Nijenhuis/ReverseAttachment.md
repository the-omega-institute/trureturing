# Reverse attachment at a simple zero-eigenvalue wall

## Abstract

Reverse attachment at a simple zero-eigenvalue wall.

**Theorem 1.1 (The ordered companion cotangent chart).**

Lean statement: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.roots_chart`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/ReverseAttachment.roots_chart` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Positive discriminant defines the ordered roots x>y. The companion coordinates are w=−x−y and z=xy. Pulling back the original cotangent coordinates and then applying the companion phase map recovers the entire original state.

**Theorem 1.2 (Recovery of the ordered separated coordinates).**

Lean statement: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.roots_companion`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/ReverseAttachment.roots_companion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For y<x, the discriminant square root of the companion configuration is x−y. Recovering the ordered roots and their cotangent coordinates gives the original separated state.

**Theorem 1.3 (The lifted field is continuously differentiable).**

Lean statement: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.liftedField_smooth`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/ReverseAttachment.liftedField_smooth` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a state with x>0 the analytic lifted Hamiltonian has a continuously differentiable canonical field, including through u=0.

**Theorem 1.4 (Uniqueness in the original physical time).**

Lean statement: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.originalSide_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/ReverseAttachment.originalSide_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A germ on a fixed side has original Hamiltonian and first-integral levels E and J. Its companion base point and tangential momentum tend to (−a,0,−p). For a>0 and c(0)>0, two such germs coincide near the endpoint. The proof uses the signed root as an independent variable and carries the original physical time as a dependent variable in the locally Lipschitz system.

**Theorem 1.5 (The change from outward parameter to physical time).**

Lean statement: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.outward_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/ReverseAttachment.outward_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplying the positive outward parameter by a nonzero time orientation sends its right-hand limit to the punctured physical-time limit.

**Theorem 1.6 (Both physical germs share a signed lift).**

Lean statement: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.reverse_attachment`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/ReverseAttachment.reverse_attachment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a>0, c(0)>0, P²=8c(0) and p²/2+c(a)/a=aE−J, the canonical lift supplies the unique germ on each original time side. The inverse of the integral clock preserves the side and has derivative 1/u² away from the wall. The construction works for both signs of P and for p=0.

**Theorem 1.7 (The wall energy equation is necessary).**

Lean statement: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.originalSide_wall_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/ReverseAttachment.originalSide_wall_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every original germ with these simple wall limits satisfies the same wall energy equation. The fold bounds the lifted normal momentum and preserves the second level in the limit.

## References

- Truth anchor: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.liftedField_smooth`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.originalSide_unique`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.originalSide_wall_energy`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.outward_tendsto`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.reverse_attachment`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.roots_chart`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.roots_companion`
