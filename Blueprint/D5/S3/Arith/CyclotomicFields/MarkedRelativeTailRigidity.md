# Exact marked relative-tail image and parity cutoff

## Abstract

Fixed marked polynomial rigidity in the relative anti-ray class model

**Theorem 1.1 (Existing exact commuting additive maps intertwine ordinary orbit words).**

Lean statement: `D5/S3/Arith/CyclotomicFields/MarkedRelativeTailRigidity.orbit_intertwine`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/MarkedRelativeTailRigidity.orbit_intertwine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An additive map commuting with the rotation intertwines each finite ordinary signed orbit word with the orbit word of the mapped generator. This already frozen statement and proof are exposed in place for the exact relative reflection lattice and Cayley composition consumers, whose single-term orbit words recover the required power commutation.

**Theorem 1.2 (A fixed cyclic marked polynomial equates the p-image with the Cayley-depth image and forces odd-depth deletion).**

Lean statement: `D5/S3/Arith/CyclotomicFields/MarkedRelativeTailRigidity.marked_relative_tail_rigidity`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/MarkedRelativeTailRigidity.marked_relative_tail_rigidity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a cyclic relative additive class model, the normalized generator has the ordinary even reflection and the mark is a fixed polynomial p U plus Y to depth d times V, with invertible factors commuting with rotation. The protected orbit augmentation and actual inverse-rotation Cayley anticommutation imply equality of the two additive images. When d is odd, reflection forces the image of the generator to lift one further Cayley step; the cyclic orbit generator and nilpotence then force the entire p-multiple augmentation to vanish. The arithmetic identification of this finite model with an actual anti-ray class norm kernel, polynomial unit decomposition, primitive length profile, and ordinary integral-unit index remain separately written, not native number-field formalizations.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/MarkedRelativeTailRigidity.marked_relative_tail_rigidity`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/MarkedRelativeTailRigidity.orbit_intertwine`
- Dependency: [D5/S3/Arith/CyclotomicFields/OrdinaryGoldenGenus](OrdinaryGoldenGenus.md)
