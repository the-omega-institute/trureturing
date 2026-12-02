# Capped conical collapse

## Abstract

Relative elementary collapse of a capped conical attachment

**Theorem 1.1 (A capped conical attachment collapses onto the old complex).**

Lean statement: `D5/S3/Geometry/RelativeCollapse/CappedConicalCollapse.exists_sequence`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/RelativeCollapse/CappedConicalCollapse.exists_sequence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the incoming block contain a core closed under adjoining an apex. A support contains the apex and all common vertices. For every incoming face, adjoining the apex to its intersection with the support gives an old face.

Every incoming face outside the core contains a mark absent from the old complex and the core. The incoming cofaces of each mark lie in its cap, and no cap contains another cap's mark. Each cap has a pivot outside its mark.

Toggle each cap's pivot along the exterior faces containing its mark. This collapses the union to the old complex together with the core. Then toggle the common apex on the exterior core faces. The augmented trace condition ensures that erasing the apex leaves a nonempty exterior face. Composing the two sequences collapses the union onto the old complex.

## References

- Truth anchor: `D5/S3/Geometry/RelativeCollapse/CappedConicalCollapse.exists_sequence`
- Dependency: [D5/S3/Geometry/RelativeCollapse/RelativeExteriorCollapse](RelativeExteriorCollapse.md)
