# Capped conical traces

## Abstract

Extending a categorical partition across a capped conical trace

**Theorem 1.1 (A capped conical trace extends both colour classes).**

Lean statement: `D5/S3/Topology/StableCategory/CappedConicalTrace.extends_categorical_partition`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedConicalTrace.extends_categorical_partition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

The shared support contains the common vertices and an apex for the incoming core. The core contains all incoming singletons, and adjoining the apex to the intersection of any incoming face with the support gives an old face. Each face outside the core contains a mark absent from the old complex. Each mark is contained in its cap, all its incoming cofaces lie in that cap, and no cap contains another cap's mark. Each cap is connected by ambient face comparisons to every ambient face.

The old blue class is lower, lies in the old face poset, contains every old singleton and is categorical, as is its old complement. Extend blue by the new core faces with blue augmented traces. Blue contracts by adjoining the apex and then taking the trace. On red, raise each marked face to its cap. Caps with blue augmented traces give separate comparison components. All other new red images move down to their nonempty raw traces and then up to old red augmented traces.

Blue is lower and lies in the union. Blue and its complement in the union are both categorical, both restrict exactly to the old colour classes, and every singleton in the union is blue.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/CappedConicalTrace.extends_categorical_partition`
- Dependency: [D5/S3/Topology/StableCategory/DynamicConeTrace](DynamicConeTrace.md)
- Dependency: [D5/S3/Topology/StableCategory/RelativeRedContraction](RelativeRedContraction.md)
