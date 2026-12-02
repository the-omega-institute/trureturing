# The canonical absolute projection constant

## Abstract

Evaluation on the real dual unit ball gives an isometric embedding into the supremum norm.

**Theorem 1.1 (Transfer of a bounded projection).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/ProjectionConstant.exists_projection_transfer`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/ProjectionConstant.exists_projection_transfer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Extend each coordinate functional by Hahn–Banach with its norm preserved. The extensions assemble into a contractive map into the supremum norm space. Compose with the original projection and transport its range through the two isometries.

**Theorem 1.2 (Comparison with arbitrary superspaces).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/ProjectionConstant.relProjConst_le_absProjConst`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/ProjectionConstant.relProjConst_le_absProjConst` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In finite dimension every isometric copy has a bounded projection. The infimum of projection norms in the dual-ball superspace bounds all relative projection constants above.

**Theorem 1.3 (Other supremum norm realizations).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/ProjectionConstant.absProjConst_eq_relProjConst_lp`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/ProjectionConstant.absProjConst_eq_relProjConst_lp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Transferring projections in both directions identifies the relative constant of any isometric embedding into a supremum norm space of bounded real functions with the canonical value.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/ProjectionConstant.absProjConst_eq_relProjConst_lp`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/ProjectionConstant.exists_projection_transfer`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/ProjectionConstant.relProjConst_le_absProjConst`
