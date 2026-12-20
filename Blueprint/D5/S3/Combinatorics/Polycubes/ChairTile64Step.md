# Six-Neighbor Readout of a Tile Word

## Abstract

A masked word update agrees with the scalar neighborhood update on a four-by-four-by-four tile.

**Theorem 1.1 (Every output bit agrees with the scalar voxel update).**

$$\forall (w : \operatorname{BitVec}\left(64\right)), \forall (f : \operatorname{BitVec}\left(64\right)), \forall (i : \operatorname{Fin}\left(64\right)), \operatorname{getLsbD}\left(\operatorname{step}\left(w, f\right), i\right) = \operatorname{voxelStep}\left(w, f, i\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ChairTile64Step.read_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The words w and f mark wall sites and lit sites, respectively. The index i is zero-based with the x coordinate varying fastest, then y, then z. The word update joins the unchanged field with its six masked shifts and clears the wall bits. The scalar rule reads the same site and the face neighbors inside the tile, then clears the destination if it is a wall. Reading through each shift changes the source index by one, four, or sixteen. The five masks and the zero fill of the unsigned right shift give exactly the coordinate conditions for the six incoming neighbors.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ChairTile64Step.read_step`
