# Universal Coarsening of Octant Dilation

## Abstract

Full octant occupancy after wall-free six-neighbor dilation.

Each octant is a block of side length w in a cube of side length 2w. An initial voxel is lit exactly when its octant belongs to the source set S. A step preserves lit voxels and lights their face neighbors inside the cube. The block cost is w times the number of axes on which the octant labels differ.

**Theorem 1.1 (Full occupancy has an exact block-distance threshold).**

$$\forall (w : \mathbb{N}), 0 < w \Rightarrow \forall (S : \mathbb{B}^{3} \to Prop), \forall (n : \mathbb{N}), \forall (u : \mathbb{B}^{3}), (\forall (p : \mathbb{N}^{3}), \operatorname{inBlock}\left(w, u, p\right) \Rightarrow \operatorname{reached}\left(w, S, n, p\right)) \Leftrightarrow (\exists (v : \mathbb{B}^{3}), \operatorname{S}\left(v\right) \land \operatorname{blockCost}\left(w, u, v\right) \le n)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/OctantDilation.coarsen_reached_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A shortest coordinate path stays inside the cube. Hence a voxel is lit after n steps exactly when it is within Manhattan distance n of a seed. In each target block there is one outer corner whose distance to every source block is the block cost. The projection of any other target voxel onto that source block is at most that far away. For n equal to w, full occupancy therefore corresponds to one coarse tick.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/OctantDilation.coarsen_reached_iff`
