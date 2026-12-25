# Finite owner-incidence covers and sparse residual locality

## Abstract

Finite owner-incidence covers and sparse residual locality.

**Theorem 1.1 (Occurrence-weighted square sum equals the edge-degree weighted square sum).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/FiniteCoverLocality.incidence_weighted_square`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/FiniteCoverLocality.incidence_weighted_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The identity counts every occurrence, even when a tetrahedron has repeated edge owners. The sum over local occurrences therefore has the exact owner-degree weights.

**Theorem 1.2 (Sheet permutations induce an explicit equivalence of owner stars).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/FiniteCoverLocality.fibreEquiv`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/FiniteCoverLocality.fibreEquiv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A separate permutation may be assigned to each occurrence when constructing the lifted owner incidence. Projection to the base occurrence on a fixed lifted owner fibre is an equivalence, whose inverse uses the inverse sheet permutation. The incidence construction is not a theorem that arbitrary permutations glue tetrahedral faces compatibly.

**Theorem 1.3 (The base occurrence angles have exactly the same sum in every lifted owner star).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/FiniteCoverLocality.cone_star_lift`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/FiniteCoverLocality.cone_star_lift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pulling the occurrence-angle function back from the base leaves every lifted owner sum unchanged by the fibre equivalence. In particular, a supplied base sum of two pi is preserved. Genuine geometric realizability of the complete lift requires additional compatible face gluing.

**Theorem 1.4 (Sparse contractive residuals have exponentially localized response).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/FiniteCoverLocality.residual_locality_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/FiniteCoverLocality.residual_locality_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a supplied finite residual equation x equals b plus Kx, assume K vanishes outside the given adjacency relation, every absolute row sum is at most q in [0,1), and the forcing magnitude is bounded by B and vanishes off the source. At an owner whose first n backward propagation layers miss the source, the magnitude is at most q to the n times B divided by one minus q. The absolute row-sum condition is a hypothesis, not a numerical certificate for the hyperideal carrier or an unconditional co-volume Hessian statement.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/FiniteCoverLocality.cone_star_lift`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/FiniteCoverLocality.fibreEquiv`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/FiniteCoverLocality.incidence_weighted_square`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/FiniteCoverLocality.residual_locality_bound`
