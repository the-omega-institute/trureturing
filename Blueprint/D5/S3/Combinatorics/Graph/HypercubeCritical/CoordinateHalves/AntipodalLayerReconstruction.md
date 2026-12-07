# Antipodal layer reconstruction in characteristic two

## Abstract

Antipodal layer reconstruction in characteristic two

**Theorem 1.1 (Reconstruct the second shore from the first).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/AntipodalLayerReconstruction.crown_equations_iff_reconstruct`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/AntipodalLayerReconstruction.crown_equations_iff_reconstruct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Index the paired layers by an even finite set. Let B be an additive involution on a group of exponent two. The crown equations say that applying B to a layer gives the sum of the opposite layers other than its antipode.

If z is the sum of the first-shore words, the equations hold exactly when bᵢ = B(aᵢ + z) for every pair. The sum of the second-shore words is B(z) because the even number of copies of z cancels.

**Theorem 1.2 (Pair differences in the local graph).**

Lean statement: `D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/AntipodalLayerReconstruction.complementary_layer_differences`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/AntipodalLayerReconstruction.complementary_layer_differences` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With four pairs, the first two pairs have difference (d, B(d)), where d = a₀ + a₁. The remaining two have difference (z + d, B(z + d)). The total first-shore sum z therefore relates both differences.

In the nine-cube application, three fixed axes index the layers. Each even vertex of the three-cube is adjacent to every odd vertex except its antipode. On the other six coordinates, B is the identity plus binary cube adjacency. In the equal-cost case, each difference has weight at most the sum of the weights of its two constituent pairs. One can require both differences to occur in the short local code before reconstructing compatible layer pairs.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/AntipodalLayerReconstruction.complementary_layer_differences`
- Truth anchor: `D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/AntipodalLayerReconstruction.crown_equations_iff_reconstruct`
