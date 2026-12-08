# The Bell correlation tetrahedron and its ordered sector

## Abstract

The Bell correlation tetrahedron and its ordered sector.

**Theorem 1.1 (The positive concurrence plane).**

$$c>0\implies(physical\land C=c\land p(0)=maxWeight)\iff(x\ge c\land y\ge c\land z\ge c\land x+y+z=1+2c)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Slice.corner_slice_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The distinguished Bell weight exceeds one half. Its prescribed value fixes the sum of the reflected correlations, and nonnegativity of the remaining three weights gives the three side inequalities.

**Theorem 1.2 (The four weights on the plane).**

$$x+y+z=1+2c\implies p=((1+c)/2,(z-c)/2,(x-c)/2,(y-c)/2)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Slice.corner_weights` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Substitution of the fixed coordinate sum gives the individual weights in Bell order.

**Theorem 1.3 (The ordered triangle).**

$$p\in ordered(c)\iff A\le u\le B\land0\le v\le3(u-A)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Slice.ordered_iff_rotate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The orthogonal change of coordinates takes the three sides of the ordered region to the base, the sloping side and the vertical line at the right endpoint.

**Theorem 1.4 (Area of the ordered sector).**

$$c<1\implies V(ordered(c))=(1-c)^2/12$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Slice.volume_ordered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The determinant of the orthogonal map has absolute value one. Integrating the linear height gives the ordered area.

**Theorem 1.5 (Permutation-invariant area).**

$$V(I(S,E))=6V(I(ordered(c),E))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Slice.volume_slice_inter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write I for set intersection. For permutation-invariant measurable E, the six coordinate orderings cover its intersection with the slice S. The affine permutations preserve planar area, and two sectors can intersect only on lines of measure zero.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Slice.corner_slice_iff`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Slice.corner_weights`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Slice.ordered_iff_rotate`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Slice.volume_ordered`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Slice.volume_slice_inter`
- Dependency: [D5/S3/Quantum/Entanglement/BellDiagonalCHSH/DiskTriangle](DiskTriangle.md)
- Dependency: [D5/S3/Quantum/Information/EntanglementDistanceBellDiagonalRefutation](../../Information/EntanglementDistanceBellDiagonalRefutation.md)
