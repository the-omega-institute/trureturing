# Pair parities and signed four-cycles

## Abstract

Which antipodal exposure cuts attain the sharp boundary bound?

Record a subset of routes on the binary exposure cube and place a sign of plus one on the selected vertices, minus one on the others. The directed boundary counts each crossing edge twice. A nonempty antipodally invariant subset containing at most half the cube has a sharp cut when its directed boundary is four times its cardinality.

**Theorem 1.1 (Classifying the sign of a sharp cut).**

$$cutLaw(e, measured(e))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/FoldedCubeSharpCuts.folded_cube_sharp_cuts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cut is sharp exactly when all Walsh coefficients of its sign outside degree two vanish. In that case it occupies half the cube. Either its sign is a single two-coordinate parity multiplied by a sign, or it is half the sum of four signed pair parities. In the second case the four pairs form a simple cycle on four active coordinates and the product of the four coefficient signs is negative.

For an antipodally invariant set A in a cube of N vertices, the directed boundary is at least 8|A|(1 − |A|/N). Equality in this density bound means that the centered indicator has Walsh support entirely in degree two. The two opposite vertices 000 and 111 in the three-cube attain this bound with 12 directed crossings at one-quarter volume. For nonempty A of at most half volume, equality at the threshold of four times its cardinality forces half volume as well as equality in the density bound. A mixed difference in two coordinates isolates a coefficient of the sign function and forces it onto the half-integer grid. Parseval leaves room for one unit coefficient or four half coefficients. In the latter case Booleanity forces the product of the four signed terms to be negative at every vertex. Comparing the origin to each single flip gives even incidence at every coordinate. The four distinct pairs therefore form the stated cycle.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/FoldedCubeSharpCuts.folded_cube_sharp_cuts`
- Dependency: [D5/S3/Geometry/UnitQuaternions/NoisyPuncturedParity](NoisyPuncturedParity.md)
