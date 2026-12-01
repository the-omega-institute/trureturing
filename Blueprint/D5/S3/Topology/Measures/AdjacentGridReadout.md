# Complex readout error under an adjacent mean-matched replacement

## Abstract

A local difference test determines the sharp replacement bound for a complex observable on the integer grid.

**Definition 1.1 (Uniform replacement error).**

Lean statement: `D5/S3/Topology/Measures/AdjacentGridReadout.AdjacentBound`

*Formalization.* `D5/S3/Topology/Measures/AdjacentGridReadout.AdjacentBound` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Choose an integer lower site k and a finite list of integer relative sites s. The nonnegative weights sum to one and their weighted mean relative site is t in [0,1]. Compare the complex weighted readout at k+s with weights 1-t and t at k and k+1. The magnitude of their difference must be at most C times the weighted mean of s(s-1).

**Theorem 1.2 (A sharp centered second-difference test).**

$$\forall f \in Z \to \mathit{Cplx},\; \forall C \in R,\; \operatorname{AdjacentBound}\left(f, C\right) \Leftrightarrow \left(\forall j \in Z,\; \left|f\left(j + 1\right) - f\left(j\right) - \left(f\left(j\right) - f\left(j - 1\right)\right)\right| \le 2 \cdot C\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/AdjacentGridReadout.adjacentBound_iff_second_difference` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtract the complex affine function interpolating the readout at k and k+1. Forward induction controls both the first-difference drift and the residual. At the nth step their bounds are 2nC and n(n-1)C. Running the same induction backward from k+1 establishes the residual bound on the left.

The two laws have the same mass and mean, so their affine contributions agree. The triangle inequality averages the residual bounds with the nonnegative weights. For the reverse implication, place half the mass on each neighbor of an arbitrary site j. The neighboring mixture has quadratic excess one. Its adjacent comparison is concentrated at j, so the error is half the magnitude of the centered second difference.

For the phase readout exp(i theta m), factoring out the central unit phase leaves 2 cos(theta) - 2. The sharp coefficient is therefore 1 - cos(theta). This phase computation applies the formally proved general criterion.

## References

- Truth anchor: `D5/S3/Topology/Measures/AdjacentGridReadout.AdjacentBound`
- Truth anchor: `D5/S3/Topology/Measures/AdjacentGridReadout.adjacentBound_iff_second_difference`
