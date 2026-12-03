# Separated eligible layers in a phase sweep

## Abstract

How many cube addresses can a common phase sweep place on two target levels?

The phases lie in the circle ℝ/ℤ, so target equalities are modulo one. At Hamming weight k the predicted phase is a+(s+k)z, where s is a starting index. An eligible weight predicts zero or z. Define M as the number of eligible addresses on the m-bit cube, with a new bit repeating the lower-dimensional sweep at adjacent starting indices. Write H for the condition that z, 2z, 3z and 4z are nonzero. Write W when all eligible weights between zero and m differ by at most one.

**Theorem 1.1 (Eight active bits rule out a strict majority).**

$$H \implies (8 \le m \implies M \le 127 \cdot 2^{m-8}) \land (2^{m} < 2M \implies m \le 7 \land W)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/SeparatedPhaseBinomialLayers.phase_layer_concentration` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If weights k and k+d are eligible, subtraction gives dz equal to −z, zero or z. For d=2 or 3 this would annihilate one of the first four positive multiples. The eligible layers in any nine-weight window therefore avoid differences two and three. The fourth multiple matters. Take z=1/4 and starting index zero. At origin zero the eight-bit weights 0, 1, 4, 5 and 8 give 1+8+70+56+1=136 eligible addresses. At origin z the seven-bit weights 0, 3, 4 and 7 give 1+35+35+1=72. These weights span seven despite a strict majority.

The eight-bit multiplicities from weight zero through eight are 1, 8, 28, 56, 70, 56, 28, 8, 1. Inspect the center at weights 3, 4 and 5. If 3 and 4 occur, the forbidden gaps leave only 8 as an additional possible weight. This gives 56+70+1=127. The reflected case gives the same sum, and the other central choices give smaller bounds. Contrast of order five with origin −3z attains 127. In dimension zero the sole layer already has diameter zero. In dimensions one through seven, pairing along a Boolean coordinate bounds a sweep with no adjacent eligible weights by half. A strict majority in these positive dimensions therefore contains a pair a,a+1. Each other eligible weight is at most a−4 or at least a+5. Through seven bits, whenever this envelope has room for another weight its binomial mass is at most half. Fixing every bit outside a chosen eight-bit slice propagates the upper bound to all higher dimensions.

For a two-level affine fit with more than half its assigned roles matched, a double-hit edge in each coordinate forces slopes zero or ±z. Complementing the bits with negative slopes and removing inactive bits leaves this phase sweep. The theorem bounds the eligible addresses in that reduced sweep. A further comparison with the assigned roles determines the actual matches.

## References

- Truth anchor: `D5/S3/Observer/Conditioning/SeparatedPhaseBinomialLayers.phase_layer_concentration`
