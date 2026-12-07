# Inverse error for a shared orientation

## Abstract

How much can two input laws differ when their two-exposure reports agree up to a measured error?

A finite probe alphabet comes with a calibrated involution. Draw two independent samples from a probability law. A single fair wiring bit acts on both samples, either preserving both labels or reflecting both. The observed matrix gives the resulting probability of every ordered pair. Total variation distance is half the sum of the absolute differences of the probabilities.

**Theorem 1.1 (The shared report has a square-root inverse bound).**

$$stabilityLaw(W, read(W))$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/SharedWiringStability.shared_wiring_stability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If two observed pair laws have total variation distance δ, then one of the two global orientations makes the input laws differ by at most δ + √δ. The same bound applies to every finite alphabet and every calibrated involution.

The first marginal bounds the distance between the symmetric parts by δ. Subtract the reflection of the observed difference in its first coordinate and divide by two. This isolates the difference of the two outer squares of the antisymmetric parts. The four rectangles on which the signs of their sum and difference agree or disagree give a lower variation bound for the symmetrized tensor product. At least one global orientation therefore costs at most √δ in the antisymmetric part.

On two labels compare a fair coin with a coin whose positive probability is one half plus t, where t ranges from zero to one half. Their input distance, allowing a global swap, equals t. Their pair laws have distance 2t². As t decreases to zero this family defeats every fixed power bound with exponent greater than one half.

## References

- Truth anchor: `D5/S3/Observer/Conditioning/SharedWiringStability.shared_wiring_stability`
