# Radiation acoustic entropy

## Abstract

The entropy differential for a radiation fluid gives a positive quadratic form and a signed derivative on each rarefaction.

**Theorem 1.1 (Entropy differential and rarefaction sign).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/RadiationAcousticEntropy.acoustic_entropy_differential`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/RadiationAcousticEntropy.acoustic_entropy_differential` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The radiation law has pressure equal to one third of the rest energy density. Along a differentiable primitive curve of positive density and subluminal velocity, the entropy differential pairs the derivative of normal energy and momentum with the covector whose components are minus A and A times velocity. Here A is three quarters times the rest density to the power minus one quarter times the Lorentz factor.

In log-density and rapidity increments r and u, the derivative of this covector paired with the energy-momentum increment equals A times the rest density times the normalized quadratic. Completing the square shows strict positivity for any nonzero pair of increments.

For nonnegative rapidity increment, taking r equal to either sign times four over the square root of three times u gives a nonnegative derivative of the momentum covector, with the opposite sign multiplying the velocity in its coefficient. This is the local sign used in the curved-cusp estimate. [Curved cusp volume-clock transfer](https://github.com/the-omega-institute/trureturing-experiments/issues/2814)

## References

- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/RadiationAcousticEntropy.acoustic_entropy_differential`
