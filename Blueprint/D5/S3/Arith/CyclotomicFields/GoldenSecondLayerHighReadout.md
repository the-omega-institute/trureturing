# High fundamental Laurent readout

## Abstract

GoldenSecondLayerHighReadout

**Theorem 1.1 (Leading translation isolates the high coefficient).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenSecondLayerHighReadout.high_convolution_coefficient`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenSecondLayerHighReadout.high_convolution_coefficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a supplied coefficient vector L monic at w, supported on multiples of p with every other nonzero coefficient a satisfying a+m at most w, and a coefficient vector D vanishing above m, the literal negative convolution of L with D(X^p)-D(X) has coefficient D(i-w) at every index i>w not divisible by p. This uses the stated support conditions, without assuming or proving them for a cyclotomic polynomial.

**Theorem 1.2 (One positive multiple remains above half the cutoff).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenSecondLayerHighReadout.high_divisor_readout`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenSecondLayerHighReadout.high_divisor_readout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the actual protected Laurent divisor readout, when the zeroth coefficient vanishes and 0<i<d with d at most 2i, the readout is exactly i times the coefficient at i. No polynomial or primality hypothesis is needed for this finite sum identity.

**Theorem 1.3 (Exact high fundamental row of the Frobenius-difference convolution).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenSecondLayerHighReadout.high_frobenius_divisor_readout`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenSecondLayerHighReadout.high_frobenius_divisor_readout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Combining the actual protected divisorReadout with the leading-translation identity under the explicit monic, support, cutoff and zero-coefficient hypotheses proves the exact value i times D(i-w). This is the finite convolution/readout core of the conditional second-layer conductor criterion. The reciprocal cyclotomic support computation, normalized logarithmic congruences, triangular lifting and census, and the number-field attachment remain written arithmetic, not native conclusions of this module.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenSecondLayerHighReadout.high_convolution_coefficient`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenSecondLayerHighReadout.high_divisor_readout`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenSecondLayerHighReadout.high_frobenius_divisor_readout`
- Dependency: [D5/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor](GoldenLaurentNormConductor.md)
