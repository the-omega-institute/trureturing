# A held-out clock at the center of a harmonic square

## Abstract

Four alternating corner rates of a square exclude every single flat sign preparation at its center when coherence is positive.

**Definition 1.1 (Eight signs).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/HarmonicClockCenterRefutation.Seed`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/HarmonicClockCenterRefutation.Seed` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The first two arguments fix the first and third qubits. The last argument selects the middle qubit. Each Boolean value encodes a sign.

**Definition 1.2 (The four principal blocks).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/HarmonicClockCenterRefutation.block`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/HarmonicClockCenterRefutation.block` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In the flat signed state, pinching at rate η changes the outer product ssᵀ/8 into (ηI + (1−η)ssᵀ)/8. Holding the two spectator bits fixed selects one two-by-two principal block.

**Definition 1.3 (The calibrated population).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/HarmonicClockCenterRefutation.rate`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/HarmonicClockCenterRefutation.rate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The zero-outcome row of the middle-qubit gate (3Z + 4X)/5 has entries 3/5 and 4/5. Contract this row with each block, sum the four outcomes and double the probability to obtain q. An agreeing sign pair contributes +1 to the sum of pair products and a disagreeing pair contributes −1.

**Definition 1.4 (The geometric prior).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/HarmonicClockCenterRefutation.profile`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/HarmonicClockCenterRefutation.profile` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The profile is c + lx + my + A(x²−y²) + 2Bxy. Averaging its four values at the square corners cancels every term except c, its value at the center.

**Definition 1.5 (Can one center preparation fit?).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/HarmonicClockCenterRefutation.claim`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/HarmonicClockCenterRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Choose any linearly ordered field and 0 ≤ η < 1. At corners with equal coordinate signs use aligned pairs, and at the other corners use opposite signs in each pair. The claim asks whether some field, rate, five profile coefficients and single center preparation satisfy q² = 1−H at all five sites.

**Theorem 1.6 (The center lies in a gap).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/HarmonicClockCenterRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Clock/HarmonicClockCenterRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Put δ = 24(1−η)/25. The two extreme corner rates are 1+δ and 1−δ, so the square requires a center rate whose square is 1+δ². The four sign products allow only 1−δ, 1−δ/2, 1, 1+δ/2 and 1+δ. For 0 < δ ≤ 24/25 the required positive rate lies strictly between 1 and 1+δ/2. At full pinching each rate becomes 1 and the zero profile fits. The five-site test assumes a common calibration and a quadratic profile. It concerns single sign preparations.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Clock/HarmonicClockCenterRefutation.Seed`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/HarmonicClockCenterRefutation.block`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/HarmonicClockCenterRefutation.claim`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/HarmonicClockCenterRefutation.profile`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/HarmonicClockCenterRefutation.rate`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/HarmonicClockCenterRefutation.result`
