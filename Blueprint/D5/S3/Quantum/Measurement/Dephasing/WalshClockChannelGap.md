# Fixed-channel approximation to Walsh spin-clock whitening

## Abstract

A fixed quantum channel attains the sharp trace-distance cost of Walsh clock whitening.

**Theorem 1.1 (Every positive fixed branch obeys the success-weighted lower bound).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/WalshClockChannelGap.walsh_clock_channel_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/WalshClockChannelGap.walsh_clock_channel_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the common product Walsh coordinates with two spin labels and four spectator labels. For a real pinching strength eta at most one, a single positive complex-linear map has a total success-weighted half trace-norm cost at least the gap times its trace on the identity. The gap is 3(eta/8−eta/[8(2−eta)]). The trace on the identity is the sum of the success weights. For 0<eta≤1 and positive total weight, the weighted result bounds the worst conditional trace distance. For a trace-nonincreasing success branch the weights are probabilities. Each of the three matching-spin, wrong-spectator diagonal entries is constrained by the input noise floor. Their projective tests cover the eight outputs three times.

**Theorem 1.2 (One fixed mixed-unitary channel attains the bound).**

Lean statement: `D5/S3/Quantum/Measurement/Dephasing/WalshClockChannelGap.walsh_clock_channel_attained`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Dephasing/WalshClockChannelGap.walsh_clock_channel_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every label and every eta in the closed unit interval, the attaining channel has half trace-norm error equal to the gap. The complete Kraus family mixes identity with probability one half and four binary Walsh shifts flipping the spin bit with probability one eighth each. The error is a difference of orthogonal positive diagonal operators. At eta=0 the target formula is understood algebraically.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/WalshClockChannelGap.walsh_clock_channel_attained`
- Truth anchor: `D5/S3/Quantum/Measurement/Dephasing/WalshClockChannelGap.walsh_clock_channel_lower`
- Dependency: [D5/S3/Quantum/Foundation/FiniteKrausChannel](../../Foundation/FiniteKrausChannel.md)
- Dependency: [D5/S3/Quantum/Foundation/FiniteTraceDistance](../../Foundation/FiniteTraceDistance.md)
