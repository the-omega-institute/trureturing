# Signed Gram tests do not identify fixed raw-site parity

## Abstract

Signed Gram tests do not identify fixed raw-site parity

**Theorem 1.1 (A single site sign flip preserves the Gram tests while changing kernel parity).**

Lean statement: `D5/S3/Quantum/FourierCircuit/SiteSignParityObstruction.paired_heron_bell_cannot_distinguish_fixed_parity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/SiteSignParityObstruction.paired_heron_bell_cannot_distinguish_fixed_parity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Simultaneously flip one raw site in each of three four-site Grams. At every edge, the signed Heron deficit pair is unchanged or exchanged, and all three Bell trace gates retain their values. An actual parity-stable kernel supported on both matched pairs is transported to a kernel with opposite parity responses on those pairs. Thus this Gram relaxation cannot separate the two fixed sign gauges whenever the stated input exists; the result does not supply a simultaneously feasible triple or lift a sign flip to the full Born phase data.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/SiteSignParityObstruction.paired_heron_bell_cannot_distinguish_fixed_parity`
