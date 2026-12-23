# Quantitative critical logarithmic drift

## Abstract

The corrected three-row noise yields a negative logarithmic drift with an explicit reciprocal-square margin.

**Definition 1.1 (Free critical log multiplier).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalDrift.freeLogUnit`

*Formalization.* `D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalDrift.freeLogUnit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For axis i and acting row j, the free amplitude log multiplier in units of log 2 is 1 if i = j and −1/2 otherwise.

**Definition 1.2 (Corrected row noise).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalDrift.correctedNoise`

*Formalization.* `D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalDrift.correctedNoise` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For axis i, previous row p and next row j, the corrected noise is the free log unit of (i,p) minus four times the free log unit of (i,j), divided by three.

**Theorem 1.3 (Negative drift with a bounded correction).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalDrift.corrected_log_drift`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalDrift.corrected_log_drift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix any axis i and previous row p. For real a > 0 and y ≥ 4a, let the real correction u satisfy 0 ≤ u(j) ≤ a²/(48y) for every next row j. The row-weighted average of log(y + a ξ(i,p,j) + u(j)), with ξ the corrected noise, is at most log y − a²/(24y²).

The finite row moment bounds control the second-order term of the logarithm. The lower bound on y keeps its arguments positive and bounds the effect of the corrections.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalDrift.correctedNoise`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalDrift.corrected_log_drift`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalDrift.freeLogUnit`
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/Dynamics](Dynamics.md)
