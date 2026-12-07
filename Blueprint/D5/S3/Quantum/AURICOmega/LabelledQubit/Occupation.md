# Pathwise occupation at critical retention

## Abstract

Uniform empirical frequencies along a row word force the Cesàro mean of squared radius to tend to zero.

**Theorem 1.1 (Uniform frequencies force zero mean squared radius).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/Occupation.tendsto_cesaro_radiusSq_of_row_frequencies`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/Occupation.tendsto_cesaro_radiusSq_of_row_frequencies` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take any acting-row stream and a physical initial population q, meaning its coordinates are nonnegative and their sum is at most one. Assume that for each of the three rows the average of its indicator over the first n acting rows tends to one third. Then the average of the squared radii at orbit times 0 through n − 1 tends to zero.

The free squared multiplier has log 2 times 3 times the retained-row indicator minus log 2. Its cumulative logarithm therefore grows sublinearly. The squared normalizer multiplies at each beat by (1 + b)², where b is the damped squared radius. It exactly converts the evolving population to the free population. Bounding each free population by the maximum amplification to date makes the log of the squared normalizer sublinear as well. The cumulative squared radius is bounded above by eight times that log.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/Occupation.tendsto_cesaro_radiusSq_of_row_frequencies`
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/Dynamics](Dynamics.md)
