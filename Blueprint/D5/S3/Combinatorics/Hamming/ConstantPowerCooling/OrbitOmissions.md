# Omitted pairs

## Abstract

Pair avoidance forces enough distinct labels for the possible orbit traces.

**Theorem 1.1 (Counting pairs by label).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitOmissions.orbit_trace_labels`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitOmissions.orbit_trace_labels` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A trace that fills its label set leaves only the complement available for omitted pairs. These complements must together cover every pair in the orbit, giving a lower bound on the number of labels.

**Theorem 1.2 (Seven labels cannot cover twenty-one pairs).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitOmissions.seven_orbit_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitOmissions.seven_orbit_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On seven points each five-point trace leaves a single pair. The twenty-one possible pairs require more than seven labels.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitOmissions.orbit_trace_labels`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitOmissions.seven_orbit_obstruction`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking](CliquePacking.md)
