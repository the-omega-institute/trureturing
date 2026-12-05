# Purity consequences of vanishing squared-radius mean

## Abstract

A deterministic zero mean squared radius gives both lower limits and the mean single-sheet purity.

**Theorem 1.1 (Lower limits and mean purity on a fixed path).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/PurityLimits.limits_of_cesaro_radiusSq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/PurityLimits.limits_of_cesaro_radiusSq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take any acting-row stream and a physical initial population. Assume the Cesàro mean of the squared radius along its orbit tends to zero. Then the lower limit of the squared radius is zero, the lower limit of the single-sheet purity is one quarter, and the Cesàro mean of the purity tends to one quarter.

Nonnegativity and the vanishing mean force arbitrarily late squared radii below each positive threshold. Purity is the affine function (1 + radius squared)/4, which gives both of its conclusions.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/PurityLimits.limits_of_cesaro_radiusSq`
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/Occupation](Occupation.md)
