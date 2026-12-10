# Reflection memory and return observations

## Abstract

Reflection memory and return observations

**Theorem 1.1 (Matrix means under reflected signs).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.reflected_means`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.reflected_means` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, reflection memory and return readouts*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/aef15d6e7ded2cc9fced2d5ce8bdffdb3c63950a/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/reflected-sign-memory.md?plain=1#L3-L40>.

*Commentary.*

The fair one-step mean is the symmetric part S. When the two signs are fair, independent of the positive draws and have correlation c, the two-step mean is S squared plus c times D squared. The calculation holds without assuming S and D commute.

**Theorem 1.2 (Soundness of the rational return certificate).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.checkCertificate_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.checkCertificate_sound` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, reflection memory and return readouts*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/aef15d6e7ded2cc9fced2d5ce8bdffdb3c63950a/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/reflected-sign-memory.md?plain=1#L3-L40>.

*Commentary.*

For a finite joint histogram and supplied rotation blocks and ray coordinates, an accepted certificate computes both return coefficients and fixes the sign of each ray gap on the whole correlation interval.

**Theorem 1.3 (The twelve individual return gaps).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.rayGap_of_table`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.rayGap_of_table` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, reflection memory and return readouts*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/aef15d6e7ded2cc9fced2d5ce8bdffdb3c63950a/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/reflected-sign-memory.md?plain=1#L3-L40>.

*Commentary.*

For each coordinate or trigram ray, the difference of the two actual returns agrees with the checked rational affine function of the sign correlation.

**Theorem 1.4 (Bell return difference).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.bell_difference`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.bell_difference` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, reflection memory and return readouts*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/aef15d6e7ded2cc9fced2d5ce8bdffdb3c63950a/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/reflected-sign-memory.md?plain=1#L3-L40>.

*Commentary.*

For the fixed positive histogram and the three signed rotation blocks using the Bell projector, the one-to-two-step difference is (522973 − 2155 c)/400000000.

**Theorem 1.5 (Averaged real-ray return difference).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.ray_mean_difference`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.ray_mean_difference` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, reflection memory and return readouts*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/aef15d6e7ded2cc9fced2d5ce8bdffdb3c63950a/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/reflected-sign-memory.md?plain=1#L3-L40>.

*Commentary.*

The uniform average over the twelve real rays gives the difference (1705 − 1819 c)/300000000.

**Theorem 1.6 (The only admissible average cancellation).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.only_average_cancellation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.only_average_cancellation` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, reflection memory and return readouts*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/aef15d6e7ded2cc9fced2d5ce8bdffdb3c63950a/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/reflected-sign-memory.md?plain=1#L3-L40>.

*Commentary.*

On the correlation interval from minus one to one, the Bell difference is positive. The ray average vanishes at 1705/1819, and each labelled ray keeps a nonzero difference throughout the interval.

**Theorem 1.7 (Exact witnesses at the average cancellation).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.advantages_at_cancellation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.advantages_at_cancellation` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, reflection memory and return readouts*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/aef15d6e7ded2cc9fced2d5ce8bdffdb3c63950a/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/reflected-sign-memory.md?plain=1#L3-L40>.

*Commentary.*

At the common ray-average return, the Bell gap is 236903403/181900000000, the first coordinate ray gap is 83801927/45475000000, and the decision advantage is 178725329/363800000000.

**Theorem 1.8 (A sufficient preparation bit).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.experiment_two_class_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.experiment_two_class_optimum` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, reflection memory and return readouts*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/aef15d6e7ded2cc9fced2d5ce8bdffdb3c63950a/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/reflected-sign-memory.md?plain=1#L3-L40>.

*Commentary.*

For equal depth priors and uniformly drawn preparations, the exact two-class decoder optimum reaches the full-label value precisely for the positive ray set {0, 2, 5, 6, 9, 10} or its complement.

**Theorem 1.9 (The full-label decision optimum).**

Lean statement: `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.experiment_full_label_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.experiment_full_label_optimum` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Omega Unification, reflection memory and return readouts*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/aef15d6e7ded2cc9fced2d5ce8bdffdb3c63950a/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/reflected-sign-memory.md?plain=1#L3-L40>.

*Commentary.*

A decoder that sees the ray label and the binary return reaches success probability one half plus (590131 − 643 c)/1200000000 over the full correlation interval.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.advantages_at_cancellation`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.bell_difference`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.checkCertificate_sound`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.experiment_full_label_optimum`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.experiment_two_class_optimum`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.only_average_cancellation`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.rayGap_of_table`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.ray_mean_difference`
- Truth anchor: `D5/S3/Quantum/AURICOmega/NativeClock/ReflectionMemoryReturns.reflected_means`
- Dependency: [D5/S3/TotalVariation/Equality/DataProcessingEquality](../../../TotalVariation/Equality/DataProcessingEquality.md)
