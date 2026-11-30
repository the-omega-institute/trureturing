# Translation error and inclusion length of the golden cosine sum

## Abstract

The real uniform translation error of the scale-one golden cosine sum is a supremum on the phase torus.

**Definition 1.1 (The scale-one golden cosine sum).**

Lean statement: `D5/S3/Fourier/GoldenInclusion/CosineTranslation.cosineSum`

*Formalization.* `D5/S3/Fourier/GoldenInclusion/CosineTranslation.cosineSum` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Michał Przybylski (2026). *The Golden Quadruple: Four Reals Whose Differences Form a Geometric Progression, Rigidity of the Golden Ratio, and a Bohr Almost Periodic Cosine Sum*. DOI: [10.48550/arXiv.2611.00973](https://doi.org/10.48550/arXiv.2611.00973). URL: <https://arxiv.org/html/2611.00973v3#Thmquestion3>.

*Commentary.*

The sum C(t) has frequencies 1, φ, φ² and φ³ with respective coefficients 1, 2, 2 and 1. Each term is the cosine of 2π times its frequency times the real time t.

**Theorem 1.2 (Exact torus formula for the uniform error).**

Lean statement: `D5/S3/Fourier/GoldenInclusion/CosineTranslation.translationError_eq_torusDisplacement`

*Proof.* Machine-checked in Lean as `D5/S3/Fourier/GoldenInclusion/CosineTranslation.translationError_eq_torusDisplacement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each real τ, the supremum of |C(t+τ) − C(t)| over all real t equals the supremum of the torus displacement over both circle phases, using the phase shift (τ,φτ) modulo one.

The identities φ² = 1+φ and φ³ = 1+2φ express the four characters on the phase torus. The real orbit t ↦ (t,φt) modulo one is dense by irrationality of φ, so the two suprema agree by continuity. The torus function attains its maximum 6 only at the origin, so the displacement vanishes only for the zero torus shift.

**Theorem 1.3 (Relative density of positive-tolerance almost periods).**

Lean statement: `D5/S3/Fourier/GoldenInclusion/CosineTranslation.inclusionLengths_nonempty`

*Proof.* Machine-checked in Lean as `D5/S3/Fourier/GoldenInclusion/CosineTranslation.inclusionLengths_nonempty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At each ε > 0 there exists a positive length L such that every real closed interval [a,a+L] contains a real shift with uniform error at most ε. A finite torus subcover supplies a bound on the displacements needed to find such shifts.

**Definition 1.4 (Real closed-interval inclusion length).**

Lean statement: `D5/S3/Fourier/GoldenInclusion/CosineTranslation.inclusionLength`

*Formalization.* `D5/S3/Fourier/GoldenInclusion/CosineTranslation.inclusionLength` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Michał Przybylski (2026). *The Golden Quadruple: Four Reals Whose Differences Form a Geometric Progression, Rigidity of the Golden Ratio, and a Bohr Almost Periodic Cosine Sum*. DOI: [10.48550/arXiv.2611.00973](https://doi.org/10.48550/arXiv.2611.00973). URL: <https://arxiv.org/html/2611.00973v3#Thmquestion3>.

*Commentary.*

The inclusion length is the infimum of the positive admissible lengths L. A shift belongs to the almost-period set when its uniform translation error is at most the tolerance.

## References

- Truth anchor: `D5/S3/Fourier/GoldenInclusion/CosineTranslation.cosineSum`
- Truth anchor: `D5/S3/Fourier/GoldenInclusion/CosineTranslation.inclusionLength`
- Truth anchor: `D5/S3/Fourier/GoldenInclusion/CosineTranslation.inclusionLengths_nonempty`
- Truth anchor: `D5/S3/Fourier/GoldenInclusion/CosineTranslation.translationError_eq_torusDisplacement`
- Dependency: [D5/S1/Phase/Basic](../../../S1/Phase/Basic.md)
