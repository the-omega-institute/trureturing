# Translation error and inclusion length of the golden cosine sum

## Abstract

The real uniform translation error of the scale-one golden cosine sum is a supremum on the phase torus.

**Definition 1.1 (The scale-one golden cosine sum).**

Lean statement: `D5/S3/Fourier/GoldenInclusion/CosineTranslation.cosineSum`

*Formalization.* `D5/S3/Fourier/GoldenInclusion/CosineTranslation.cosineSum` (`✓ std3`).

*Citation.* Michał Przybylski (2026). *The Golden Quadruple: Four Reals Whose Differences Form a Geometric Progression, Rigidity of the Golden Ratio, and a Bohr Almost Periodic Cosine Sum*. DOI: [10.48550/arXiv.2611.00973](https://doi.org/10.48550/arXiv.2611.00973). URL: <https://arxiv.org/html/2611.00973v3#Thmquestion3>.

*Commentary.*

Proposition 6.2 gives the four-frequency expansion at any positive scale u. At u = 1, the frequencies are 1, φ, φ² and φ³ with respective coefficients 1, 2, 2 and 1. Each term is the cosine of 2π times its frequency times the real time t.

**Theorem 1.2 (Exact torus formula for the uniform error).**

Lean statement: `D5/S3/Fourier/GoldenInclusion/CosineTranslation.translationError_eq_torusDisplacement`

*Proof.* Machine-checked in Lean as `D5/S3/Fourier/GoldenInclusion/CosineTranslation.translationError_eq_torusDisplacement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Michał Przybylski (2026). *The Golden Quadruple: Four Reals Whose Differences Form a Geometric Progression, Rigidity of the Golden Ratio, and a Bohr Almost Periodic Cosine Sum*. DOI: [10.48550/arXiv.2611.00973](https://doi.org/10.48550/arXiv.2611.00973). URL: <https://arxiv.org/html/2611.00973v3#Thmquestion3>.

*Commentary.*

For each real τ, the supremum of |C(t+τ) − C(t)| over all real t equals the supremum of the torus displacement over both circle phases, using the phase shift (τ,φτ) modulo one.

Lemma 6.6 proves density of the line t ↦ (ut,φut) modulo one for every u > 0. Remark 6.7 gives both the four-character sum and the product of cosine squares on the torus, together with C(t) = Γ(ut,φut). Proposition 6.8 uses the dense line to take the displacement supremum for the Fibonacci shifts Fₙ/u. Applying continuity to the translated difference at an arbitrary real shift gives the all-shift identity at u = 1.

**Theorem 1.3 (Relative density of positive-tolerance almost periods).**

Lean statement: `D5/S3/Fourier/GoldenInclusion/CosineTranslation.inclusionLengths_nonempty`

*Proof.* Machine-checked in Lean as `D5/S3/Fourier/GoldenInclusion/CosineTranslation.inclusionLengths_nonempty` (`✓ std3`). ∎

*Citation.* Michał Przybylski (2026). *The Golden Quadruple: Four Reals Whose Differences Form a Geometric Progression, Rigidity of the Golden Ratio, and a Bohr Almost Periodic Cosine Sum*. DOI: [10.48550/arXiv.2611.00973](https://doi.org/10.48550/arXiv.2611.00973). URL: <https://arxiv.org/html/2611.00973v3#Thmquestion3>.

*Commentary.*

Lemma 6.3 gives relative density for trigonometric polynomials, which applies to the sum in Proposition 6.2 with the weak error bound of Definition 2.9. In the torus proof a finite subcover gives one positive length L such that every real closed interval [a,a+L] contains a shift with uniform error at most ε.

**Definition 1.4 (Real closed-interval inclusion length).**

Lean statement: `D5/S3/Fourier/GoldenInclusion/CosineTranslation.inclusionLength`

*Formalization.* `D5/S3/Fourier/GoldenInclusion/CosineTranslation.inclusionLength` (`✓ std3`).

*Citation.* Michał Przybylski (2026). *The Golden Quadruple: Four Reals Whose Differences Form a Geometric Progression, Rigidity of the Golden Ratio, and a Bohr Almost Periodic Cosine Sum*. DOI: [10.48550/arXiv.2611.00973](https://doi.org/10.48550/arXiv.2611.00973). URL: <https://arxiv.org/html/2611.00973v3#Thmquestion3>.

*Commentary.*

The definition preceding Proposition 6.11 takes the infimum of the positive admissible lengths L for ε > 0. Definition 2.9 puts a shift in the almost-period set when its uniform translation error is at most the tolerance.

## References

- Truth anchor: `D5/S3/Fourier/GoldenInclusion/CosineTranslation.cosineSum`
- Truth anchor: `D5/S3/Fourier/GoldenInclusion/CosineTranslation.inclusionLength`
- Truth anchor: `D5/S3/Fourier/GoldenInclusion/CosineTranslation.inclusionLengths_nonempty`
- Truth anchor: `D5/S3/Fourier/GoldenInclusion/CosineTranslation.translationError_eq_torusDisplacement`
- Dependency: [D5/S1/Phase/Basic](../../../S1/Phase/Basic.md)
