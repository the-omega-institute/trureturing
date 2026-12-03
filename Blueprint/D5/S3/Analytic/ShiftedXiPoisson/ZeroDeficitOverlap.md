# Two-zero deficit overlap

## Abstract

Poisson-weighted overlap of two zero deficits

**Theorem 1.1 (Integrable overlap with an explicit separation bound).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/ZeroDeficitOverlap.poisson_deficit_overlap`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/ZeroDeficitOverlap.poisson_deficit_overlap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use positive widths a and h, real centers γ and η, natural multiplicities m and n, and depths r and s in [0, 1]. The product of the two rescaled deficits against the Poisson density of width a is integrable. Its mass is at most 2mnrs h³ / (a((γ − η)² + 4h²)).

Bernoulli’s inequality bounds each deficit pointwise by a multiple of the Cauchy density of width h at its own center. The respective multipliers are πmrh and πnsh. Rescaling the unit-width Cauchy inner product gives the exact mass 2h / (π((γ − η)² + 4h²)) of the pair of densities. Bounding the Poisson weight by 1/(πa) yields the estimate.

The inequality includes coincident centers and zero depths. For fixed distinct centers it gives a cubic bound in h, uniformly over both depths. When applied to an infinite product, summing over a finite set of centers still leaves a tail to control.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/ZeroDeficitOverlap.poisson_deficit_overlap`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/SingleZeroDeficit](SingleZeroDeficit.md)
- Dependency: [D5/S3/Fourier/Concentration/CauchyPairEnergy](../../Fourier/Concentration/CauchyPairEnergy.md)
