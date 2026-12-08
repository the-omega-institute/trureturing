# Exponential degree exclusion

## Abstract

Exponential degree exclusion

**Definition 1.1 (Discrete scale).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxGrowth.boxGrowthIndex`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxGrowth.boxGrowthIndex` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For each real ε the index is max(1, ⌈1/ε⌉₊), with natural ceiling.

**Theorem 1.2 (Reciprocal-integer index).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxGrowth.box_growth_index_one_div`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxGrowth.box_growth_index_one_div` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For each natural n ≥ 1, evaluating the scale at ε = 1/n gives exactly n.

**Definition 1.3 (Fixed positive shift selection).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxGrowth.boxGrowthShift`

*Formalization.* `D5/S3/QuadraticForms/PutinarDegree/BoxGrowth.boxGrowthShift` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

At each natural n take one half of the smaller of one and a chosen positive exclusion threshold for the cap 2ⁿ.

**Theorem 1.4 (Positive shifts excluding exponential degree).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxGrowth.box_growth_shift_spec`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxGrowth.box_growth_shift_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For every natural n the chosen shift is strictly positive and at most one, and for every real ε the box polynomial with that shift has no SOS certificate at cap 2ⁿ. Restriction to the top face would contradict the fixed-degree exclusion.

**Theorem 1.5 (All smaller degree caps also fail).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxGrowth.box_growth_no_certificate`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxGrowth.box_growth_no_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For every real ε and natural d ≤ 2 to the power boxGrowthIndex ε, the corresponding selected box polynomial has no degree-d certificate, by monotonicity of the full weighted degree cap.

**Theorem 1.6 (Failure of every power bound at arbitrarily small parameters).**

Lean statement: `D5/S3/QuadraticForms/PutinarDegree/BoxGrowth.box_growth_no_power_bound`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PutinarDegree/BoxGrowth.box_growth_no_power_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Lorenzo Baldi and Michal Kočvara (2026). *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. DOI: [10.48550/arXiv.2612.07255](https://doi.org/10.48550/arXiv.2612.07255). URL: <https://arxiv.org/abs/2612.07255v1>.

*Commentary.*

For every real C,a,r > 0 there is an ε with 0 < ε < r such that every natural cap d at most C times the exact BHC condition number of the selected polynomial to power a fails to certify it. Take ε = 1/n for sufficiently large n. The conditioning bound is 4n at the chosen shift, and 2ⁿ exceeds C(4n)ᵃ.

## References

- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxGrowth.boxGrowthIndex`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxGrowth.boxGrowthShift`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxGrowth.box_growth_index_one_div`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxGrowth.box_growth_no_certificate`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxGrowth.box_growth_no_power_bound`
- Truth anchor: `D5/S3/QuadraticForms/PutinarDegree/BoxGrowth.box_growth_shift_spec`
- Dependency: [D5/S3/QuadraticForms/PutinarDegree/BoxBoundaryMargin](BoxBoundaryMargin.md)
- Dependency: [D5/S3/QuadraticForms/PutinarDegree/FixedDegreeCompactness](FixedDegreeCompactness.md)
