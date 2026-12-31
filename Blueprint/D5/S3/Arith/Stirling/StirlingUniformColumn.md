# Uniform 2-adic Stirling column

## Abstract

Exact dyadic triangular and square-residue divisibility, the native actual Stirling coefficient model, Newton identity and all-degree perturbation valuation for the uniform column conjecture.

**Definition 1.1 (triangle).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.triangle`

*Formalization.* `D5/S3/Arith/Stirling/StirlingUniformColumn.triangle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The actual integer triangular number i(i+1)/2.

**Theorem 1.2 (twice triangle).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.twice_triangle`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingUniformColumn.twice_triangle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Doubling the triangular number recovers its exact integer product.

**Theorem 1.3 (triangle residue injective).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.triangle_residue_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingUniformColumn.triangle_residue_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Triangular numbers permute all residues modulo every power of two by an exact coprime-factor argument.

**Definition 1.4 (triangle Residue).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.triangleResidue`

*Formalization.* `D5/S3/Arith/Stirling/StirlingUniformColumn.triangleResidue` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The resulting bijection of the complete finite dyadic residue carrier.

**Theorem 1.5 (dyadic power sum).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.dyadic_power_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingUniformColumn.dyadic_power_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every power sum over the entire 2^(s+1)-point residue carrier is divisible by 2^s.

**Definition 1.6 (hom Coeff).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.homCoeff`

*Formalization.* `D5/S3/Arith/Stirling/StirlingUniformColumn.homCoeff` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The complete homogeneous coefficient of a literal list of nonnegative integer variables, defined by finite convolution.

**Theorem 1.7 (hom Coeff zero).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.homCoeff_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingUniformColumn.homCoeff_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The degree-zero complete homogeneous coefficient is exactly one.

**Theorem 1.8 (hom Coeff succ).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.homCoeff_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingUniformColumn.homCoeff_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual successor-degree convolution recurrence for an added variable.

**Definition 1.9 (column Carrier).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.columnCarrier`

*Formalization.* `D5/S3/Arith/Stirling/StirlingUniformColumn.columnCarrier` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The actual descending column-variable list k,k−1,...,1.

**Theorem 1.10 (actual stirling coefficient).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.actual_stirling_coefficient`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingUniformColumn.actual_stirling_coefficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complete homogeneous coefficient of the column carrier equals Mathlib's actual Stirling second-kind number S(k+d,k), without any bridge premise.

**Theorem 1.11 (triangular power sum).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.triangular_power_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingUniformColumn.triangular_power_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every power sum of the actual triangular residue carrier is divisible by half its size.

**Theorem 1.12 (square power sum).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.square_power_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingUniformColumn.square_power_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every power sum of the actual squared residue carrier is divisible by half its size.

**Definition 1.13 (list Power Sum).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.listPowerSum`

*Formalization.* `D5/S3/Arith/Stirling/StirlingUniformColumn.listPowerSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The ordinary power sum of a literal finite list of integers.

**Definition 1.14 (newton Sum).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.newtonSum`

*Formalization.* `D5/S3/Arith/Stirling/StirlingUniformColumn.newtonSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The actual finite convolution of positive power sums with complete homogeneous coefficients.

**Theorem 1.15 (actual newton identity).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.actual_newton_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingUniformColumn.actual_newton_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Newton's complete homogeneous identity for every finite integer list, proved from the literal coefficient recurrence.

**Definition 1.16 (triangular Carrier).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.triangularCarrier`

*Formalization.* `D5/S3/Arith/Stirling/StirlingUniformColumn.triangularCarrier` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The full triangular residue list over the actual dyadic index carrier.

**Definition 1.17 (squared Carrier).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.squaredCarrier`

*Formalization.* `D5/S3/Arith/Stirling/StirlingUniformColumn.squaredCarrier` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The full square residue list over the actual dyadic index carrier.

**Theorem 1.18 (triangle carrier power sum).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.triangle_carrier_power_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingUniformColumn.triangle_carrier_power_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal triangular carrier satisfies the all-degree power-sum divisibility.

**Theorem 1.19 (square carrier power sum).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.square_carrier_power_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingUniformColumn.square_carrier_power_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal square carrier satisfies the all-degree power-sum divisibility.

**Theorem 1.20 (hom Coeff newton dvd).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.homCoeff_newton_dvd`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingUniformColumn.homCoeff_newton_dvd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A common divisor of all positive power sums divides the degree times the homogeneous coefficient.

**Theorem 1.21 (hom Coeff scale).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.homCoeff_scale`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingUniformColumn.homCoeff_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Scaling every variable by p scales the degree-n coefficient by p^n.

**Definition 1.22 (odd Square Perturbation).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.oddSquarePerturbation`

*Formalization.* `D5/S3/Arith/Stirling/StirlingUniformColumn.oddSquarePerturbation` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The literal list 8 times the triangular residue carrier, equal to the odd-square perturbations.

**Definition 1.23 (even Square Perturbation).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.evenSquarePerturbation`

*Formalization.* `D5/S3/Arith/Stirling/StirlingUniformColumn.evenSquarePerturbation` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The literal list 4 times the square residue carrier, including the harmless zero entry.

**Theorem 1.24 (odd perturbation arithmetic).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.odd_perturbation_arithmetic`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingUniformColumn.odd_perturbation_arithmetic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact divisibility of the degree times the odd-square perturbation coefficient.

**Theorem 1.25 (even perturbation arithmetic).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.even_perturbation_arithmetic`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingUniformColumn.even_perturbation_arithmetic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact divisibility of the degree times the even-square perturbation coefficient.

**Theorem 1.26 (odd perturbation valuation).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.odd_perturbation_valuation`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingUniformColumn.odd_perturbation_valuation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The dyadic valuation inequality for every nonzero odd-square perturbation coefficient.

**Theorem 1.27 (even perturbation valuation).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.even_perturbation_valuation`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingUniformColumn.even_perturbation_valuation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The dyadic valuation inequality for every nonzero even-square perturbation coefficient.

**Theorem 1.28 (actual baseline choose).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.actual_baseline_choose`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingUniformColumn.actual_baseline_choose` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual leading binomial coefficient in the uniform column proof has exact valuation s+1.

**Theorem 1.29 (weight complement).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.weight_complement`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingUniformColumn.weight_complement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An actual binary complement inside an all-ones block has the complementary digit weight.

**Definition 1.30 (anchor Index).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.anchorIndex`

*Formalization.* `D5/S3/Arith/Stirling/StirlingUniformColumn.anchorIndex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The exact target half-degree index for a power-of-two Stirling column.

**Definition 1.31 (perturb Binomial).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.perturbBinomial`

*Formalization.* `D5/S3/Arith/Stirling/StirlingUniformColumn.perturbBinomial` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The actual binomial coefficient multiplying each square-residue perturbation.

**Theorem 1.32 (perturb choose positive).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.perturb_choose_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingUniformColumn.perturb_choose_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every small-degree perturbation with positive odd-square degree has an even multiplying binomial coefficient.

**Theorem 1.33 (perturb choose zero).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.perturb_choose_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingUniformColumn.perturb_choose_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The multiplying binomial coefficient with zero odd-square degree has the stated dyadic valuation lower bound.

**Definition 1.34 (perturb Coeff).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.perturbCoeff`

*Formalization.* `D5/S3/Arith/Stirling/StirlingUniformColumn.perturbCoeff` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The exact integer product of odd and even perturbation coefficients and its binomial multiplier.

**Theorem 1.35 (all nonleading perturbations).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.all_nonleading_perturbations`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingUniformColumn.all_nonleading_perturbations` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every nonleading actual term, the integer perturbation coefficient is divisible by 2^(s+2), including all large-degree terms.

**Definition 1.36 (perturbation Family).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.perturbationFamily`

*Formalization.* `D5/S3/Arith/Stirling/StirlingUniformColumn.perturbationFamily` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The entire finite triangular family of perturbation exponents.

**Definition 1.37 (square Residue Sum).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.squareResidueSum`

*Formalization.* `D5/S3/Arith/Stirling/StirlingUniformColumn.squareResidueSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The actual finite weighted square-residue perturbation sum, including its unique leading term.

**Theorem 1.38 (actual perturbation sum congruence).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.actual_perturbation_sum_congruence`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingUniformColumn.actual_perturbation_sum_congruence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual finite perturbation sum is congruent to its exact leading binomial modulo 2^(s+2).

**Theorem 1.39 (actual square residue valuation).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.actual_square_residue_valuation`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingUniformColumn.actual_square_residue_valuation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact valuation s+1 of the actual finite square-residue expansion.

**Definition 1.40 (uniform Index).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.uniformIndex`

*Formalization.* `D5/S3/Arith/Stirling/StirlingUniformColumn.uniformIndex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The general uniform-column argument (t+1)2^(s+3)−1.

**Theorem 1.41 (uniform index odd).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.uniform_index_odd`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingUniformColumn.uniform_index_odd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The target uniform-column argument is odd.

**Theorem 1.42 (uniform stirling of explicit coefficient bridge).**

Lean statement: `D5/S3/Arith/Stirling/StirlingUniformColumn.uniform_stirling_of_explicit_coefficient_bridge`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Stirling/StirlingUniformColumn.uniform_stirling_of_explicit_coefficient_bridge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The final actual Stirling valuation follows from the explicit finite coefficient bridge. This theorem deliberately does not claim that written bridge has been formalized.

## References

- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.actual_baseline_choose`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.actual_newton_identity`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.actual_perturbation_sum_congruence`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.actual_square_residue_valuation`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.actual_stirling_coefficient`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.all_nonleading_perturbations`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.anchorIndex`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.columnCarrier`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.dyadic_power_sum`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.evenSquarePerturbation`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.even_perturbation_arithmetic`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.even_perturbation_valuation`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.homCoeff`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.homCoeff_newton_dvd`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.homCoeff_scale`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.homCoeff_succ`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.homCoeff_zero`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.listPowerSum`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.newtonSum`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.oddSquarePerturbation`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.odd_perturbation_arithmetic`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.odd_perturbation_valuation`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.perturbBinomial`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.perturbCoeff`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.perturb_choose_positive`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.perturb_choose_zero`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.perturbationFamily`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.squareResidueSum`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.square_carrier_power_sum`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.square_power_sum`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.squaredCarrier`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.triangle`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.triangleResidue`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.triangle_carrier_power_sum`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.triangle_residue_injective`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.triangularCarrier`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.triangular_power_sum`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.twice_triangle`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.uniformIndex`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.uniform_index_odd`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.uniform_stirling_of_explicit_coefficient_bridge`
- Truth anchor: `D5/S3/Arith/Stirling/StirlingUniformColumn.weight_complement`
- Dependency: [D5/S3/Arith/Stirling/StirlingDyadicDominance](StirlingDyadicDominance.md)
