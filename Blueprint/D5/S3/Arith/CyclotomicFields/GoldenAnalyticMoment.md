# Exact finite golden analytic moment refinement

## Abstract

GoldenAnalyticMoment

**Theorem 1.1 (Conductor-five character sign).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.chi_negates`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.chi_negates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplication by three negates the literal quadratic character on residues modulo five.

**Theorem 1.2 (CRT paired residue index).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.pairedIndex_crt`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.pairedIndex_crt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a nonzero block multiplier modulo five, the paired index reconstructs three times the original residue.

**Theorem 1.3 (Signed five-lift weight).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.signed_weight_block`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.signed_weight_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The integer-valued sum of the five character-weighted lift indices is exactly minus five times the declared block weight.

**Theorem 1.4 (Regularized five-lift weight).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.regularized_weight_block`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.regularized_weight_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The five paired-index differences weighted by the quadratic character sum to exactly minus ten times the declared block weight.

**Theorem 1.5 (Weight reflection).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.weight_reflection`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.weight_reflection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reflecting the residue about the block multiplier reverses the weight sign.

**Theorem 1.6 (Zero-sum full residue period).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.weight_period_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.weight_period_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any nonzero step modulo five, summing the corresponding weight row over a full residue period gives zero.

**Theorem 1.7 (Short refinement identity).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.weight_short_distribution`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.weight_short_distribution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonzero refinement factor modulo five gives the exact sum of the refined weights over its least nonnegative representative.

**Theorem 1.8 (Odd denominator bound).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.odd_bound_pow_three`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.odd_bound_pow_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural index j, the odd denominator 2j+1 is at most the power 3^j.

**Theorem 1.9 (Odd denominator divisibility bound).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.odd_denominator_depth`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.odd_denominator_depth` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When p is at least three and p^r divides 2j+1, the exponent r is at most j.

**Theorem 1.10 (Exact first rational correction).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.first_correction`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.first_correction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The specified rational coefficient simplifies identically to minus five times F squared divided by twenty-four.

**Theorem 1.11 (Zero-sum five-term range).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.weight_period_range`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.weight_period_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any nonzero stride modulo five, every five-term weighted residue range has zero sum, independently of the weight-row multiplier.

**Theorem 1.12 (Zero-sum complete-period prefix).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.weight_period_prefix`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.weight_period_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every finite prefix of length a multiple of five has zero weight sum for a nonzero residue stride.

**Theorem 1.13 (Arbitrary finite refinement identity).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.weight_full_distribution`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.weight_full_distribution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any natural refinement factor not divisible by five and nonzero block multiplier, the sum of the refined residue weights equals the original weight exactly.

**Theorem 1.14 (Finite moment annihilator).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.harmonic_annihilator`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.harmonic_annihilator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive radix p and a factor u coprime to p, annihilation of the scaled residue by a power of p is equivalent to the reduced exponent divisibility condition.

**Theorem 1.15 (Exact moment annihilator cardinality).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.harmonic_annihilator_card`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.harmonic_annihilator_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite residue annihilator of a factor p^d times a unit coprime to p inside the residues modulo p^k has exactly p to the power min(k,d) elements.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.chi_negates`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.first_correction`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.harmonic_annihilator`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.harmonic_annihilator_card`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.odd_bound_pow_three`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.odd_denominator_depth`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.pairedIndex_crt`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.regularized_weight_block`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.signed_weight_block`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.weight_full_distribution`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.weight_period_prefix`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.weight_period_range`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.weight_period_sum`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.weight_reflection`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment.weight_short_distribution`
- Dependency: [D5/S3/Arith/CyclotomicFields/GoldenRayFiltration](GoldenRayFiltration.md)
