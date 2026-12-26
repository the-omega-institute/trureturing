# Sharp total variation deficiency of finite deterministic coarsening

## Abstract

Sharp total variation deficiency of finite deterministic coarsening

**Theorem 1.1 (Every fibre has positive size).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.count_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.count_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Surjectivity supplies an actual class in the fibre.

**Theorem 1.2 (Uniform fibre kernel is nonnegative).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.row_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.row_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reciprocal positive cardinal weights are nonnegative.

**Theorem 1.3 (Uniform fibre kernel is normalized).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.row_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.row_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each row gives reciprocal fibre cardinality to precisely its compatible classes.

**Theorem 1.4 (Uniform fibre kernel respects the observed label).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.row_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.row_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Incompatible classes have zero probability.

**Theorem 1.5 (Every decoder loses at least the reciprocal-fibre complement).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A counting argument on a specified fibre finds a hidden point whose reconstruction success is at most one over its cardinality.

**Theorem 1.6 (Uniform kernel attains the largest-fibre loss bound).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.upper`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The miss probability is bounded by one minus the reciprocal maximum fibre size.

**Theorem 1.7 (Exact stochastic minimax for deterministic coarsening).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.sharp`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.sharp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The matching lower and upper bounds identify the sharp worst-case point-law reconstruction risk.

**Theorem 1.8 (Worst mean missed mass over arbitrary mixtures).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.mixture_expected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.mixture_expected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every normalized nonnegative rational class prior inherits the same bound by integration.

**Theorem 1.9 (Uniform decoder output retains total mass).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.prediction_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.prediction_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reconstruction is the finite mixture of the uniform conditional rows under a normalized input.

**Theorem 1.10 (Exact worst-case TV upper bound for arbitrary mixtures).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.prediction_tv`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.prediction_tv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The reconstructed probability of each class is at least its original mass divided by the largest fibre size; summing the absolute differences gives the stated upper bound.

**Theorem 1.11 (Distance from a singleton law is its missed mass).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.point_tv`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.point_tv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Splitting off the singleton in the finite sum identifies total variation exactly.

**Theorem 1.12 (Point-law witness of exact total variation deficiency).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.sharp_tv_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.sharp_tv_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any decoder has a compatible singleton witness attaining at least the reciprocal-fibre complement under total variation.

**Theorem 1.13 (Literal uniform fibre law at a raw word).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.liftDist_at`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.liftDist_at` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Only the compatible hidden class contributes to the lifted probability of a word.

**Theorem 1.14 (Uniform fibre lifting preserves all signed mass).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.liftDist_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.liftDist_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every normalized row preserves total class mass.

**Theorem 1.15 (Uniform fibre lifting is an exact total variation isometry).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.liftDist_tv`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.liftDist_tv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The disjoint conditional supports prevent any cancellation of absolute differences between incompatible class fibres.

**Theorem 1.16 (Sharp raw-word upper bound for uniformly lifted mixtures).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.lifted_prediction_tv`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.lifted_prediction_tv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lifting the exact class decoder output back to the raw-word space preserves total variation and therefore its worst-case bound.

**Theorem 1.17 (Coarsening probability mass preserves nonnegativity).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.pushDist_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.pushDist_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every pushed probability is a sum over the corresponding fibre.

**Theorem 1.18 (Coarsening preserves total mass).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.pushDist_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.pushDist_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The fibres partition the entire raw-word alphabet.

**Theorem 1.19 (Deterministic coarsening contracts total variation).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.pushDist_tv_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.pushDist_tv_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The triangle inequality within each fibre proves exact finite data processing.

**Theorem 1.20 (Deterministic observation is a left inverse to uniform fibre lifting).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.push_lift`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.push_lift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The uniform law distributes and recovers precisely the original mass of each class.

**Theorem 1.21 (No raw-word decoder can beat the finite fibre minimax bound).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.raw_sharp_tv_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.raw_sharp_tv_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pushing an arbitrary raw-word decoder down to class labels cannot increase the error; a point-class witness yields the lower bound for its uniformly lifted raw law.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.count_pos`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.liftDist_at`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.liftDist_mass`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.liftDist_tv`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.lifted_prediction_tv`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.lower`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.mixture_expected`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.point_tv`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.prediction_mass`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.prediction_tv`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.pushDist_mass`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.pushDist_nonneg`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.pushDist_tv_le`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.push_lift`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.raw_sharp_tv_lower`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.row_nonneg`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.row_sum`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.row_zero`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.sharp`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.sharp_tv_lower`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/FiniteFibreMinimax.upper`
