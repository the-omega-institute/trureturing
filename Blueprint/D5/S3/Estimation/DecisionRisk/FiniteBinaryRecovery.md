# Exact finite minimax recovery from a binary readout

## Abstract

One two-row stochastic kernel simultaneously approximates an entire affine family.

**Theorem 1.1 (One budget for every mixture is equivalent to an endpoint budget).**

Lean statement: `D5/S3/Estimation/DecisionRisk/FiniteBinaryRecovery.affine_budget_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DecisionRisk/FiniteBinaryRecovery.affine_budget_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The recovered law is the same affine combination of the two recovered endpoint laws. Apply the triangle inequality to the signed residual at each label and sum. The two endpoint choices also belong to the full mixture interval.

**Theorem 1.2 (The larger class deficit determines the attainable budget).**

Lean statement: `D5/S3/Estimation/DecisionRisk/FiniteBinaryRecovery.finite_all_contrasts_budget_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DecisionRisk/FiniteBinaryRecovery.finite_all_contrasts_budget_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the positive-contrast case, invert the two endpoint observations to obtain nonnegative row constraints. Positive deficits give an event lower bound in each class. Balanced signed transfers meet the row constraints and match the larger deficit. When contrast vanishes, the constant reconstruction is exact.

**Lemma 1.3 (Enumerated mass equals finite-set mass).**

Lean statement: `D5/S3/Estimation/DecisionRisk/FiniteBinaryRecovery.mass_toList`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DecisionRisk/FiniteBinaryRecovery.mass_toList` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The enumeration counts each finset element once.

**Lemma 1.4 (Filtering commutes with the mass conversion).**

Lean statement: `D5/S3/Estimation/DecisionRisk/FiniteBinaryRecovery.mass_filter_toList`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DecisionRisk/FiniteBinaryRecovery.mass_filter_toList` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both selections retain exactly the true labels.

**Lemma 1.5 (Finite-set total variation equals the enumerated half sum).**

Lean statement: `D5/S3/Estimation/DecisionRisk/FiniteBinaryRecovery.tv_toList`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DecisionRisk/FiniteBinaryRecovery.tv_toList` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Convert the finite sum of absolute differences before multiplying by one half.

## References

- Truth anchor: `D5/S3/Estimation/DecisionRisk/FiniteBinaryRecovery.affine_budget_iff`
- Truth anchor: `D5/S3/Estimation/DecisionRisk/FiniteBinaryRecovery.finite_all_contrasts_budget_iff`
- Truth anchor: `D5/S3/Estimation/DecisionRisk/FiniteBinaryRecovery.mass_filter_toList`
- Truth anchor: `D5/S3/Estimation/DecisionRisk/FiniteBinaryRecovery.mass_toList`
- Truth anchor: `D5/S3/Estimation/DecisionRisk/FiniteBinaryRecovery.tv_toList`
