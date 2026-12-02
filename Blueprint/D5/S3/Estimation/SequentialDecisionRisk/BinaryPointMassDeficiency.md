# Deficiency between two experiments with point-mass null laws

## Abstract

The null-atom probabilities determine the directional deficiency between two finite binary experiments.

**Definition 1.1 (The simulator at and away from the source null atom).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/BinaryPointMassDeficiency.binaryPointMassSimulator`

*Formalization.* `D5/S3/Estimation/SequentialDecisionRisk/BinaryPointMassDeficiency.binaryPointMassSimulator` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write p and q for the alternative masses at the source and target null atoms. If q < p, write R for the target alternative conditional on the complement of its null atom and let e = (p − q)/(1 + p). At the source null atom the simulator draws from R with probability e and otherwise returns the target null atom. At every other input it draws from R. If p ≤ q and p < 1, send the source null atom to the target null atom and use the normalized target alternative after removing mass p at that atom for every other input. When p = q = 1, use the constant target null atom.

**Theorem 1.2 (One stochastic kernel attains the same total-variation error at both labels).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/BinaryPointMassDeficiency.exists_attaining_binary_point_mass_simulator`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/SequentialDecisionRisk/BinaryPointMassDeficiency.exists_attaining_binary_point_mass_simulator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The observation types are arbitrary finite types with specified atoms. Each row of each experiment is a probability law and the label-zero laws give their specified atoms mass one. The displayed simulator is row-stochastic. It gives error max(0, p − q)/(1 + p) at each label, hence the same worst-label error. This covers singleton observation spaces, masses zero or one, and ties.

**Theorem 1.3 (Exact deficiency from source to target).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/BinaryPointMassDeficiency.finite_deficiency_binary_point_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/SequentialDecisionRisk/BinaryPointMassDeficiency.finite_deficiency_binary_point_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The canonical finite deficiency takes the target Q first and the source P second. For any simulator with worst-label error d, the target null atom has output mass at least 1 − d at label zero. At label one its output mass is at least p(1 − d) and at most q + d. This gives the matching lower bound, so finiteDeficiency(Q, P) is the extended nonnegative real corresponding to max(0, p − q)/(1 + p). Exchanging source and target gives max(0, q − p)/(1 + q) in the reverse direction.

In the endpoint-augmented Poisson comparison for the one-loop witness, the physical null atom is the all-old word or its literal payoff. At positive intensity its mass is 1/Z, where Z is the physical partition sum. The reference null atom has both endpoint fragment lengths and the tile count zero, with alternative mass 1/Z*. The word weights are bounded by the reference weights, so Z ≤ Z*. A finite coarsening that keeps the reference null atom separate retains the exact deficiency of (1/Z − 1/Z*)/(1 + 1/Z) from the physical experiment to the coarsened reference on the two labels. The reverse deficiency is zero. Both masses are one at zero intensity. The countable reference and uniform asymptotic approximation require their own arguments.

## References

- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/BinaryPointMassDeficiency.binaryPointMassSimulator`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/BinaryPointMassDeficiency.exists_attaining_binary_point_mass_simulator`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/BinaryPointMassDeficiency.finite_deficiency_binary_point_mass`
- Dependency: [D5/S3/Estimation/SequentialDecisionRisk/FiniteDeficiencyRiskTransfer](FiniteDeficiencyRiskTransfer.md)
- Dependency: [D5/S3/TotalVariation/Metric](../../TotalVariation/Metric.md)
