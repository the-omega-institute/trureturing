# Fixed-marginal generic features

## Abstract

One point-mass decoder characterizes universal signed-loss quality at every real tolerance for a fixed data marginal.

**Theorem 1.1 (Universal decision quality and reconstruction).**

$$\forall X, Z, q, phi, {\operatorname{Fintype}\left(X\right) \land \operatorname{Fintype}\left(Z\right) \land \operatorname{Nonnegative}\left(q\right) \land \operatorname{sum}\left(q\right) = 1 \land \operatorname{IsRowStochastic}\left(phi\right)} \Rightarrow {\exists d: Z \to X, \forall epsilon, {\operatorname{GenericQuality}\left(q, phi, epsilon\right) \Leftrightarrow \operatorname{reconstructionError}\left(q, phi, \operatorname{deterministicPostprocess}\left(d\right)\right) \leq \frac{epsilon}{2}}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DecisionRisk/FixedMarginalGenericFeatures.generic_quality_iff_reconstruction` (`✓ std3`). ∎

*Citation.* Brendan van Rooyen; Robert C. Williamson (2014). *Le Cam meets LeCun: Deficiency and Generic Feature Learning*. DOI: [10.48550/arXiv.1402.4884](https://doi.org/10.48550/arXiv.1402.4884). URL: <https://arxiv.org/abs/1402.4884v2>.

*Commentary.*

Here X : Type u and Z : Type v are finite types, q : X → ℝ, phi : X → Z → ℝ and epsilon : ℝ. The decoder d : Z → X induces a row-stochastic array deterministicPostprocess(d), whose entry at (z, y) is one if d(z) equals y and zero otherwise. GenericQuality quantifies finite hypothesis types Theta : Type w and nonempty finite action types A : Type t, with prior pi : Theta → ℝ, experiment T : Theta → X → ℝ and loss L : Theta → A → ℝ. The universes u, v, w and t are independent.

Let X and Z be arbitrary finite types, q a nonnegative real mass of total one on X, and phi a row-stochastic encoder from X to Z. For every real epsilon, universal quality means that every finite hypothesis type, normalized prior, nonempty finite action type, compatible experiment with data marginal q, and real signed loss has feature Bayes risk minus data Bayes risk at most epsilon times the maximum absolute loss. All four type universes are independent.

The Bayes risk is the real sInf of finiteBayesCost over every row-stochastic randomized decision. Negative losses remain signed. The finite maximum is lossNorm, the real supremum of the finite nonempty set of absolute loss values. Normalization supplies nonemptiness of the data and hypothesis types; the encoder then supplies nonemptiness of the feature type. No support condition is imposed on any entry.

Choose one point-mass decoder before the tolerance. For each real epsilon, universal quality holds precisely when this decoder's q-weighted mismatch probability is at most epsilon divided by two. Its error is the sum over x and z of q(x) phi(x,z) times the indicator that d(z) differs from x.

For the forward transport estimate, compose an optimal data decision with the decoder. Its conditional expected loss lies between minus and plus the maximum absolute loss. Replacing x by a reconstructed y changes this conditional loss by at most twice that maximum, and changes nothing when y equals x. Averaging against the common joint law and using its marginal q gives twice the reconstruction error as the normalized risk bound.

For necessity, relabel the data type into finite hypothesis and action types in their independent universes. Use the identity experiment and the signed loss minus one for correct reconstruction and plus one for a mismatch. Both relabeled types are inhabited, so the maximum absolute loss is exactly one. The data Bayes risk is minus one. A finite observationwise argmin gives a point-mass feature decision, including on null observation fibers. Under relabeling this decision gives the decoder, with feature Bayes risk equal to twice its mismatch probability minus one.

The source is van Rooyen and Williamson, Le Cam meets LeCun: Deficiency and Generic Feature Learning, arXiv:1402.4884v2, Definition 3 and Theorem 3; Section 2 specifies signed loss normalization and Section 7.5 uses full l1 variational distance. The mismatch indicator and factor two here follow from the signed reconstruction loss directly. The result concerns finite stochastic experiments and makes no measurable infinite-space claim.

**Lemma 1.2 (Expected cost as a coefficient table).**

$$\forall p, L, T, d, \operatorname{finiteBayesCost}\left(p, L, T, d\right) = \operatorname{sum}\left(x, \operatorname{sum}\left(a, \operatorname{entry}\left(d, x, a\right) \cdot \operatorname{sum}\left(theta, \operatorname{entry}\left(p, theta\right) \cdot \operatorname{entry}\left(T, theta, x\right) \cdot \operatorname{entry}\left(L, theta, a\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DecisionRisk/FixedMarginalGenericFeatures.finite_bayes_cost_expansion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here Theta, O and A are arbitrary finite types; p : Theta → ℝ, L : Theta → A → ℝ, T : Theta → O → ℝ and d : O → A → ℝ. The sum indices are theta : Theta, x : O and a : A.

For arbitrary finite state, observation and action types, the real expected loss equals the sum over observations and actions of the decision entry times its unnormalized posterior loss coefficient. This finite-sum identity is valid for arbitrary real arrays and does not require stochasticity or signs.

**Lemma 1.3 (Finite real Bayes costs attain a minimum).**

$$\forall Theta, O, A, \operatorname{Fintype}\left(Theta\right) \land \operatorname{Fintype}\left(O\right) \land \operatorname{Fintype}\left(A\right) \land \operatorname{Nonempty}\left(O \to A\right) \Rightarrow \forall p, L, T, \exists d: O \to A, \forall k: \operatorname{FiniteMarkovKernel}\left(O, A\right), \operatorname{finiteBayesCost}\left(p, L, T, \operatorname{deterministicPostprocess}\left(d\right)\right) \leq \operatorname{finiteBayesCost}\left(p, L, T, k\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DecisionRisk/FixedMarginalGenericFeatures.finite_bayes_cost_minimizer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here Theta, O and A are finite types and Nonempty (O → A) states that an action selector is feasible. The real arrays are p : Theta → ℝ, L : Theta → A → ℝ and T : Theta → O → ℝ. The selector d : O → A induces the point-mass decision deterministicPostprocess(d), and k ranges over all stochastic rules.

At each observation choose an action minimizing its unnormalized posterior loss. The induced point-mass decision minimizes finiteBayesCost over all stochastic rules. The feasibility assumption includes empty observation types even when the action type is empty. The prior, experiment and loss arrays may contain arbitrary real entries.

## References

- Truth anchor: `D5/S3/Estimation/DecisionRisk/FixedMarginalGenericFeatures.finite_bayes_cost_expansion`
- Truth anchor: `D5/S3/Estimation/DecisionRisk/FixedMarginalGenericFeatures.finite_bayes_cost_minimizer`
- Truth anchor: `D5/S3/Estimation/DecisionRisk/FixedMarginalGenericFeatures.generic_quality_iff_reconstruction`
- Dependency: [D5/S3/Estimation/SequentialDecisionRisk/FiniteDeficiencyRiskTransfer](../SequentialDecisionRisk/FiniteDeficiencyRiskTransfer.md)
