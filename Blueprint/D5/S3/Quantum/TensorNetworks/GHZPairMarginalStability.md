# Weighted pair-marginal stability of the constant-word support

## Abstract

The least and greatest cut costs determine the full region of energy, leakage, and distance.

For a chain of n qubits, Words denotes the computational words. Densities denotes the positive matrices of trace one on those words. Weights assigns a nonnegative real number to each unordered pair of distinct sites. The predicate CutExtrema says that m and M bound the cut costs of all nonconstant words from below and above, and that nonconstant words attain both costs.

Write E for the mean cut cost, q for the population outside the constant words, and D for half the trace norm of the difference. InFace denotes support on the constant words. ComponentSupport denotes support on words that are constant along every positive-weight edge and hence throughout each positive-weight component.

**Theorem 1.1 (Weighted disagreement is a cut expectation).**

$$\forall n \in Nat,\; \forall w \in Weights\left(n\right),\; \forall rho \in Densities\left(n\right),\; E\left(w, rho\right) = PairSum\left(w, rho\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.disagreement_eq_pairMarginals` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

PairSum is the sum over distinct pairs of their weights times the probability of unequal bits in their two-site reductions. At n equal to two this uses the whole system. The complement coordinates in each partial trace sum to the population of all words with those retained bits. Exchanging the order of sums gives the mean cut cost. The budget theorem uses this identity for both its hypothesis and witness.

**Theorem 1.2 (Nontrivial cut extrema exist).**

$$\forall n \in Nat,\; \forall w \in Weights\left(n\right),\; (2 \le n) \Rightarrow (\exists m \in Real,\; \exists M \in Real,\; CutExtrema\left(w, m, M\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.exists_cutExtrema` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The word with a zero at site zero and a one elsewhere is nonconstant when at least two sites are present. The two extrema are attained on this nonempty finite set. Their costs may coincide.

**Theorem 1.3 (Zero disagreement gives componentwise constant support).**

$$\forall n \in Nat,\; \forall w \in Weights\left(n\right),\; \forall rho \in Densities\left(n\right),\; (E\left(w, rho\right) = 0) \Leftrightarrow (ComponentSupport\left(w, rho\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.disagreement_eq_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A word has zero cut cost exactly when it is constant on each connected component of the positive-weight graph. Nonnegative summands force every other population to vanish. Positivity forces its entire row and column to vanish.

**Theorem 1.4 (Energy bounds at fixed leakage).**

$$\forall n \in Nat,\; \forall w \in Weights\left(n\right),\; \forall m \in Real,\; \forall M \in Real,\; (CutExtrema\left(w, m, M\right)) \Rightarrow (\forall rho \in Densities\left(n\right),\; m \cdot leakage\left(rho\right) \le E\left(w, rho\right) \le M \cdot leakage\left(rho\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.disagreement_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Constant words have zero cut cost. Each other word has cut cost between the minimum and maximum nontrivial cut costs. Multiply these bounds by the word populations and sum.

**Theorem 1.5 (Leakage is a lower bound on distance).**

$$\forall n \in Nat,\; \forall rho \in Densities\left(n\right),\; \forall sigma \in Densities\left(n\right),\; (InFace\left(sigma\right)) \Rightarrow (leakage\left(rho\right) \le D\left(rho, sigma\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.leakage_le_traceDistance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The supported comparison contributes zero population on the excluded words. The diagonal difference there is bounded by the diagonal of its positive part. Its trace equals the trace distance because the full difference has trace zero.

**Theorem 1.6 (Square root of leakage bounds the distance).**

$$\forall n \in Nat,\; \forall rho \in Densities\left(n\right),\; \exists sigma \in Densities\left(n\right),\; (InFace\left(sigma\right)) \land (D\left(rho, sigma\right) \le \sqrt{leakage\left(rho\right)})$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.exists_supported_traceDistance_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For strictly interior leakage, project the purified state on the system support and normalize by the square root of the retained mass. The two orthogonal components give a pure-state difference of trace norm twice the square root of leakage. Partial trace contracts this distance. At zero leakage the input is supported. At unit leakage use any supported density and the general upper bound of one.

**Theorem 1.7 (The support face admits a nearest density).**

$$\forall n \in Nat,\; \forall rho \in Densities\left(n\right),\; \exists d \in Real,\; \exists sigma \in Densities\left(n\right),\; ((InFace\left(sigma\right)) \land (D\left(rho, sigma\right) = d)) \land (\forall tau \in Densities\left(n\right),\; (InFace\left(tau\right)) \Rightarrow (d \le D\left(rho, tau\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.exists_nearestDistance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The supported face is the compact physical fiber obtained by setting all excluded rows to zero. It contains a constant-word basis density. The continuous trace distance attains its minimum on this face.

**Theorem 1.8 (Exact joint region of disagreement, leakage, and distance).**

$$\forall n \in Nat,\; \forall w \in Weights\left(n\right),\; \forall m \in Real,\; \forall M \in Real,\; (CutExtrema\left(w, m, M\right)) \Rightarrow (\forall e \in Real,\; \forall q \in Real,\; \forall d \in Real,\; (\exists rho \in Densities\left(n\right),\; ((E\left(w, rho\right) = e) \land (leakage\left(rho\right) = q)) \land (\exists sigma \in Densities\left(n\right),\; ((InFace\left(sigma\right)) \land (D\left(rho, sigma\right) = d)) \land (\forall tau \in Densities\left(n\right),\; (InFace\left(tau\right)) \Rightarrow (d \le D\left(rho, tau\right))))) \Leftrightarrow (((0 \le q \le 1) \land (m \cdot q \le e \le M \cdot q)) \land (q \le d \le \sqrt{q})))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.exact_joint_region` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive leakage q, choose a unit vector outside the constant words with cut expectation e/q by mixing the two cut extrema. When they coincide, take one extremal word. Pair this vector with a constant word and form the density block with diagonal entries 1 − q and q and coherence equal to the square root of d squared minus q squared. Its determinant q − d squared is nonnegative. Unit leakage forces d to equal one and the coherence to vanish. A positive trace-preserving compression to the plane sends every supported comparison to its constant basis state. At q equal to zero the only feasible triple is the origin, attained by a constant word.

**Theorem 1.9 (Sharp leakage and trace-distance budgets).**

$$\forall n \in Nat,\; \forall w \in Weights\left(n\right),\; \forall m \in Real,\; \forall M \in Real,\; (CutExtrema\left(w, m, M\right)) \Rightarrow (\forall epsilon \in Real,\; (0 \le epsilon) \Rightarrow ((\forall rho \in Densities\left(n\right),\; (PairSum\left(w, rho\right) \le epsilon) \Rightarrow ((leakage\left(rho\right) \le p\left(m, epsilon\right)) \land (\exists sigma \in Densities\left(n\right),\; (InFace\left(sigma\right)) \land (D\left(rho, sigma\right) \le \sqrt{p\left(m, epsilon\right)})))) \land (\exists rho \in Densities\left(n\right),\; ((PairSum\left(w, rho\right) \le epsilon) \land (leakage\left(rho\right) = p\left(m, epsilon\right))) \land (\exists sigma \in Densities\left(n\right),\; ((InFace\left(sigma\right)) \land (D\left(rho, sigma\right) = \sqrt{p\left(m, epsilon\right)})) \land (\forall tau \in Densities\left(n\right),\; (InFace\left(tau\right)) \Rightarrow (\sqrt{p\left(m, epsilon\right)} \le D\left(rho, tau\right)))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.sharp_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let p equal one when m is zero, and the minimum of one and epsilon divided by m when m is positive. Every input within the observed budget has leakage at most p and admits a supported comparison at trace distance at most the square root of p. At energy m times p the upper edge of the joint region gives one density attaining both bounds. This includes zero budget with positive m, which forces zero leakage, and zero minimum, which allows unit leakage.

## References

- Truth anchor: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.disagreement_bounds`
- Truth anchor: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.disagreement_eq_pairMarginals`
- Truth anchor: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.disagreement_eq_zero_iff`
- Truth anchor: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.exact_joint_region`
- Truth anchor: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.exists_cutExtrema`
- Truth anchor: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.exists_nearestDistance`
- Truth anchor: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.exists_supported_traceDistance_le`
- Truth anchor: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.leakage_le_traceDistance`
- Truth anchor: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.sharp_budget`
- Dependency: [D5/S3/Quantum/Divergence/FaithfulConditionalGap](../Divergence/FaithfulConditionalGap.md)
- Dependency: [D5/S3/Quantum/Entanglement/ConicalDesignConcurrenceComparability](../Entanglement/ConicalDesignConcurrenceComparability.md)
- Dependency: [D5/S3/Quantum/Fibers/PhysicalFiber](../Fibers/PhysicalFiber.md)
- Dependency: [D5/S3/Quantum/Foundation/FiniteDensityPurification](../Foundation/FiniteDensityPurification.md)
- Dependency: [D5/S3/Quantum/TensorNetworks/OpenBoundaryMPSNoiseInstability](OpenBoundaryMPSNoiseInstability.md)
