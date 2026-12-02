# Fixed-label obstruction from Poisson atom responses

## Abstract

A fixed set of output-atom errors controls the negative forward difference of the scaled physical atom.

**Theorem 1.1 (Exact monomial differences).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/PositiveSeriesForwardDifference.fwdDiff_monomial_at_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/SequentialDecisionRisk/PositiveSeriesForwardDifference.fwdDiff_monomial_at_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The order-q forward difference of the degree-d monomial at zero, with real step h, is the product of q!, the second-kind Stirling number S(d,q), and h^d. The formula includes order zero, degree zero and step zero.

**Definition 1.2 (The reference normalizer).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/PositiveSeriesForwardDifference.poissonNormalizer`

*Formalization.* `D5/S3/Estimation/SequentialDecisionRisk/PositiveSeriesForwardDifference.poissonNormalizer` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use v ≥ 0 with intensity τ = v^L and endpoint base u = N^(−1/L) v. The normalizer is exp(τ) times the square of the sum of u^r for 0 ≤ r < L.

**Definition 1.3 (The simulated all-old singleton).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/PositiveSeriesForwardDifference.augmentedPoissonAtom`

*Formalization.* `D5/S3/Estimation/SequentialDecisionRisk/PositiveSeriesForwardDifference.augmentedPoissonAtom` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a common Markov kernel, let K(r,s,k) be its conditional probability of sending input (r,s,k) to the all-old singleton. Take the expectation of this column under the reference law. The same column is used at every label.

**Theorem 1.4 (The convergent atom series).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/PositiveSeriesForwardDifference.augmentedPoissonAtom_hasSum`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/SequentialDecisionRisk/PositiveSeriesForwardDifference.augmentedPoissonAtom_hasSum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplying the simulated atom by the reference normalizer gives a convergent sum indexed by (r,s,k). Its monomial degree is r + s + Lk and its coefficient is K(r,s,k) times N^(−(r+s)/L)/k!. A probability column makes these coefficients nonnegative.

**Theorem 1.5 (The simulated atom at zero intensity).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/PositiveSeriesForwardDifference.augmentedPoissonAtom_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/SequentialDecisionRisk/PositiveSeriesForwardDifference.augmentedPoissonAtom_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At v = 0, both endpoint lengths and the count are zero. The response is K(0,0,0).

**Definition 1.6 (The physical partition sum).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/PositiveSeriesForwardDifference.physicalPartition`

*Formalization.* `D5/S3/Estimation/SequentialDecisionRisk/PositiveSeriesForwardDifference.physicalPartition` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For horizon N and return length L, include triples with r + s + Lk ≤ N. The summand is u^(r+s+Lk) times binomial(N−r−s−(L−1)k,k). Infeasible triples contribute zero.

**Theorem 1.7 (Finite-label simulation error).**

Lean statement: `D5/S3/Estimation/SequentialDecisionRisk/PositiveSeriesForwardDifference.augmentedPoisson_allOld_error_lower_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/SequentialDecisionRisk/PositiveSeriesForwardDifference.augmentedPoisson_allOld_error_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use fixed intensities (j h)^L for j from zero through q, with h ≥ 0. Each absolute difference between the simulated and physical atom masses is at most the common error ε. In the proof, the simulated atom has nonnegative forward difference after multiplication by the reference normalizer, by the monomial formula and its convergent series. Apply the same difference to the physical atom after multiplying it by the reference normalizer. The positive part of the negative difference, divided by the sum of the reference normalizers at the nodes weighted by binomial(q,j), is at most ε. This constrains simulation from the reference experiment to the physical observation. An eventwise error bound, in particular total variation, bounds the singleton errors used here.

The one-loop free-endpoint application uses the tiling description in which r and s are the lengths of the two private endpoint fragments and k counts complete private returns. In that description the binomial coefficient counts choices of the complete private tiles after shrinking them to marked units. The all-old word has weight one and is the unique maximal-payoff word when the private payoff is strictly lower. Thus the input to the theorem is the reciprocal partition sum at each label. These identifications use the combinatorial parsing of the physical word experiment.

## References

- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/PositiveSeriesForwardDifference.augmentedPoissonAtom`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/PositiveSeriesForwardDifference.augmentedPoissonAtom_hasSum`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/PositiveSeriesForwardDifference.augmentedPoissonAtom_zero`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/PositiveSeriesForwardDifference.augmentedPoisson_allOld_error_lower_bound`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/PositiveSeriesForwardDifference.fwdDiff_monomial_at_zero`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/PositiveSeriesForwardDifference.physicalPartition`
- Truth anchor: `D5/S3/Estimation/SequentialDecisionRisk/PositiveSeriesForwardDifference.poissonNormalizer`
- Dependency: [D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion](PoissonEndpointDeletion.md)
