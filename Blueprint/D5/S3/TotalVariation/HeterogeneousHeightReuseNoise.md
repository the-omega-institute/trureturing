# Sharp inverse gain with unequal reporting error rates

## Abstract

A decoded reuse mask can be sensitive to a small discrepancy in observed agreement frequencies. If reporting error rates differ from one gate to another, which observed outcome pair gives the largest amplification?

Fix a mask. For each gate draw two independent uniform phases θ and φ on the circle, independently of the phases at all other gates. The first sign uses θ. The second uses θ on a reused gate and φ on a refreshed gate. Conditional on the mask and selected phases, all sign coins are independent and a coin at phase θ has mean cos θ. Thus the ideal agreement probability p is 1/2 for refresh and 3/4 for reuse. After producing the agreement indicators, flip the reported bit at gate i with probability ηᵢ, independently of all ideal observations and other flips.

At one gate write t=2/(1−2η). The forward matrix K has one column for each hidden state r (refresh or reuse). In a column with ideal agreement probability p, the observed agreement probability is (1−η)p+η(1−p), with the remainder assigned to disagreement. Order observed columns as disagreement, agreement and decoded rows as refresh, reuse. The two decoder columns of L are respectively (1+t,−t) and (1−t,t). The displayed algebraic cancellation holds for every real η<1/2. The probability interpretation additionally assumes η≥0.

**Theorem 1.1 (Undoing a binary reporting error).**

$$\forall r,s, \sum_{o} \operatorname{L}\left(r, o\right)\operatorname{K}\left(o, s\right) = \delta_{rs}$$

*Proof.* Machine-checked in Lean as `D5/S3/TotalVariation/HeterogeneousHeightReuseNoise.inverse_gate_cancels_flips` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here the right-hand side is the Kronecker delta on the two hidden states. Substituting p=1/2 or 3/4 in K and multiplying against each decoder row gives that delta. The strict upper bound ensures the denominator 1−2η is nonzero. At η=1/2 the two observation columns coincide and the gate cannot distinguish reuse from refresh.

Let I be any finite gate set with a specified gate j of maximal reporting rate. Assume 0≤ηᵢ<1/2 for every i. Define Aᵢ=1+4/(1−2ηᵢ). Now L is the tensor product of the single-gate decoders. Let H be the space of signed errors e on binary observation words with total mass zero, and v(e)=½∑ₒ|e(o)|. The quantity v(Le) measures the induced mask-weight discrepancy.

**Theorem 1.2 (Which observed contrast has the largest gain?).**

$$\forall C \ge 0, (\forall e \in H, \operatorname{v}\left(Le\right) \le C\operatorname{v}\left(e\right)) \iff \prod_{i} A_{i}-\prod_{i \neq j} A_{i} \le C$$

*Proof.* Machine-checked in Lean as `D5/S3/TotalVariation/HeterogeneousHeightReuseNoise.heterogeneous_reporting_gain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At gate i the two decoder-column ℓ¹ norms are Aᵢ for disagreement and Aᵢ−2 for agreement. Tensor column norms multiply. The all-disagreement word has the largest norm; among words with an agreement, the largest possible norm is reached by replacing the disagreement factor at a gate j maximizing Aᵢ. This choice pays the smallest relative loss 2/Aⱼ. Every pair of distinct words contains a word with an agreement, so half the sum of their norm bounds bounds their TV distance. The all-disagreement word and agreement at gate j alone have opposite signs in every decoded row: the changed coordinate reverses the sign and the other coordinates agree. Their column distance attains the bound. The signed zero-mass contrast of these words has unit TV. Any tied maximum rate supplies such a gate.

With d≥1 gates all at the same rate η, the result becomes [4/(1−2η)]·[1+4/(1−2η)]^(d−1). At η=0 it gives 4·5^(d−1). At six gates and η=0.10 it gives 38,880. For the three unequal rates 1/8,1/5,1/20, the extremal word has agreement at the second gate only and the gain is 18,620/81. The finite-octave experiment draws a shared height across primes; its separately computed noisy gains use the full joint matrix at each octave. The source specifies the distinct sampling law and noisy readout at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7305927615.

## References

- Truth anchor: `D5/S3/TotalVariation/HeterogeneousHeightReuseNoise.heterogeneous_reporting_gain`
- Truth anchor: `D5/S3/TotalVariation/HeterogeneousHeightReuseNoise.inverse_gate_cancels_flips`
- Dependency: [D5/S3/TotalVariation/HeightReuseInverseGain](HeightReuseInverseGain.md)
