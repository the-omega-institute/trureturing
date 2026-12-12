# Right-localized contraction powers with a truncated bound

## Abstract

A truncated trace-norm bound for right-localized differences of contraction powers.

**Theorem 1.1 (Trace norm with a truncated commutator coefficient).**

$$\forall H \in CompleteComplexHilbertSpace, S \in \operatorname{BoundedComplexOperator}\left(H\right), T \in \operatorname{BoundedComplexOperator}\left(H\right), W \in \operatorname{BoundedComplexOperator}\left(H\right), hS \in \left\lVert S \right\rVert \le 1, hT \in \left\lVert T \right\rVert \le 1, hD \in \operatorname{IsTraceClass}\left(\left(S - T\right) \cdot W\right), hC \in \operatorname{IsTraceClass}\left(T \cdot W - W \cdot T\right), n \in Nat,\; \exists hE \in \operatorname{IsTraceClass}\left(\left(S^{n} - T^{n}\right) \cdot W\right),\; \operatorname{traceNorm}\left(\left(S^{n} - T^{n}\right) \cdot W, hE\right) \le n \cdot \operatorname{traceNorm}\left(\left(S - T\right) \cdot W, hD\right) + (\sum_{i \in \operatorname{range}\left(n\right)} \operatorname{min}\left(2, i \cdot \left\lVert S - T \right\rVert\right)) \cdot \operatorname{traceNorm}\left(T \cdot W - W \cdot T, hC\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/TraceClass/LocalizedPowerDifferenceTruncated.traceNorm_localized_power_difference_truncated_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let S and T be contractions on a complete complex Hilbert space and W any bounded endomorphism. Write D = (S − T)W, C = TW − WT and E_n = (S^n − T^n)W. If D and C are trace class, then so is E_n for every natural n. The norm of S − T is the operator norm. Each trace norm is evaluated with its corresponding trace-class witness.

The right-sided recurrence is E_{k+1} = E_k T + S^k D + (S^k − T^k)C, with E_0 = 0. The trace-ideal inequalities give the witness and the trace-norm increment at each step. The operator-norm difference of the kth powers is bounded by two by contraction and by k times the norm of S − T by the ordinary power perturbation estimate. Taking the minimum before summing gives the stated coefficient.

This repository derivation formalizes the truncated finite-power bound in equation (12), with the vanishing i = 0 summand included. For n ≥ 1 the commutator coefficient is at most 2(n − 1). This linear growth supplies the finite-power estimate to pair with the binomial first moment in equation (13). The binomial summation and the spatial pinching theorem are separate analytic steps. [Fractional Cauchy-window pinching proof, equations (11)–(13)](https://github.com/the-omega-institute/trureturing-books/issues/9851#issuecomment-7610095595).

Classical related results include Peller's perturbation and commutator formulas for contractions and Aleksandrov and Peller's quasicommutator estimates. The attribution of this two-input estimate is to the repository derivation in equation (12). [Peller, Theorems 4.1 and 4.5](https://arxiv.org/abs/0805.4370) and [Aleksandrov and Peller, Section 11](https://arxiv.org/abs/0908.3623).

At n = 0 the bound is zero. At n = 1 it is equality since E_1 = D and the only summand vanishes. The following sharpness examples are hand calculations. Fix n ≥ 2 and m ≥ n. On the complex space with orthonormal basis e_0 through e_{2m}, let T shift each basis vector one place to the right and send e_{2m} to zero. Let S be the same shift with a minus sign at the step from e_m to e_{m+1}. Let W project onto the span of e_0 through e_{m−1}. Then D = 0, C sends e_{m−1} to e_m and vanishes on the other basis vectors, and the norm of S − T is two. The only nonzero images under E_n are those of e_j for m+1−n ≤ j ≤ m−1. They are −2e_{j+n}, so the trace norm is 2(n − 1), attaining the commutator bound at norm difference two.

On the complex line take S = W = 1 and T = 1 − epsilon for 0 < epsilon < 1. Then C = 0 and the ratio of the trace norms of E_n and D is the sum of the first n powers of 1 − epsilon, starting at power zero. For fixed n ≥ 1 this tends to n as epsilon tends to zero, so the coefficient of the localized first difference is sharp.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/TraceClass/LocalizedPowerDifferenceTruncated.traceNorm_localized_power_difference_truncated_le`
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/Banach](Banach.md)
- Dependency: [D5/S3/Quantum/Analysis/TrotterProduct](../TrotterProduct.md)
