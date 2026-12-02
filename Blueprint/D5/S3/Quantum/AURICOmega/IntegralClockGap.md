# The integral logarithmic clock gap

## Abstract

Exact ratio separation for the nonzero integer mixed Gram clock discrepancy.

**Theorem 1.1 (The sharp arithmetic separation of a product and a multiple of N).**

Lean statement: `D5/S3/Quantum/AURICOmega/IntegralClockGap.mixed_gram_ratio_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/IntegralClockGap.mixed_gram_ratio_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let N=n+3, let Q=(N−1)², and let q=N(N−2)=Q−1. For natural overlaps u,v at most N−1 and a natural w, set p=uv and r=Nw. If p differs from r, either p<r and pQ≤rq, or r<p and rQ≤pq.

When both products are positive, their larger-to-smaller ratio is at least Q/(Q−1). If the smaller product is at most q, a single integer increment suffices. In the exceptional case p=Q<r, the fact that r is a multiple of N gives at least a two-unit increment. This establishes the exact rational comparison used by the logarithmic clock.

**Theorem 1.2 (The exact arithmetic equality case).**

Lean statement: `D5/S3/Quantum/AURICOmega/IntegralClockGap.mixed_gram_ratio_gap_eq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/IntegralClockGap.mixed_gram_ratio_gap_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same bounds on u and v, equality in either oriented cross-multiplied comparison with unequal products holds exactly at p=Q and r=q. For p<r a one-unit equality would force r=Q, inconsistent with its divisibility by N, and a larger increment forces strict separation. For r<p, equality forces r=q and p=q+1. The arithmetic statement includes zero inputs.

**Theorem 1.3 (The three overlaps on the equality shell).**

Lean statement: `D5/S3/Quantum/AURICOmega/IntegralClockGap.mixed_gram_ratio_gap_eq_iff_overlaps`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/IntegralClockGap.mixed_gram_ratio_gap_eq_iff_overlaps` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equality holds exactly when u=v=N−1 and w=N−2. The bounds on u and v force both to attain N−1 when their product equals Q. The positive factor N cancels from Nw=N(N−2).

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/IntegralClockGap.mixed_gram_ratio_gap`
- Truth anchor: `D5/S3/Quantum/AURICOmega/IntegralClockGap.mixed_gram_ratio_gap_eq_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/IntegralClockGap.mixed_gram_ratio_gap_eq_iff_overlaps`
