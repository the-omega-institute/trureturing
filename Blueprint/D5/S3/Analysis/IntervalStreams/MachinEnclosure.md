# Rational intervals from the Machin combination

## Abstract

The rational intervals between consecutive partial sums of the Machin combination have an explicit width, are strictly nested, shrink by more than a factor of twenty-five at every step, and are shorter than any given positive rational number from a computable index on.

Let A(M) be the sum of (−1)^k x^(2k+1)/(2k+1) over all k below M for x = 1/5, and let B(M) be the same sum for x = 1/239. The interval with index M has the lower endpoint L(M) = 16 min(A(M), A(M+1)) − 4 max(B(M), B(M+1)) and the upper endpoint U(M) = 16 max(A(M), A(M+1)) − 4 min(B(M), B(M+1)). Its width is W(M) = U(M) − L(M).

All values are exact finite ratios, and the theorems hold from M = 0 on. They do not mention the number π, and they do not say to which real number the intervals shrink.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The width of an interval).**

$$\forall M \in \mathbb{N},\; \operatorname{W}\left(M\right) = \frac{16}{5^{2 \cdot M + 1} \cdot {(2 \cdot M + 1)}} + \frac{4}{239^{2 \cdot M + 1} \cdot {(2 \cdot M + 1)}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/MachinEnclosure.machin_width` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two summands are the first omitted terms of the two alternating sums, multiplied by 16 and by 4.

This is Omega.Arithmetic.Machin.machinEnclosure_width.

**Theorem 1.2 (The intervals are strictly nested).**

$$\forall M \in \mathbb{N},\; \left(\operatorname{L}\left(M\right) < \operatorname{L}\left(M + 1\right) \land \operatorname{L}\left(M + 1\right) < \operatorname{U}\left(M + 1\right)\right) \land \operatorname{U}\left(M + 1\right) < \operatorname{U}\left(M\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/MachinEnclosure.machin_strictly_nested` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every interval lies in the interior of the preceding one, and no interval is a single point.

This is Omega.Arithmetic.Machin.machinEnclosure_strict.

**Theorem 1.3 (Each step shrinks the width by more than a factor of twenty-five).**

$$\forall M \in \mathbb{N},\; \operatorname{W}\left(M + 1\right) < \frac{\operatorname{W}\left(M\right)}{25}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/MachinEnclosure.machin_width_ratio` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The theorem bounds the quotient of consecutive widths from above. It does not state the limit of these quotients.

This is Omega.Arithmetic.Machin.machinEnclosure_width_succ_lt.

**Theorem 1.4 (A computable index for every precision).**

$$\forall e \in PositiveRationals,\; \forall M \in \mathbb{N},\; \operatorname{index}\left(e\right) \le M \Rightarrow \operatorname{W}\left(M\right) < e$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/MachinEnclosure.machin_width_below` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For e = a/b the index is log₂(4b/a)/4 + 1. The quotients and the logarithm are those of natural numbers, rounded down.

This is Omega.Arithmetic.Machin.machinEnclosure_precision.

## References

- Truth anchor: `D5/S3/Analysis/IntervalStreams/MachinEnclosure.machin_strictly_nested`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/MachinEnclosure.machin_width`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/MachinEnclosure.machin_width_below`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/MachinEnclosure.machin_width_ratio`
