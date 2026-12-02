# Transport to two adjacent grid points

## Abstract

The cut distance from an integer-grid distribution to the adjacent law of the same mean is determined by its two tail overshoots.

**Definition 1.1 (Cumulative mass across a grid cut).**

Lean statement: `D5/S3/Topology/Measures/AdjacentGridTransport.cumulative`

*Formalization.* `D5/S3/Topology/Measures/AdjacentGridTransport.cumulative` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The cut following j carries the total mass on sites i at most j.

**Definition 1.2 (Cumulative masses of the adjacent law).**

Lean statement: `D5/S3/Topology/Measures/AdjacentGridTransport.adjacentCut`

*Formalization.* `D5/S3/Topology/Measures/AdjacentGridTransport.adjacentCut` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In the adjacent probability-law regime the weights at k and k+1 are 1-t and t. Their cumulative mass is zero before k, 1-t at k, and one after k.

**Theorem 1.3 (The quadratic remainder at an arbitrary cut).**

$$\forall n \in N,\; \forall k \in \operatorname{Fin}\left(n\right),\; \forall p \in \operatorname{Fin}\left(n\right) \to R,\; \forall t \in R,\; \left(\left(\left(\forall i \in \operatorname{Fin}\left(n\right),\; 0 \le p\left(i\right)\right) \land \sum_{i}(p\left(i\right)) = 1\right) \land \sum_{i}(i \cdot p\left(i\right)) = k + t\right) \Rightarrow \left(\sum_{j}(\left|\operatorname{cumulative}\left(p, j\right) - \operatorname{adjacentCut}\left(k, j, t\right)\right|) = \sum_{i}(\operatorname{max}\left(k - i, 0\right) \cdot p\left(i\right)) + \sum_{i}(\operatorname{max}\left(i - \left(k + 1\right), 0\right) \cdot p\left(i\right)) + \left|\sum_{i}(\operatorname{max}\left(k - i, 0\right) \cdot p\left(i\right)) - \sum_{i}(\operatorname{max}\left(i - \left(k + 1\right), 0\right) \cdot p\left(i\right))\right| \land \left(\sum_{j}(\left|\operatorname{cumulative}\left(p, j\right) - \operatorname{adjacentCut}\left(k, j, t\right)\right|) \le 2 \cdot \left(\sum_{i}(\operatorname{max}\left(k - i, 0\right) \cdot p\left(i\right)) + \sum_{i}(\operatorname{max}\left(i - \left(k + 1\right), 0\right) \cdot p\left(i\right))\right) \land \left(2 \cdot \left(\sum_{i}(\operatorname{max}\left(k - i, 0\right) \cdot p\left(i\right)) + \sum_{i}(\operatorname{max}\left(i - \left(k + 1\right), 0\right) \cdot p\left(i\right))\right) \le \sum_{i}(\left(i - k\right) \cdot \left(i - \left(k + 1\right)\right) \cdot p\left(i\right)) \land \sum_{i}(\left(i - k\right) \cdot \left(i - \left(k + 1\right)\right) \cdot p\left(i\right)) = 2 \cdot \left(\sum_{i}(\operatorname{max}\left(k - i, 0\right) \cdot p\left(i\right)) + \sum_{i}(\operatorname{max}\left(i - \left(k + 1\right), 0\right) \cdot p\left(i\right))\right) + \sum_{i}(\left(\operatorname{max}\left(k - i, 0\right) + \operatorname{max}\left(i - \left(k + 1\right), 0\right)\right) \cdot \left(\operatorname{max}\left(k - i, 0\right) + \operatorname{max}\left(i - \left(k + 1\right), 0\right) - 1\right) \cdot p\left(i\right))\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/AdjacentGridTransport.cut_distance_tail_remainder` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix any grid site k and let t be the mean minus k. The comparison profile is zero before k, 1-t at k and one after k. These formulas also apply at the final site or when t lies outside the unit interval.

Let s be the distance from a site to the integer interval [k,k+1]. Its expected value is the sum of both tail overshoots. At each integer site the quadratic cost is s(s+1). Twice the mean distance therefore leaves exactly the mean of s(s-1). The residual is nonnegative, and it vanishes precisely when all positive mass has distance zero or one.

For example, equal masses at 0 and 3 compared at k=1 give two overshoots of one half. The cut discrepancy is one, and twice the total overshoot and the quadratic cost are both two.

**Theorem 1.4 (Tail overshoots determine the cut distance).**

$$\forall n \in N,\; \forall k \in \operatorname{Fin}\left(n\right),\; \forall p \in \operatorname{Fin}\left(n\right) \to R,\; \forall t \in R,\; \left(\left(k + 1 < n \land \left(\left(\forall i \in \operatorname{Fin}\left(n\right),\; 0 \le p\left(i\right)\right) \land \sum_{i}(p\left(i\right)) = 1\right)\right) \land \left(\left(0 \le t \land t \le 1\right) \land \sum_{i}(i \cdot p\left(i\right)) = k + t\right)\right) \Rightarrow \left(\sum_{j}(\left|\operatorname{cumulative}\left(p, j\right) - \operatorname{adjacentCut}\left(k, j, t\right)\right|) = \sum_{i}(\operatorname{max}\left(k - i, 0\right) \cdot p\left(i\right)) + \sum_{i}(\operatorname{max}\left(i - \left(k + 1\right), 0\right) \cdot p\left(i\right)) + \left|\sum_{i}(\operatorname{max}\left(k - i, 0\right) \cdot p\left(i\right)) - \sum_{i}(\operatorname{max}\left(i - \left(k + 1\right), 0\right) \cdot p\left(i\right))\right| \land \sum_{j}(\left|\operatorname{cumulative}\left(p, j\right) - \operatorname{adjacentCut}\left(k, j, t\right)\right|) \le \sum_{i}(\left(i - k\right) \cdot \left(i - \left(k + 1\right)\right) \cdot p\left(i\right))\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/AdjacentGridTransport.cut_distance_eq_and_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Indices run from zero through n-1. The cut distance sums absolute differences of cumulative masses. A mass on the left crosses k-i cuts before reaching k; a mass on the right crosses i-k-1 cuts before reaching k+1. These contributions give the two expected positive-part overshoots.

The common mean fixes the discrepancy at the central cut as the signed difference between the overshoots. The sum of both overshoots and the absolute central discrepancy equals twice the larger overshoot. At each integer site the quadratic excess dominates twice either one-sided distance.

For sharpness take weights one half each at 0 and 2 and compare them with unit mass at 1. With k=1 and t=0 the discrepancies at cuts 0 and 1 both have magnitude one half. The cut distance and expected quadratic excess are both one.

## References

- Truth anchor: `D5/S3/Topology/Measures/AdjacentGridTransport.adjacentCut`
- Truth anchor: `D5/S3/Topology/Measures/AdjacentGridTransport.cumulative`
- Truth anchor: `D5/S3/Topology/Measures/AdjacentGridTransport.cut_distance_eq_and_le`
- Truth anchor: `D5/S3/Topology/Measures/AdjacentGridTransport.cut_distance_tail_remainder`
