# Exact two-state products at marked boundaries

## Abstract

Exact marked two-state compression and physical periodic cycle rates.

Assume each marked edge carries one of the original wrapped return matrices before the common reward is added. Each piece uses its actual edges in order and has its own physical duration, including the closing mark.

**Theorem 1.1 (Every row of a rewarded closing product has a redundant zero column).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61ExactMarkedTwoState.originalClosingProduct_markedColumns`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61ExactMarkedTwoState.originalClosingProduct_markedColumns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any prefix and any closing marked edge, let A be the three-state product of the rewarded matrices for the full word. In every row i, A(i,0) = min(A(i,1),A(i,2)). Under the literal guard |z₀ − z₁| ≤ 1, the two cross-row penalties are both nonnegative and every row has a zero penalty in at least one retained column. The row identity survives entrywise rewards of any real size and multiplication by an arbitrary left prefix.

**Theorem 1.2 (The reduced matrix gives the exact embedded update).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61ExactMarkedTwoState.endpointUpdate_embed`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61ExactMarkedTwoState.endpointUpdate_embed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Embed any two scores u,v as E(u,v) = (min(u,v),u,v). For i,j ∈ {0,1}, the reduced matrix is Q(i,j) = min(A(0,j+1),A(i+1,j+1)). The update from E(u,v) by an A with the row identity is E applied to the update by Q from (u,v). The minimum over both rows that contribute to each reduced row keeps every candidate from original state zero.

Reduction also commutes with a common reward shift. For a product A followed by B, reduction commutes with min-plus multiplication when A has the row identity.

**Theorem 1.3 (The reduced pieces preserve the free-endpoint Bob payoff).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61ExactMarkedTwoState.matrixMinimum_markedPieces`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61ExactMarkedTwoState.matrixMinimum_markedPieces` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every list of pieces whose closing edge is an original mark, the three-state payoff of the concatenated rewarded word equals the two-state payoff of the list of compressed products. Free Bob starts are represented by zero scores in both systems, and the final minimum of E(u,v) equals min(u,v). The equality holds for pieces of unequal physical duration and for the empty list.

**Theorem 1.4 (The signed coordinate clips and the center pays an interval-distance penalty).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61ExactMarkedTwoState.closingProduct_normalForm`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61ExactMarkedTwoState.closingProduct_normalForm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a reduced closing product Q and embedded input E(u,v), write y = u − v and c = (u + v)/2. Put a = Q(1,0) − Q(0,0), b = Q(1,1) − Q(0,1), and let I have endpoints min(a,b) and max(a,b). If t is y clipped to I, the output signed coordinate is t + Q(0,0) − Q(1,1) when b ≤ a and Q(1,0) − Q(0,1) − t when a ≤ b. The center advances by half the smaller of the diagonal and cross sums, minus half the distance from y to I. The free payoff at a marked boundary is c − |y|/2.

With the actual closing guard z, the output signed coordinate lies in [−(1 + z₀ − z₁), 1 + z₁ − z₀], independently of the prefix and reward. For both cuts independently chosen from zero and one, all these intervals lie in [−2,2].

**Theorem 1.5 (Compression preserves the minimum cycle mean of the product).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61ExactMarkedTwoState.cycleMean_reduce`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61ExactMarkedTwoState.cycleMean_reduce` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any three-state matrix A satisfying the row identity, the minimum of its eight simple-cycle means equals the minimum of Q(0,0), Q(1,1) and (Q(0,1) + Q(1,0))/2 for its reduced matrix Q. An additive eigenvector of Q lifts through the marked-boundary embedding.

**Theorem 1.6 (The repeated payoff is normalized by original edge count).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61ExactMarkedTwoState.repeatWalk_rate_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61ExactMarkedTwoState.repeatWalk_rate_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any legal P-to-P period w ending in a matrix with the row identity, its n-fold repetition is a legal walk of length n times the original length of w. For a nonempty period, the free-endpoint payoff of these repetitions divided by their physical length converges to the minimum cycle mean of the compressed whole-period product divided by the length of w. In a concatenation of unequal pieces, the duration of w is the sum of the original piece lengths.

**Theorem 1.7 (Capped physical rates and capped periodic cycle rates have the same least upper bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61ExactMarkedTwoState.cappedCycleRates_isLUB`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61ExactMarkedTwoState.cappedCycleRates_isLUB` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix any cap D and reward e and assume every marked edge uses a literal wrapped return. The eligible periods are all nonempty legal P-to-P concatenations of pieces of length at most D, each with its only mark at the end. The periodic rate of each such word uses the compressed product of the whole word and divides its minimum cycle mean by the word's physical length.

The zero-start free payoff of one copy is at most the cycle mean of its product. Every repetition remains eligible, so the periodic rate is a limit of capped physical rates. Thus the two rate sets have identical upper bounds, and any least upper bound of the physical rates is a least upper bound of the cycle rates. Under the positive-return cap hypotheses and the free-endpoint value-limit hypotheses, this least upper bound gives the original value.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61ExactMarkedTwoState.cappedCycleRates_isLUB`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61ExactMarkedTwoState.closingProduct_normalForm`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61ExactMarkedTwoState.cycleMean_reduce`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61ExactMarkedTwoState.endpointUpdate_embed`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61ExactMarkedTwoState.matrixMinimum_markedPieces`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61ExactMarkedTwoState.originalClosingProduct_markedColumns`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61ExactMarkedTwoState.repeatWalk_rate_tendsto`
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61FiniteIntermarkCap](Q61FiniteIntermarkCap.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61OriginalReturnAxes](Q61OriginalReturnAxes.md)
