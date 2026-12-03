# Quadratic bounds for the return reward

## Abstract

Quadratic upper bounds for offline min-plus payoffs with marked returns.

In the three-state complete-Bob game, Alice fixes a legal walk. Bob's raw scores start at zero and update on an edge f by F_f(x)ⱼ = minᵢ(xᵢ + M_f(i,j)). Both Bob endpoints are free, so the physical payoff is the least final score. A reward e adds e to all nine entries of each marked matrix, increasing the payoff by e for each marked occurrence. The loss of an unperturbed step or word is the drop in the mean μ of the three raw scores.

**Theorem 1.1 (The four marked matrices reset at their singleton guards).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.wrappedReturnMatrix_starReset`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.wrappedReturnMatrix_starReset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The four wrapped C → P branches have guards z = (z₁,z₂), with z₁ and z₂ independently equal to 2 or 3 according to their Boolean cuts. Put U = (−s,z₁−s,z₂−s) with s = (z₁+z₂)/3. The unperturbed matrix entry is −Uⱼ plus a residual, whose three rows are (0,z₁,z₂), (−z₁,0,1), and (−z₂,1,0).

For every choice of the two cuts, the matrix satisfies the reset conditions at U. The mean of U is zero, the diagonal candidates and those in row or column zero all tie at zero, and every candidate is nonnegative. The update at U therefore gives raw zero.

**Theorem 1.2 (The loss on a preceding mark controls the next block's deviation from zero start).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.block_gap_le_loss_add_twice_markLoss`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.block_gap_le_loss_add_twice_markLoss` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose a matrix A satisfies the reset conditions at a mean-zero guard U. For any raw input x let ℓ = μ(x) − μ(F_A(x)). The diagonal deficits are nonnegative and sum to 3ℓ. The tied comparisons through row and column zero bound the spread of x − U by that sum, and every output coordinate lies between the minimum and maximum of x − U. The spread of the output is thus at most 3ℓ, and centering its three coordinates at their mean gives sup norm at most 2ℓ.

For any following word of three-state matrices, any lower bound g on its loss from raw zero is also a lower bound on its loss from F_A(x) plus 2ℓ. A common score shift preserves a word's loss, and the same matrix word is nonexpansive in sup norm, so the comparison uses the centered output of the actual preceding step.

**Theorem 1.3 (Disjoint inter-mark blocks charge the physical loss).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.interMark_reciprocal_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.interMark_reciprocal_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume every edge has nonpositive diagonal sum, all marks land at P, and each marked matrix satisfies the reset conditions at some guard. Assume that every legal walk from P containing a mark loses at least c/n from raw zero, where n is its length.

For any legal walk from any vertex and raw input, let r be its mark count and L its loss. Take the disjoint blocks that begin immediately after a mark and end with the next mark. Their positive lengths nᵢ sum to at most the walk length, and their number is max(r−1,0). For each block, c/nᵢ is bounded by its actual loss plus twice the preceding mark's loss. The block losses sum to at most L, and the preceding marks are distinct and also have total loss at most L, since all step losses are nonnegative. Thus the sum of c/nᵢ is at most 3L.

**Theorem 1.4 (The loss grows quadratically in the number of marks after the first).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.wordLoss_ge_quadratic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.wordLoss_ge_quadratic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the inter-mark hypotheses with c ≥ 0, any walk of length at most T has loss at least (c/3) max(r−1,0)²/T from any raw input, where r counts the marked occurrences. Cauchy–Schwarz bounds the sum of the reciprocal block lengths using their total length. When T is zero, the lower bound is zero.

**Theorem 1.5 (Quadratic-integer separation gives an inverse-length loss gap).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.zeroStart_gap_of_quadraticEntries`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.zeroStart_gap_of_quadraticEntries` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take d > 0 and C > 0. Suppose every matrix entry, multiplied by d, lies in ℤ[√2] and has absolute conjugate at most dC after scaling. For any word of positive length n starting at raw zero, each terminal score is an attained sum of n entries. The endpoint mean μ therefore satisfies 3dμ ∈ ℤ[√2] with absolute conjugate at most 3dCn. If μ < 0, the absolute norm of 3dμ is a positive integer, so the loss from raw zero is at least 1/((3d)²Cn).

**Theorem 1.6 (Excluding a tight zero-start execution makes the final mean negative).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.endpointMean_neg_of_not_tight`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.endpointMean_neg_of_not_tight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose every edge has nonpositive diagonal sum. For any legal walk from any vertex, if the walk from raw zero fails tightness for the identity assignment with zero edge caps and zero vertex potential, its final mean is strictly negative. Here tightness requires each diagonal sum to be zero and each diagonal candidate to attain its column minimum at the physical prefix scores.

**Theorem 1.7 (An inverse-length gap bounds the rewarded physical payoff).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.matrixMinimum_reward_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.matrixMinimum_reward_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the inter-mark hypotheses with c > 0, for e ≥ 0 the rewarded physical payoff of any legal walk of length at most T is at most e + e²T/(4(c/3)). The least final score is bounded by the mean. Starting at raw zero, the rewarded mean is er − L. Completing the square in r after applying the quadratic loss bound yields the estimate, including walks with no marks.

**Theorem 1.8 (The wrapped returns give an explicit finite-horizon coefficient).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.matrixMinimum_wrappedReturn_reward_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.matrixMinimum_wrappedReturn_reward_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let d,C > 0 and e ≥ 0. Suppose all edge matrices have nonpositive diagonal sum and every entry scaled by d lies in ℤ[√2] with absolute conjugate at most dC. Every marked edge must land at P and have one of the four wrapped matrices. Assume the unperturbed final mean from raw zero is strictly negative for every legal walk from P containing a mark.

Any legal walk from any start with length at most T then has physical payoff at most e + (3(3d)²C/4)e²T when e is added entrywise on marks. This uses the original rewarded matrices with both Bob endpoints free.

**Theorem 1.9 (The finite-horizon bound passes to the value limit).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.value_le_of_finite_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.value_le_of_finite_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a real sequence best(T) satisfies best(T) ≤ e + KT for every positive integer T and best(T)/T converges to V, then V ≤ K. In particular, an existing limit of the normalized rewarded maxima satisfies V(e) ≤ (3(3d)²C/4)e² under the wrapped-return hypotheses, by taking maxima over walks with either Alice start rule.

For the unscaled compiler, the ordinary upper-bound argument takes d = 3 and C = 96. A tight walk from P and raw zero through its first mark would have to avoid the lossy connectors and simulate the zero-counter run through Halt. Nonhalting therefore supplies the strict zero-start loss for every walk from P containing a mark.

## Ordinary Theorem 12.1 in §12. Matching quadratic bounds

Use the unscaled three-state compiler with reward e on all four guarded C → P returns. Suppose the deterministic run from two zero counters never halts, but the instruction graph has a directed path from the initial instruction q₀ to Halt. The instruction graph includes every instruction outcome regardless of the counter test. Choose any such path of h arrows and one compiled transfer row per arrow, with left-loop strides b₁ through bₕ. Set R_b = (3+3b)/2, m = 2h+1, S equal to the sum of R_{bᵢ} over the chosen rows plus (h+1)R₁, and Λ = 3h+6+2mS.

With D = 9 and C_* = 96, for every real 0 < e ≤ 1 the original rewarded value satisfies e²/(2Λ) ≤ V(e) ≤ (3D²C_*/4)e² = 5832e². Thus V(e) = Θ(e²) as e decreases to zero. Both bounds hold with free Alice endpoints or with Alice required to start at P. The upper bound is uniform over all nonhalting instances of the unscaled compiler, including those with Halt unreachable in the instruction graph.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.block_gap_le_loss_add_twice_markLoss`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.endpointMean_neg_of_not_tight`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.interMark_reciprocal_sum`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.matrixMinimum_reward_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.matrixMinimum_wrappedReturn_reward_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.value_le_of_finite_upper`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.wordLoss_ge_quadratic`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.wrappedReturnMatrix_starReset`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61QuadraticReturnBound.zeroStart_gap_of_quadraticEntries`
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61ApproximateReturnStability](Q61ApproximateReturnStability.md)
