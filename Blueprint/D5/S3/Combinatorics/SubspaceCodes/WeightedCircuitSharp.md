# Exact attainment of the weighted parity rank cap

## Abstract

Exact attainment of the weighted parity rank cap

Work over a linearly ordered field with a finite index type with decidable equality. Write n for its cardinality and S for the sum of the residual weights. For a subset U, the shifted argument is t minus S plus twice the weight sum on U. The response P sums pairParity with sign plus on parity p and sign minus on the other parity. The loss D sums discardTent with sign plus on every subset. These are unnormalized cube sums.

The definitions and the upper bound weightedCubeParityDiscard come from Wenlin Zhang’s merged WeightedCircuitParity work in #39758. The sharpness results come from AlyciaBHZ’s #41548, author commit f812f2ab8e954d33462643c4856e61bfb91ac236, with registration #39752, comments 7500959805 and 7826100604.

**Theorem 1.1 (Equal residual weights realize a full response-loss segment).**

Lean statement: `D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitSharp.weightedCubeParity_segment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitSharp.weightedCubeParity_segment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume 0 ≤ b ≤ a and a − b ≤ x ≤ a, and choose any natural k. Set every residual weight to a + b and set the shift t to x + (n − 2k)(a + b). For p = k mod 2 and C = choose(n,k), the two readouts are

$$
P = C\frac{a+b-x}{2}, D = C\frac{x-a+b}{2}
$$

On rank k the argument is x. Every other rank has absolute argument at least a + b, where both kernels vanish. The endpoints x = a − b and x = a give respectively (Cb, 0) and (Cb/2, Cb/2). At b = 0 the segment collapses to (0, 0). The formulas include k = 0 and k = n, and C = 0 when k exceeds n.

For any natural p and M satisfying k mod 2 = p and choose(n,k) = M, add the two segment identities and rewrite the parity and multiplicity. The full signed response plus loss then equals Mb. When k is a maximizing rank among those of parity p, this attains the upper bound of weightedCubeParityDiscard.

$$
P+D = Mb
$$

**Theorem 1.2 (A full rank in the closed plateau gives exact attainment).**

Lean statement: `D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitSharp.rank_plateau_attains`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitSharp.rank_plateau_attains` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume 0 ≤ b ≤ a, every residual weight is at least a, and k ≤ n. If every rank-k subset has shifted argument in [−a, a], the full signed response plus loss at parity k mod 2 equals choose(n,k)b. Each rank-k term equals b. Extend or restrict an off-rank subset to rank k. Each rank step gives a shift gap of at least 2a. At opposite parity the contribution cancels for absolute argument at least a. At the same parity the distance is at least two rank steps and both kernels vanish. This includes k = 0, k = n, b = 0 and the boundaries of the closed plateau.

For arbitrary residual weights, suppose L and H bound every rank-k subset sum from below and above and each bound is attained by a rank-k subset. All rank-k shifted arguments lie in [−a, a] exactly when t satisfies both inequalities

$$
S-a-2L \le t \le S+a-2H
$$

The endpoint witnesses force the two inequalities. Their bounds suffice for every subset by the affine shift formula. The window is empty if H − L > a. Otherwise both endpoints are included, and the window is a singleton if H − L = a. At k = 0 the two sums are zero, and at k = n both equal S.

The finite shifted-cube results establish sufficiency. The inverse at positive b and M, which asks whether equality forces a full maximizing rank in the plateau, is tracked in #41698. The ordered rank-box optimizer is separate work in #41612. General Bell routing lies outside the model.

## References

- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitSharp.rank_plateau_attains`
- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitSharp.weightedCubeParity_segment`
- Dependency: [D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitParity](WeightedCircuitParity.md)
