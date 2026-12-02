# An exact convexity-index-six witness at 168

## Abstract

The partition 3 + 5 + 24 + 41 + 42 + 53 of 168 has convexity index six.

Write x for the Lean multiplicity vector partition168. It has one copy of each part 3, 5, 24, 41, 42 and 53, and zero elsewhere. Coordinate s in Fin 168 denotes part size s.val + 1. Write P(x) for the weighted total of x and R(x, r) for the existence of r pairwise distinct partitions of 168, each different from x, whose coordinatewise weighted average is x. The weights are strictly positive real numbers and sum to one.

**Theorem 1.1 (The specified partition requires exactly six summands).**

$$\operatorname{P}\left(x\right) = 168 \land \left(\operatorname{R}\left(x, 6\right) \land \left(\forall r \in \mathbb{N},\; (\operatorname{R}\left(x, r\right) \Rightarrow 6 \le r)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/ShlykConvexityIndex/Witness168.partition168_has_convexity_index_six` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vladimir A. Shlyk (2026). *On the Vertex Growth Rate of Integer Partition Polytopes and Their Non-Vertex Structure*. URL: <https://arxiv.org/html/2611.24835v1>.

*Commentary.*

At every coordinate where x is zero, every summand has zero multiplicity. Indeed, the weighted coordinate sum is zero and all multiplicities are nonnegative with strictly positive weights. Restriction to the six part sizes and extension by zero are inverse on these supported vectors. They preserve distinctness, exclusion of x, and the coordinatewise average with its original weights. The restricted center is X = (1, 1, 1, 1, 1, 1) and the supported partitions are the natural tuples (a, b, c, d, e, f) satisfying the following equation.

$$
3 \cdot a + 5 \cdot b + 24 \cdot c + 41 \cdot d + 42 \cdot e + 53 \cdot f = 168
$$

The finite check enumerates f, e, d and c in that order. Each count is bounded by the remaining total divided by its part size, rounded down. At residual mass R, the equation 3a + 5b = R forces b congruent to 2R modulo 3 and 5b at most R. Every such b gives a unique a. These bounds cover all 235 points in the supported fiber, including X.

In the fixed part order, the first five alternatives A through E and the sixth alternative F have these multiplicities.

$$
\begin{aligned}A = (1, 0, 0, 3, 1, 0)\\B = (0, 0, 7, 0, 0, 0)\\C = (0, 4, 0, 0, 1, 2)\\D = (0, 0, 0, 0, 4, 0)\\E = (3, 0, 0, 0, 0, 3)\\F = (0, 4, 1, 2, 1, 0)\end{aligned}
$$

All six are distinct other partitions. Their weighted sum with integer coefficients satisfies the following identity. Dividing by eight gives positive weights summing to one, and extension by zero gives the six-term representation on the full partition carrier.

$$
2 \cdot A + B + C + D + 2 \cdot E + F = 8 \cdot X
$$

The finite check uses the following five coefficient vectors, in order for A through E. For each vector, only X and the corresponding alternative reach or exceed the form's value at X. Omitting that alternative leaves every allowed summand strictly below the value at X. Applying the form to the weighted average gives the same strict inequality for X, so each of A through E must occur.

$$
\begin{aligned}(0, 7, 48, 88, 84, 112)\\(0, 5, 36, 60, 60, 80)\\(0, 11, 60, 105, 105, 140)\\(0, 3, 27, 46, 51, 63)\\(0, 2, 24, 42, 42, 59)\end{aligned}
$$

All five forced alternatives satisfy 6a + 3b = 2d + 6f. At X the two sides are 9 and 8. The equality is preserved under real weighted sums, so any representation of X must include a further alternative. The argument gives the lower bound for arbitrary positive real weights.

Let $n_{6}$ be the first positive total admitting any partition of convexity index six in Shlyk's sense. The Lean witness gives $n_{6} \le 168$.

An independent computer-assisted proof uses a support-dimension bound and exhaustive replay of exact certificates to exclude convexity index six for every positive total from 1 through 167. Together with the witness, this establishes $n_{6} = 168$. [Issue #36748, first-total result](https://github.com/the-omega-institute/trureturing/issues/36748#issuecomment-7295320499)

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/ShlykConvexityIndex/Witness168.partition168_has_convexity_index_six`
- Dependency: [D5/S3/Combinatorics/Partitions/ShlykConvexityIndex](../ShlykConvexityIndex.md)
