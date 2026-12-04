# Doubling counts and the small-order obstruction

## Abstract

Doubling counts and the small-order obstruction.

**Theorem 1.1 (Doubling counts and the small-order obstruction).**

$$\forall q \in \mathbb{N}, 2 \le q \Rightarrow \forall D \in \operatorname{Finset}\left(\operatorname{R}\left(q\right)\right), \operatorname{Perfect}\left(D\right) \land \operatorname{Even}\left(q\right) \Rightarrow \exists! s \in \operatorname{R}\left(q\right), \operatorname{Image}\left(D, x \mapsto 2 \cdot x - s\right) = D$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CyclicDifferenceSets/DoublingChain.existsUnique_double_shift_cyclic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Boris Alexeev; Dustin G. Mixon (2025). *Forbidden Sidon subsets of perfect difference sets, featuring a human-assisted proof*. DOI: [10.48550/arXiv.2510.19804](https://doi.org/10.48550/arXiv.2510.19804). URL: <https://arxiv.org/abs/2510.19804v2>.

*Commentary.*

R(q) is the residue ring modulo q² + q + 1. Perfect(D) means that each nonzero residue has exactly one ordered representation as a difference of members of D. Counting such pairs gives k = |D| = q + 1.

Let c(z) count x in D such that 2x − z is also in D. The sum of c(z) is k². The sum of c(z)(c(z) − 1) is k(k − 1) because every ordered pair of distinct first coordinates determines the unique ordered difference equal to twice their difference. Doubling is invertible because the modulus is odd.

For z in D, uniqueness of differences gives c(z) = 1. For z outside D, the involution sending x to a in the unique representation z − x = a − b has exactly c(z) fixed points. This is the fixed-point involution used in Alexeev–Mixon §3. Hence c(z) has the parity of k outside D.

At odd order, each c(z) outside D is even and satisfies c(z)(c(z) − 1) ≥ c(z). The two totals outside D are equal, so every such c(z) is 0 or 2. At even order, each c(z) is positive. The inequalities c(z)(c(z) − 1) ≤ k(c(z) − 1) sum to equality, so there is a unique s with c(s) = k and all other counts equal 1. Thus 2D = D + s. The first multiplier theorem, as stated in Gordon Theorem 2, already gives existence of this affine relation at even order. The formal proof derives it from the counts, and applies the frozen affine_multiplier_conjugacy theorem with shift and center both equal to s to obtain closure of D − s under doubling.

An image containing the four distinct marks has c(0) ≥ 3 from the adjacent pairs (1,2), (2,4), and (4,8). Consequently q is even and s = 0 in that image. At q = 2 the marks 1 and 8 coincide modulo 7. At q = 4 the orbit segment 1, 2, 4, 8, 16, 11 modulo 21 would give six members when only five are possible.

At q = 6, the modulus is 43 and the set has seven members. Since s = 0, repeated doubling of 1 forces 1, 2, 4, 8, 16, 32, 21, and 42 into the set. These eight residues are distinct, which contradicts the cardinality seven.

## References

- Truth anchor: `D5/S3/Combinatorics/CyclicDifferenceSets/DoublingChain.existsUnique_double_shift_cyclic`
- Dependency: [D5/S3/ArithUnits/CyclicPlaneTwelveMultiplierObstruction](../../ArithUnits/CyclicPlaneTwelveMultiplierObstruction.md)
