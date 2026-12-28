# The least rank and the least number of points of a finite comparison

## Abstract

A finite noncommutative heap has at least six points, and a symmetric translation-invariant rational kernel on it that separates points and has a nonzero row sum has rank at least five. Among kernels with nonnegative values that are one exactly at equal points and zero at some pair, only a third of the number of common values of the permutations of three letters attains both bounds.

Sets are types X, Operations are the operations op that give a point of X for three points of X, and Kernels are the functions K that give a rational number for two points of X. Points are the elements of X, and card(X) = n says that they are numbered by the numbers below n. Heap(op) says that op(x, x, z) = z, op(x, z, z) = x and op(op(x, y, z), u, v) = op(x, y, op(z, u, v)). Asymmetric(op) says that op(x, y, z) differs from op(z, y, x) for some points.

Separating(op, K) says that K is symmetric, that K(x, y) = K(x, x) only for x = y, and that K does not change when both arguments are replaced by op(x, u, v) and op(y, u, v) or by op(u, v, x) and op(u, v, y). The number total(K, y) is the sum of K(x, y) over all points x.

Laws(op, K) collects Heap(op), Asymmetric(op) and the following conditions on K: it is symmetric, unchanged by the same replacements, equal to 1 exactly at equal points, nowhere negative, and equal to 0 at some pair of points. PositiveLaws(op, K) adds that every sum of c(i) c(j) K(x(i), x(j)) over finitely many points x(i) with rational weights c(i) is nonnegative.

Factors(K, m) says that K(x, y) is a sum of m products of a rational function of x and a rational function of y. The least such m is the rank of K. For permutations g and h of three letters, P(g, h) is a third of the number of letters at which g and h have the same value, and g⁻¹h is the permutation that applies h first. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The permutations of three letters).**

$$\left(\operatorname{PositiveLaws}\left(\operatorname{product}\left(S3\right), P\right) \land \left(\forall g \in S3, h \in S3,\; \operatorname{P}\left(g, h\right) = \operatorname{P}\left(id, g^{-1} \cdot h\right)\right)\right) \land \left(\forall m \in \mathbb{N},\; \operatorname{Factors}\left(P, m\right) \Leftrightarrow 5 \le m\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/FiniteComparison/MinimalComparison.three_letter_comparison` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The operation product(S3) sends g, h and l to g h⁻¹ l. The second clause gives the kernel as a third of the number of letters fixed by g⁻¹h. The third clause says that the rank is five.

The clauses are Omega.FiniteHeap.Perm.comparison, agreements_eq_fixed and factorsThrough_iff.

**Theorem 1.2 (The rank is at least five).**

$$\forall X \in Sets,\; \forall op \in Operations,\; \forall K \in Kernels,\; \forall n \in \mathbb{N}, m \in \mathbb{N},\; \left(\operatorname{card}\left(X\right) = n \land \operatorname{Factors}\left(K, m\right)\right) \Rightarrow \left(\left(\left(\left(\left(\operatorname{Heap}\left(op\right) \land \operatorname{Asymmetric}\left(op\right)\right) \land \operatorname{Separating}\left(op, K\right)\right) \land \left(\exists y \in Points,\; \operatorname{total}\left(K, y\right) \ne 0\right)\right) \Rightarrow 5 \le m\right) \land \left(\operatorname{Laws}\left(op, K\right) \Rightarrow 5 \le m\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/FiniteComparison/MinimalComparison.comparison_rank_ge_five` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first clause does not use the value zero, and it needs one row sum different from zero. This condition cannot be dropped: Omega.FiniteHeap.Perm.nonneg_necessary_for_rank gives a kernel with rank at most four that satisfies the other conditions and takes negative values.

In the second clause no value is negative and K(y, y) = 1, so every row sum is at least one. Positive semidefiniteness is not assumed in either clause.

The clauses are Omega.FiniteHeap.five_le_rank for the group at a base point, with Omega.FiniteHeap.InvariantKernel.row_sum, and Omega.FiniteHeap.Comparison.five_le.

**Theorem 1.3 (There are at least six points).**

$$\forall X \in Sets,\; \forall op \in Operations,\; \forall n \in \mathbb{N},\; \left(\left(\operatorname{Heap}\left(op\right) \land \operatorname{Asymmetric}\left(op\right)\right) \land \operatorname{card}\left(X\right) = n\right) \Rightarrow 6 \le n$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/FiniteComparison/MinimalComparison.comparison_points_ge_six` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bound needs only the heap laws and three points at which the operation is not symmetric in its outer arguments. No kernel is used.

This is Omega.FiniteHeap.GroupLaws.six_le for the group at a base point.

**Theorem 1.4 (Both bounds are attained together by one comparison only).**

$$\forall X \in Sets,\; \forall op \in Operations,\; \forall K \in Kernels,\; \forall n \in \mathbb{N},\; \left(\left(\left(\operatorname{Laws}\left(op, K\right) \land \operatorname{card}\left(X\right) = n\right) \land n \le 6\right) \land \operatorname{Factors}\left(K, 5\right)\right) \Rightarrow \left(\exists f \in Maps,\; \left(\operatorname{Bijective}\left(f\right) \land \left(\forall g \in S3, h \in S3, l \in S3,\; f\left(g \cdot h^{-1} \cdot l\right) = \operatorname{op}\left(f\left(g\right), f\left(h\right), f\left(l\right)\right)\right)\right) \land \left(\forall g \in S3, h \in S3,\; \operatorname{K}\left(f\left(g\right), f\left(h\right)\right) = \operatorname{P}\left(g, h\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/FiniteComparison/MinimalComparison.minimal_comparison_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Maps are the maps f from the six permutations to X. By the two bounds, a comparison that satisfies the assumptions has exactly six points and a kernel of rank exactly five.

This is Omega.FiniteHeap.Comparison.exists_isomorphism.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/FiniteComparison/MinimalComparison.comparison_points_ge_six`
- Truth anchor: `D5/S3/Quantum/AURICOmega/FiniteComparison/MinimalComparison.comparison_rank_ge_five`
- Truth anchor: `D5/S3/Quantum/AURICOmega/FiniteComparison/MinimalComparison.minimal_comparison_unique`
- Truth anchor: `D5/S3/Quantum/AURICOmega/FiniteComparison/MinimalComparison.three_letter_comparison`
