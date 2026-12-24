# The equal-pair success frontier for heralded trine cloning

## Abstract

The exact success region and its attained upper boundary when two trine labels have equal probabilities.

Let ω be any primitive cube root of unity. Let σ be any permutation of the three labels. Write A and B for the two-copy and three-copy input and output Grams. For real p and q, F(p,q) means that there exists a positive semidefinite complex three-by-three success Gram S with diagonal p, q, q in σ order and positive semidefinite failure Gram R = A − B ∘ S. The symbol ∘ denotes entrywise multiplication. Fixing p, F(p) is the set of q for which F(p,q) holds.

Put b = min(q, 6 − 8q) and G(p,q) = √(p(q + b)/2) + 2√((1 − p)(10 − 8q + b)).

**Theorem 1.1 (Exact feasibility for two equal success probabilities).**

$$F\left(p, q\right) \Leftrightarrow 0\le p\le1 \land 0\le q\le\frac{6}{7} \land 2\le G\left(p, q\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/TrineEqualPairFrontier.equal_pair_success_feasible_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Conjugate both Grams by the diagonal phase matrix with entries ω to the label power and reorder the labels by σ. For the resulting success matrix X and eight times the failure matrix M, the relation is M = 6I + 2J + X − 9 diag(X), where J is the all-ones matrix. Test both matrices on the difference of the two equal-probability coordinates. This bounds the real part of their cross entry in X by b.

Compress the two quadratic forms to the distinct coordinate and the sum of the two equal coordinates. Their nonnegative determinants bound the real part x of the remaining averaged cross entry and the shifted value x + 2. Taking the cross entry at b makes both bounds largest. Their sum must reach two. Conversely, take the equal-label cross entry b and both other cross entries equal to minus √(p(q + b)/2). The two even blocks have nonnegative diagonals and determinants, and the odd entries are nonnegative. Undoing the phase and the permutation gives the required complex Grams.

**Theorem 1.2 (Attained greatest common success probability).**

$$\begin{aligned}&Nonempty\left(F\left(p\right)\right) \Leftrightarrow 0\le p\le\frac{14}{15}\\&0\le p\le\frac{14}{15} \Rightarrow \exists Q, Greatest\left(F\left(p\right), Q\right) \land Branch\left(p, Q\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/TrineEqualPairFrontier.equal_pair_success_maximum_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Greatest(F(p),Q) means Q belongs to F(p) and all its elements are at most Q. The assertion Branch(p,Q) gives the following three formulas. For p ≤ 9/16 it means Q = 6/7. For 9/16 < p ≤ 338/363 it means that Q is the unique root in [2/3, 6/7] of √(p(6 − 7Q)/2) + 8√((1 − p)(1 − Q)) = 2. For 338/363 < p ≤ 14/15 it gives the formula below.

$$
Q=\frac{\frac{2p+\sqrt{72p(1-p)(14-15p)}}{28-27p}^{2}}{p}
$$

For 0 ≤ p ≤ 14/15, the score decreases strictly on 2/3 ≤ q ≤ 6/7. Evaluating it at 6/7 and 2/3 gives the breakpoints 9/16 and 338/363. In the last range only q below 2/3 is feasible. There the score inequality becomes a quadratic inequality in √(pq), and the larger root gives the greatest q. The designated label bound excludes p above 14/15.

## References

- Truth anchor: `D5/S3/Quantum/PureState/TrineEqualPairFrontier.equal_pair_success_feasible_iff`
- Truth anchor: `D5/S3/Quantum/PureState/TrineEqualPairFrontier.equal_pair_success_maximum_iff`
- Dependency: [D5/S3/Quantum/PureState/TrineDesignatedSuccess](TrineDesignatedSuccess.md)
- Dependency: [D5/S3/Quantum/PureState/TrinePairedSuccess](TrinePairedSuccess.md)
