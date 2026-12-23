# Inverse finite differences and cap multiplicities

## Abstract

Cap multiplicities for a prescribed signed excess profile and a nonpositive tail.

Let M=(2N)! and let the desired signed value at order n be 1−M·missing(n), where missing(n) is zero at n=1 and at every true entry of the Boolean indicator, and one elsewhere. Write Δ(n) for the difference of the desired values at n and n−1.

**Definition 1.1 (The linear coefficient).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.slope`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.slope` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The integer coefficient subtracted per additional summand is 2+2NM. The factorial M is divisible by each odd denominator 2n−1 for 2 ≤ n ≤ N.

**Definition 1.2 (The cap threshold counts).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.W`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.W` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For 2 ≤ n ≤ N the threshold count W(N,T,n) is (2NM+Δ(n))/(2n−1)−1 in the integers. It is zero outside that interval. For a cap of height at least n, the change of its truncated square at order n is 2n−1.

**Theorem 1.3 (Nonnegative threshold counts).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.W_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.W_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every Boolean indicator and every n ≥ 2, the integer threshold count is nonnegative.

**Theorem 1.4 (The depth-two inequality).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.depthTwoBudget`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.depthTwoBudget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For N ≥ 2 and any indicator, the slope minus 2·(W(N,T,2)+3) is at least two in the integers.

**Definition 1.5 (The square profile).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.H`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.H` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The low block contributes (min(n,2N−1)+1)². For each j from 2 through N the contribution is min(n,j)² times W(N,T,j)−W(N,T,j+1). The profile is integer-valued.

**Definition 1.6 (The signed profile).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.beta`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.beta` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

From H(N,T,n) subtract both 3+W(N,T,2) and the product of the slope with n−1 in the integers.

**Theorem 1.7 (Nonpositivity above N).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.beta_tail_nonpos`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.beta_tail_nonpos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If N ≥ 2 and n > N, the signed profile is nonpositive, regardless of the indicator. The cap contributions are constant after N. The remaining low block grows up to saturation at a rate bounded by the subtracted linear slope.

**Theorem 1.8 (Exact positive support).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.finite_target`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.finite_target` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let N ≥ 2 and let T be a finite set of natural numbers contained in [2,N]. For every natural n, the conjunction that n ≥ 2 and that the signed profile for the membership indicator of T is positive holds exactly when n belongs to T. This includes the empty target.

**Definition 1.9 (Individual cap heights).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.cap`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.cap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use one column for each index h below the natural value of W(N,T,2). Its height is the largest j in [2,N] whose threshold count exceeds h, with the natural supremum convention for an empty set.

**Theorem 1.10 (Range of the cap heights).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.cap_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.cap_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every indexed cap has height between 2 and N, inclusive. A cap of height exactly j comes from the columns counted at j and absent at j+1.

**Theorem 1.11 (Realization of the square profile).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.fringe_profile`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.fringe_profile` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For N ≥ 2 put R=2N−1 and b=2R+1. Choose a ≥ (K+1)b, where K is the natural value of W(N,T,2). At every natural order n, the integer cardinality of the iterated sumset of the fringe with these caps, restricted to points below (R+1)a, equals H(N,T,n).

## References

- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.H`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.W`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.W_nonneg`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.beta`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.beta_tail_nonpos`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.cap`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.cap_bounds`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.depthTwoBudget`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.finite_target`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.fringe_profile`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile.slope`
- Dependency: [D5/S3/Arith/NumericalSemigroups/Buchweitz/Fringe](Fringe.md)
