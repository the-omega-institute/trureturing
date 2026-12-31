# Binary pairwise graphical margins and odd-cycle caps

## Abstract

BinaryPairwiseCycleGap

**Theorem 1.1 (Actual graph odd-cycle zero-cell bound).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap.actual_odd_cycle_zero_cell_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap.actual_odd_cycle_zero_cell_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an arbitrary finite simple graph and a closed graph walk with an odd number of marked edges, every nonnegative real binary table has mass-weighted disagreement from the marked edge pattern at least total mass plus the excess mark count times the all-zero cell mass. The proof uses the exact parity identity on walks, and treats real table assignments directly. For a simple cycle this is the odd-cut inequality with its enhanced coefficient, including multiplicities on more general walks.

**Theorem 1.2 (Signed graph-cycle numerator is even).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap.actual_signed_cycle_numerator_even`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap.actual_signed_cycle_numerator_even` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Integer edge disagreements are literal protected FixedAlphabetMarkov.marginal pushforwards. Their signed sum on any closed simple-graph walk is divisible by two, proved by expansion over the actual full binary assignment table. No nonnegativity assumption is needed for the parity statement.

**Theorem 1.3 (Actual divided cycle upper bound).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap.actual_cycle_divided_upper_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap.actual_cycle_divided_upper_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the real table edge-disagreement marginals coincide with those of a literal integer table, then the marked odd-cycle cut bound is a total-mass minus integer quotient with positive denominator at most the floor of half the walk length minus one. The arithmetic cancellation and the equality of the real cut expression with its integer-marginal expression are established natively.

**Theorem 1.4 (Exact fractional part of an actual odd-cycle cap).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap.actual_cycle_cap_fractional_part`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap.actual_cycle_cap_fractional_part` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At integer total mass, every actual odd-cycle cap has integer part n and fractional part r divided by q with integer 0 <= r < q and positive q at most floor((walk length - 1)/2). This native theorem establishes all termwise denominator restrictions; cut-polytope sufficiency and K4-minor-free semigroup normality needed for the global integer-programming gap spectrum are paper-level bridges, not claimed as Lean endpoints here.

**Theorem 1.5 (Exact pentagon half-gap witness margins).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap.pentagon_sharp_discrete_certificate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap.pentagon_sharp_discrete_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the explicit five-vertex simple graph cycle, the three-row integer table and six-row doubled fractional table have exactly doubled singleton and edge pair marginals, and all-zero counts zero and one respectively. All assertions are proved by kernel reduction; no numerical approximation or native_decide oracle is used.

**Theorem 1.6 (Pentagon real cap at one half).**

Lean statement: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap.pentagon_margin_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap.pentagon_margin_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every nonnegative real table of mass three whose actual pentagon edge-disagreement margins equal those of the three-row integer witness has all-zero mass at most one half. The doubled finite witness supplies exact attainment data. The full K4-minor-free gap spectrum uses the additional classical cut-polytope and normality theorems in its written proof; no native lower cactus theorem, general sharp odd-cycle family, or prefix-order theorem is claimed.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap.actual_cycle_cap_fractional_part`
- Truth anchor: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap.actual_cycle_divided_upper_bound`
- Truth anchor: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap.actual_odd_cycle_zero_cell_bound`
- Truth anchor: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap.actual_signed_cycle_numerator_even`
- Truth anchor: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap.pentagon_margin_cap`
- Truth anchor: `D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap.pentagon_sharp_discrete_certificate`
- Dependency: [D5/S3/Combinatorics/Probability/FixedAlphabetMarkov](../FixedAlphabetMarkov.md)
