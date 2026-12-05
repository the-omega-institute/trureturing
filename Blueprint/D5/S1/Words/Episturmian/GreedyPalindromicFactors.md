# Greedy palindromic factors

## Abstract

Greedy palindromic factors

**Theorem 1.1 (palindromic_prefix_iff_centralSlice).**

Lean statement: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.palindromic_prefix_iff_centralSlice`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/GreedyPalindromicFactors.palindromic_prefix_iff_centralSlice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The nonempty palindromic prefixes at a cut are exactly the central slices indexed by its first-child steps. Descent can persist at a singleton in a second child. All sufficiently high steps take the first child, so descent reaches the empty word.

**Definition 1.2 (PalindromicPrefix).**

Lean statement: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.PalindromicPrefix`

*Formalization.* `D5/S1/Words/Episturmian/GreedyPalindromicFactors.PalindromicPrefix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A nonempty palindrome occurring at the cut.

**Definition 1.3 (OccursEarlier).**

Lean statement: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.OccursEarlier`

*Formalization.* `D5/S1/Words/Episturmian/GreedyPalindromicFactors.OccursEarlier` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The same list occurs at a strictly smaller start. Its occurrence can extend past the cut.

**Definition 1.4 (IsZivLempelFactor).**

Lean statement: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.IsZivLempelFactor`

*Formalization.* `D5/S1/Words/Episturmian/GreedyPalindromicFactors.IsZivLempelFactor` (`✓ std3`).

*Citation.* Marieh Jahannia, Morteza Mohammad-noori, Narad Rampersad, and Manon Stipulanti (2019). *Palindromic Ziv–Lempel and Crochemore Factorizations of m-Bonacci Infinite Words*. DOI: [10.1016/j.tcs.2019.05.010](https://doi.org/10.1016/j.tcs.2019.05.010). URL: <https://arxiv.org/abs/1905.01340v1>.

*Commentary.*

A nonempty palindromic prefix at the cut has no earlier start, and its length is at most the length of every such prefix.

**Definition 1.5 (IsCrochemoreFactor).**

Lean statement: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.IsCrochemoreFactor`

*Formalization.* `D5/S1/Words/Episturmian/GreedyPalindromicFactors.IsCrochemoreFactor` (`✓ std3`).

*Citation.* Marieh Jahannia, Morteza Mohammad-noori, Narad Rampersad, and Manon Stipulanti (2019). *Palindromic Ziv–Lempel and Crochemore Factorizations of m-Bonacci Infinite Words*. DOI: [10.1016/j.tcs.2019.05.010](https://doi.org/10.1016/j.tcs.2019.05.010). URL: <https://arxiv.org/abs/1905.01340v1>.

*Commentary.*

Among nonempty palindromic prefixes with an earlier start, choose one of greatest length. If that set is empty, choose the letter at the cut.

**Definition 1.6 (firstFailedSubtraction).**

Lean statement: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.firstFailedSubtraction`

*Formalization.* `D5/S1/Words/Episturmian/GreedyPalindromicFactors.firstFailedSubtraction` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Scan lower directive weights once each from high to low. Stop at the first weight exceeding the current residual and return its level and the residual. Return no pair when every subtraction fits.

**Definition 1.7 (zivLempelStep).**

Lean statement: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.zivLempelStep`

*Formalization.* `D5/S1/Words/Episturmian/GreedyPalindromicFactors.zivLempelStep` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At cut i let k be the first level with weight greater than i. Take the half-open slice of the central word at level k+1 from i to its length minus i. The slice endpoint is the next cut.

**Definition 1.8 (crochemoreStep).**

Lean statement: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.crochemoreStep`

*Formalization.* `D5/S1/Words/Episturmian/GreedyPalindromicFactors.crochemoreStep` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At cut i start the lower-weight scan at residual i. At first failure t with residual r, take the central word at level t+1 trimmed by r at both ends. The next cut is i plus the central length minus twice r. If the scan succeeds throughout, take the directive letter at k and advance one.

**Theorem 1.9 (zivLempelStep_spec).**

Lean statement: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.zivLempelStep_spec`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/GreedyPalindromicFactors.zivLempelStep_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Marieh Jahannia, Morteza Mohammad-noori, Narad Rampersad, and Manon Stipulanti (2019). *Palindromic Ziv–Lempel and Crochemore Factorizations of m-Bonacci Infinite Words*. DOI: [10.1016/j.tcs.2019.05.010](https://doi.org/10.1016/j.tcs.2019.05.010). URL: <https://arxiv.org/abs/1905.01340v1>.

*Commentary.*

The central slice is the shortest new nonempty palindromic prefix and the step advances by its length. Its first start is the cut.

**Theorem 1.10 (crochemoreStep_spec).**

Lean statement: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.crochemoreStep_spec`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/GreedyPalindromicFactors.crochemoreStep_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Marieh Jahannia, Morteza Mohammad-noori, Narad Rampersad, and Manon Stipulanti (2019). *Palindromic Ziv–Lempel and Crochemore Factorizations of m-Bonacci Infinite Words*. DOI: [10.1016/j.tcs.2019.05.010](https://doi.org/10.1016/j.tcs.2019.05.010). URL: <https://arxiv.org/abs/1905.01340v1>.

*Commentary.*

The selected prefix satisfies the Crochemore extremum and the step advances by its length. In the failed-subtraction branch the residual is strictly earlier than the cut and is the least start. If the scan finishes, the factor is the actual letter at the cut and the endpoint is one position later.

**Theorem 1.11 (greedy_steps_at_zero).**

Lean statement: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.greedy_steps_at_zero`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/GreedyPalindromicFactors.greedy_steps_at_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both factorizations begin with the initial directive letter at zero and advance to one.

**Theorem 1.12 (zivLempelFactor_unique).**

Lean statement: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.zivLempelFactor_unique`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/GreedyPalindromicFactors.zivLempelFactor_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two shortest new palindrome choices at the same cut are equal as words.

**Theorem 1.13 (crochemoreFactor_unique).**

Lean statement: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.crochemoreFactor_unique`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/GreedyPalindromicFactors.crochemoreFactor_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two Crochemore choices at the same cut are equal, with the same uniqueness in the singleton fallback.

**Definition 1.14 (factorCuts).**

Lean statement: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.factorCuts`

*Formalization.* `D5/S1/Words/Episturmian/GreedyPalindromicFactors.factorCuts` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Begin at zero and iterate the second component of the cut step.

**Definition 1.15 (PartitionsWord).**

Lean statement: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.PartitionsWord`

*Formalization.* `D5/S1/Words/Episturmian/GreedyPalindromicFactors.PartitionsWord` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every chosen factor is positive, occurs at its cut and ends at the next cut. Each position belongs to exactly one factor interval. Every finite concatenation recovers the entire prefix through its endpoint.

**Theorem 1.16 (greedy_factorizations_of_unbounded_weights).**

Lean statement: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.greedy_factorizations_of_unbounded_weights`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/GreedyPalindromicFactors.greedy_factorizations_of_unbounded_weights` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When every cut is exceeded by a directive weight, both local rules hold at every cut. Iterating each rule from zero partitions the whole closure word.

**Theorem 1.17 (greedy_factorizations_of_directive_changes).**

Lean statement: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.greedy_factorizations_of_directive_changes`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/GreedyPalindromicFactors.greedy_factorizations_of_directive_changes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Arbitrarily late adjacent changes suffice for both greedy rules at every cut and both complete partitions of the closure word.

**Theorem 1.18 (greedy_factorizations_of_aperiodic).**

Lean statement: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.greedy_factorizations_of_aperiodic`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Episturmian/GreedyPalindromicFactors.greedy_factorizations_of_aperiodic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Marieh Jahannia, Morteza Mohammad-noori, Narad Rampersad, and Manon Stipulanti (2019). *Palindromic Ziv–Lempel and Crochemore Factorizations of m-Bonacci Infinite Words*. DOI: [10.1016/j.tcs.2019.05.010](https://doi.org/10.1016/j.tcs.2019.05.010). URL: <https://arxiv.org/abs/1905.01340v1>.

*Commentary.*

For every standard closure word over a finite alphabet with no positive eventual period, the two steps satisfy the palindromic Ziv–Lempel and Crochemore rules at every cut and give two whole-word factorizations. No bound on constant runs or infinite recurrence for every letter is required. The question also asks about nonstandard episturmian words and other families, which remain open here.

## References

- Truth anchor: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.IsCrochemoreFactor`
- Truth anchor: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.IsZivLempelFactor`
- Truth anchor: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.OccursEarlier`
- Truth anchor: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.PalindromicPrefix`
- Truth anchor: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.PartitionsWord`
- Truth anchor: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.crochemoreFactor_unique`
- Truth anchor: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.crochemoreStep`
- Truth anchor: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.crochemoreStep_spec`
- Truth anchor: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.factorCuts`
- Truth anchor: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.firstFailedSubtraction`
- Truth anchor: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.greedy_factorizations_of_aperiodic`
- Truth anchor: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.greedy_factorizations_of_directive_changes`
- Truth anchor: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.greedy_factorizations_of_unbounded_weights`
- Truth anchor: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.greedy_steps_at_zero`
- Truth anchor: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.palindromic_prefix_iff_centralSlice`
- Truth anchor: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.zivLempelFactor_unique`
- Truth anchor: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.zivLempelStep`
- Truth anchor: `D5/S1/Words/Episturmian/GreedyPalindromicFactors.zivLempelStep_spec`
- Dependency: [D5/S1/Words/Episturmian/PalindromicCutAddresses](PalindromicCutAddresses.md)
