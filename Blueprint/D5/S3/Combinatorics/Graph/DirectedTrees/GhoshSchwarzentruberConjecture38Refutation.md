# Ghosh–Schwarzentruber Conjecture 38

## Abstract

A depth-two counting formula separates the recursive probability from every adherence point of the equal-branching sequence.

**Definition 1.1 (The source-compatible adherence assertion).**

$$\exists reading \in Reading,\; \exists muT \in Formula \to \left(Nat \to Real\right),\; \exists muPrime \in Formula \to \left(Nat \to Real\right),\; SourceCompatible\left(reading, muT, muPrime\right) \land \left(\forall f \in Formula,\; \forall eps \in Real,\; 0 < eps \Rightarrow \left(\forall N \in Nat,\; \exists n \in Nat,\; max\left(1, N\right) \le n \land \left|muT\left(f, n\right) - limUnder\left(atTop, muPrime\left(f\right)\right)\right| < eps\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture38Refutation.claim` (`✓ std3`).

*Citation.* Avijeet Ghosh, François Schwarzentruber (2026). *On Counting Graphs for Modal Logic with Counting*. DOI: [10.48550/arXiv.2610.26187](https://doi.org/10.48550/arXiv.2610.26187). URL: <https://arxiv.org/abs/2610.26187v1>.

*Commentary.*

Conjecture 38 in Section 6.3, page 16, says that for every fixed counting-modal formula f, the recursive limit L(f) is an adherence point of its finite equal-branching tree probabilities. Its quantifiers, expressed on positive branching indices, appear below.

$$
\forall f \in KSharpFormula,\; \forall eps \in Real,\; 0 < eps \Rightarrow \left(\forall N \in Nat,\; \exists n \in Nat,\; max\left(1, N\right) \le n \land \left|muT\left(f, n\right) - L\left(f\right)\right| < eps\right)
$$

In the Lean statement above, Formula is the two-atom grammar at all depths. SourceCompatible means that the finite values obey the count ratio for formulas of depth at most two and that the recursive values obey the depth-one identity for the inner formula and the singleton rule for the outer formula. The existentially quantified reading selects either form of the singleton rule.

Lean uses limUnder for the recursive sequence. At the witness the proof establishes convergence to one and rewrites limUnder by that actual limit. The paper's all-formula assertion would imply the Lean claim by restriction to the two atoms, provided its sequences agree with these source clauses. The proof needs no limit-existence theorem for arbitrary formulas.

**Theorem 1.2 (Recursive probability one and diagonal limit zero).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture38Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/ghosh-schwarzentruber-2026-conjecture-38` (refuted) by `D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture38Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ghosh-schwarzentruber-2026-conjecture-38","declaration_gid":"D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture38Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Avijeet Ghosh, François Schwarzentruber (2026). *On Counting Graphs for Modal Logic with Counting*. DOI: [10.48550/arXiv.2610.26187](https://doi.org/10.48550/arXiv.2610.26187). URL: <https://arxiv.org/abs/2610.26187v1>.

*Commentary.*

Use two distinct atoms p and q. The inner formula tests equality of their successor counts, encoded by two opposite weak inequalities. The outer formula says that no child satisfies the inner formula, encoded by nonnegativity of the negative count. Definitions 3, 5 and 8 give the truth rules, modal depths one and two, and direct subformula sets consisting of p and q, and of the inner formula alone, respectively.

Section 4.2 defines the finite probability as the ratio of satisfying labelled trees to all labelled trees at the formula's modal depth. This count ratio governs the model. The displayed denominator uses the binary vertex count. For equal branching n and depth d the indexed count is the sum of n to the powers zero through d. Example 10 and Fact 15 distinguish the child positions. For r children at the root and m leaves per child, the two-atom sample has four labels at each of 1 + r + rm vertices.

At one child, complement the q-labelled leaf subset. A tie is now a choice of m positions among two disjoint m-element index sets. Its probability a_m is the central binomial coefficient divided by four to the power m. Independent leaf blocks give the root probability (1 − a_m) raised to r, with the unused upper labels cancelling in the ratio.

The central-binomial recurrence gives square bounds with lower bound 1/(4m) and upper bound 1/(2m + 1) for positive m. Thus a_m tends to zero and m times a_m tends to infinity. The diagonal is bounded above by exp(−n a_n), so it tends to zero. Each positive diagonal index still has positive mass. At fixed r the limit as m grows is one.

For fixed positive r, Section 6.2 supplies the depth-one identity. Definition 26 literally prescribes the mass of occurrence at some successor. The indicator equation after Fact 30 prescribes the marginal at each indexed successor. The prescribed limit is zero. Finite nonnegative weights imply that either condition puts all mass on the all-false child truth table. Definition 13 substitutes that table's count into the outer inequality. Lean checks that this local test gives the same truth value as evaluating the outer formula on a labelled tree. The all-false point mass realizes both readings, and either gives root probability one for every positive r even when child truth values may be dependent.

For tolerance one half, the convergence of the diagonal gives a cutoff after which every positive branching factor violates the adherence inequality. All strictly increasing subsequences have limit zero. The proof uses only the witness clauses of the recursive construction.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture38Refutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/DirectedTrees/GhoshSchwarzentruberConjecture38Refutation.result`
