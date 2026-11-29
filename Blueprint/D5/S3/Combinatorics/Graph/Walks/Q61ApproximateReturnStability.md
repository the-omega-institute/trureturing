# Approximate returns in offline min-plus games

## Abstract

Raw-score stability, rewarded-loop value bounds, and approximate closed-circle transfers.

In the complete-Bob model, Alice fixes a legal walk and Bob minimizes the sum of the paired costs with both Bob endpoints free. The physical payoff is the least terminal score obtained by applying the edge matrices to the all-zero raw score vector. This is the model used here for Question 6.1 of Tom Meyerovitch and Aidan Young, Rationality and computability of the covering radius for sofic shifts, arXiv:2603.21449v1. https://arxiv.org/html/2603.21449v1#S6.Thmlemma1

The Lean results cover raw-score stability, a value bound conditional on a legal rewarded loop and a normalized horizon limit, and the local passage through one chosen transfer row. Assembling a full rewarded machine walk from a syntactic path to Halt and characterizing positivity by machine-graph reachability belong to the ordinary mathematical argument.

A pseudo-orbit starts from the same raw scores as the exact run and interleaves exact min-plus word blocks with additive corrections. Its cost D sums bounds on the sup norms of the corrections, measured on the raw score vector before any projective normalization. The exact execution of the same word ends within D in sup norm of the pseudo-orbit endpoint. Each exact block is nonexpansive by coordinatewise monotonicity and equivariance under a common score shift.

If the pseudo-orbit starts and ends at raw zero, every physical terminal score for its word is at least −D. The free-endpoint payoff of the word is therefore at least −D.

**Theorem 1.1 (A positive-length rewarded loop gives a quantitative value bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61ApproximateReturnStability.value_ge_of_rewarded_pseudoOrbit`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61ApproximateReturnStability.value_ge_of_rewarded_pseudoOrbit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let p be a legal closed Alice walk of positive length L with an unperturbed pseudo-orbit from raw zero to raw zero of cost D. Suppose the rewarded payoff of p is at least its unperturbed payoff plus R. If best(n) bounds the rewarded payoffs of all legal length-n walks from above and best(n)/n tends to V, then V ≥ (R − D)/L. Free-endpoint payoffs are superadditive under legal concatenation, so repeating p gives the lower bound along horizons that are multiples of L.

**Theorem 1.2 (An entrywise bonus exceeding the correction cost gives positive value).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61ApproximateReturnStability.value_pos_of_pseudoOrbit_with_bonus`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61ApproximateReturnStability.value_pos_of_pseudoOrbit_with_bonus` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Adding an edge-dependent bonus to every entry of its matrix shifts the physical payoff by the sum of bonuses over edge occurrences. For a marked return with reward e, this is e times the number of marked occurrences. Under the same legal-loop and limit hypotheses, the value is strictly positive when this sum exceeds D.

**Theorem 1.3 (Two fixed-mean corrections complete a compiled closed-circle transfer).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61ApproximateReturnStability.compiled_approximate_passage`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61ApproximateReturnStability.compiled_approximate_passage` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a chosen row with b > 0 and an incoming three-state score x. At a fixed offset c, the lifted differences x₁ − x₀ − c and x₂ − x₀ − c must lie in [0,1], with the second difference zero modulo 1. For any ε > 0 there are finite left and right loop counts and a pseudo-orbit whose word consists of actual branch matrices of the row at that same offset.

With θ = √2 − 1, the left loop rotates the first circle coordinate by −bθ and the right loop rotates the second by −θ. Irrational forward rotation brings each tested coordinate within ε/3 of zero on its circle before the crossing and exit, respectively. Each correction moves the relevant lift to 0 or 1, keeps the other lifted coordinate and the raw score sum fixed, and costs at most ε/3 in raw sup norm.

The virtual execution uses exact min-plus updates at every branch and inserts the two corrections between branches. The physical execution uses the same matrix word. The total correction cost is at most 2ε/3, strictly below ε. The virtual output has the incoming raw score sum, its lifted differences lie in the same closed square, and its second circle coordinate is zero.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61ApproximateReturnStability.compiled_approximate_passage`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61ApproximateReturnStability.value_ge_of_rewarded_pseudoOrbit`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61ApproximateReturnStability.value_pos_of_pseudoOrbit_with_bonus`
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61ClosedCircleTransfer](Q61ClosedCircleTransfer.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61TightWalkPayoff](Q61TightWalkPayoff.md)
