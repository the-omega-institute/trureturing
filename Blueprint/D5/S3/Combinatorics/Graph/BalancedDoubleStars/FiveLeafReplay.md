# Resolution over the restricted formula

## Abstract

Reverse unit propagation yields clause proofs over one fixed formula per branch.

Assume a valuation satisfies the formula and falsifies the candidate clause. Each unit reason derives the only literal it can still satisfy. A reason with all literals falsified gives a contradiction. Each derived clause can then be used as a premise in later resolution steps.

For the degree partition (3, 3, 5), the five restricted formulas share the same unrestricted clauses. The edge-color clauses cover the three colors of edge (1, 4). When that edge has color zero, split again on the three colors of edge (1, 7). Eliminate those alternatives to obtain the empty clause over the unrestricted formula.

## References

- Dependency: [D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeafClauses](FiveLeafClauses.md)
