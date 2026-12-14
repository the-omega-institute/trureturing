# The longest base-24 Harshad sequence from 1 has 28 terms

## Abstract

From 1, the longest base-24 Harshad path has 27 edges (28 terms), and no infinite legal sequence exists.

**Theorem 1.1 (Sharp path length and termination).**

Lean statement: `D5/S3/Arith/Digits/HarshadBaseTwentyFour.result`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Digits/HarshadBaseTwentyFour.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Benjamin Peet; Melanie Peña; Ian Rivera; Sean Rivera; Nolan Wegeleben (2026). *On termination of digit-sum quotient sequences for varying a₀ and base b*. DOI: [10.48550/arXiv.2612.12178](https://doi.org/10.48550/arXiv.2612.12178). URL: <https://arxiv.org/abs/2612.12178v1>.

*Commentary.*

A legal step takes a positive parent to a distinct child whose base-24 digit sum divides the child and whose exact quotient is the parent. A finite path starts at 1. There is a legal path with 27 edges, every legal finite path has at most 27 edges, and there is no infinite sequence of legal steps from 1. Counting the initial 1 gives a sharp maximum of 28 terms.

By the quotient rule in Section 2 and the equivalence in Lemma 3.3, each child is the parent times a multiplier of at least 2 that equals the child's digit sum. For a parent below 24 to the power d with d at most 42, a multiplier with k digits is bounded above by 23 times the sum of d and k. The exponential lower bound excludes k of 4 or more, so the multiplier is at most 23 times the sum of d and 3. The successor check uses the digit-sum congruence modulo 23 and evaluates digit sums with 45 digits of fuel, within the certified bound on each candidate product.

At each depth the proof checks the parent widths and exhaustively compares their successors with the next frontier. The frontier at depth 27 has an endpoint and the frontier at depth 28 is empty. Any infinite sequence would supply a prefix of 28 edges. Conjecture 7.1 for arbitrary bases remains open.

## References

- Truth anchor: `D5/S3/Arith/Digits/HarshadBaseTwentyFour.result`
