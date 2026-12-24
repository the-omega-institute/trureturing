# Beaton–Britt Conjecture 6.1(2)

## Abstract

The vincular patterns 13-24 and 24-13 have equal avoidance counts in every size.

**Definition 1.1 (The two avoidance classes).**

Lean statement: `D5/S3/Combinatorics/Permutation/BeatonBrittWilfEquivalence.Avoiders`

*Formalization.* `D5/S3/Combinatorics/Permutation/BeatonBrittWilfEquivalence.Avoiders` (`✓ std3`).

*Citation.* Nicholas Beaton, Nathan Britt (2026). *23-1-4 avoiding permutations and the powered Catalan numbers*. DOI: [10.48550/arXiv.2612.16039](https://doi.org/10.48550/arXiv.2612.16039). URL: <https://arxiv.org/pdf/2612.16039v1>.

*Commentary.*

Avoiders n b consists of lists p permuting 1 through n. For zero-based positions i and j with i+1<j and j+1<p.length, the list must avoid p[i]<p[j]<p[i+1]<p[j+1] when b is false and p[j]<p[i]<p[j+1]<p[i+1] when b is true. The two adjacent pairs may immediately follow one another.

**Theorem 1.2 (Equality of the avoidance counts).**

$$\forall n \in \mathrm{Nat},\; \operatorname{card}\left(\operatorname{Avoiders}\left(n, \mathrm{false}\right)\right) = \operatorname{card}\left(\operatorname{Avoiders}\left(n, \mathrm{true}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/BeatonBrittWilfEquivalence.result` (`✓ std3`). ∎

*Resolves.* `Problems/beaton-britt-vincular-wilf-equivalence` (proved) by `D5/S3/Combinatorics/Permutation/BeatonBrittWilfEquivalence.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"beaton-britt-vincular-wilf-equivalence","declaration_gid":"D5/S3/Combinatorics/Permutation/BeatonBrittWilfEquivalence.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Nicholas Beaton, Nathan Britt (2026). *23-1-4 avoiding permutations and the powered Catalan numbers*. DOI: [10.48550/arXiv.2612.16039](https://doi.org/10.48550/arXiv.2612.16039). URL: <https://arxiv.org/pdf/2612.16039v1>.

*Commentary.*

For every natural n, including zero, the two classes have the same Nat.card. Split a list into maximal strictly increasing runs, reverse their order, and normalize by swapping adjacent runs whenever the maximum of the left run is below the minimum of the right run. The swaps strictly decrease the number of increasing pairs of disjoint run intervals. Overlapping swap choices rejoin by transitivity of the interval order, and disjoint swaps commute.

At a normal form, no increasing pair straddles a run boundary. The two increasing pairs in a crossing belong to distinct runs with overlapping intervals, so the swaps preserve their order. Run reversal exchanges the forbidden orderings. Reversal turns a swap into a swap in the opposite direction, so a second reversal and normalization recover the original runs. The resulting maps preserve list permutations and define an Equiv. Nat.card_congr gives the displayed equality.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/BeatonBrittWilfEquivalence.Avoiders`
- Truth anchor: `D5/S3/Combinatorics/Permutation/BeatonBrittWilfEquivalence.result`
