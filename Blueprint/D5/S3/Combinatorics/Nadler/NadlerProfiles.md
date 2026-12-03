# Future counts of Nadler's active profiles

## Abstract

Future walk counts through the adjacency radius separate Nadler's realizable profiles, and the horizon is sharp.

For every positive radius m, Theorem 2 says “Moreover, every realizable profile already occurs in” the admissible family at permutation length m + 1. Theorem 4 assigns the dead state initial weight one. Corollary 6 gives positivity of the initial vector, and Corollary 4 gives 2^(m+1) − m − 1 states including the dead state.

**Definition 1.1 (Minimum excluded deficit).**

Lean statement: `D5/S3/Combinatorics/Nadler/NadlerProfiles.IsMex`

*Formalization.* `D5/S3/Combinatorics/Nadler/NadlerProfiles.IsMex` (`✓ std3`).

*Citation.* Nathaniel Nadler (2026). *123-Avoiding permutations with an adjacency constraint*. DOI: [10.48550/arXiv.2610.02526](https://doi.org/10.48550/arXiv.2610.02526). URL: <https://arxiv.org/abs/2610.02526v1>.

*Commentary.*

The value x is absent from the list, and every natural number below x occurs in it. This expresses Definition 5.

**Definition 1.2 (Realizable profiles).**

Lean statement: `D5/S3/Combinatorics/Nadler/NadlerProfiles.PaperProfile`

*Formalization.* `D5/S3/Combinatorics/Nadler/NadlerProfiles.PaperProfile` (`✓ std3`).

*Citation.* Nathaniel Nadler (2026). *123-Avoiding permutations with an adjacency constraint*. DOI: [10.48550/arXiv.2610.02526](https://doi.org/10.48550/arXiv.2610.02526). URL: <https://arxiv.org/abs/2610.02526v1>.

*Commentary.*

Each deficit is below m. The list is strictly increasing, including the empty list for the dead state, or consists of a nonempty strictly increasing prefix followed by its minimum excluded value strictly below the last prefix entry. This expresses Definition 2 and Theorem 2. Distinctness implies that the length is at most m.

**Definition 1.3 (Successor under insertion).**

Lean statement: `D5/S3/Combinatorics/Nadler/NadlerProfiles.paperChild`

*Formalization.* `D5/S3/Combinatorics/Nadler/NadlerProfiles.paperChild` (`✓ std3`).

*Citation.* Nathaniel Nadler (2026). *123-Avoiding permutations with an adjacency constraint*. DOI: [10.48550/arXiv.2610.02526](https://doi.org/10.48550/arXiv.2610.02526). URL: <https://arxiv.org/abs/2610.02526v1>.

*Commentary.*

The legal sites j range from zero to one less than the profile length. At the front site, prepend zero to all old deficits after incrementing them. At an internal site, increment the first j old deficits and append zero. Stop just before the first entry equal to m, as in Definitions 3 and 4.

**Definition 1.4 (Future walk counts).**

Lean statement: `D5/S3/Combinatorics/Nadler/NadlerProfiles.paperWalks`

*Formalization.* `D5/S3/Combinatorics/Nadler/NadlerProfiles.paperWalks` (`✓ std3`).

*Citation.* Nathaniel Nadler (2026). *123-Avoiding permutations with an adjacency constraint*. DOI: [10.48550/arXiv.2610.02526](https://doi.org/10.48550/arXiv.2610.02526). URL: <https://arxiv.org/abs/2610.02526v1>.

*Commentary.*

Time zero has count one. At each later time sum the preceding counts from the children indexed by the legal sites. The dead state has no sites. These counts are the entries of the transfer matrix raised to the walk length acting on the vector of ones in Theorem 5.

**Definition 1.5 (Lengths below a deficit threshold).**

Lean statement: `D5/S3/Combinatorics/Nadler/NadlerProfiles.live`

*Formalization.* `D5/S3/Combinatorics/Nadler/NadlerProfiles.live` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Nathaniel Nadler (2026). *123-Avoiding permutations with an adjacency constraint*. DOI: [10.48550/arXiv.2610.02526](https://doi.org/10.48550/arXiv.2610.02526). URL: <https://arxiv.org/abs/2610.02526v1>.

*Commentary.*

Take the length of the longest initial segment whose deficits are strictly below b.

**Theorem 1.6 (Equality of count prefixes).**

$$\forall m \in \mathbb{N},\; \forall xs \in \operatorname{List}\left(\mathbb{N}\right),\; \forall ys \in \operatorname{List}\left(\mathbb{N}\right),\; \forall k \in \mathbb{N},\; k\le m\implies \operatorname{PaperProfile}\left(m, xs\right)\implies \operatorname{PaperProfile}\left(m, ys\right)\implies (\forall t \in \mathbb{N},\; t\le k\implies \operatorname{paperWalks}\left(m, t, xs\right) = \operatorname{paperWalks}\left(m, t, ys\right))\iff (\forall s \in \mathbb{N},\; s<k\implies \operatorname{live}\left(m-s, xs\right) = \operatorname{live}\left(m-s, ys\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Nadler/NadlerProfiles.paper_walks_prefix_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nathaniel Nadler (2026). *123-Avoiding permutations with an adjacency constraint*. DOI: [10.48550/arXiv.2610.02526](https://doi.org/10.48550/arXiv.2610.02526). URL: <https://arxiv.org/abs/2610.02526v1>.

*Commentary.*

For k from zero through m, equality of counts through time k is equivalent to equality of the first k threshold lengths, in order from m downwards. For b positive and at most m, let a be the old length below b − 1. The new length below b is 1 + a at the front, j + 1 at an internal site j ≤ a, and a at any other internal site. This is nondecreasing in a, with a strict increase at the front. Once the parent lengths agree, the same sites contribute on both sides.

**Theorem 1.7 (The future-count classes are singletons).**

$$\forall m \in \mathbb{N},\; \forall xs \in \operatorname{List}\left(\mathbb{N}\right),\; \forall ys \in \operatorname{List}\left(\mathbb{N}\right),\; 0<m\implies \operatorname{PaperProfile}\left(m, xs\right)\implies \operatorname{PaperProfile}\left(m, ys\right)\implies (\forall t \in \mathbb{N},\; t\le m\implies \operatorname{paperWalks}\left(m, t, xs\right) = \operatorname{paperWalks}\left(m, t, ys\right))\iff xs = ys$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Nadler/NadlerProfiles.paper_bounded_equivalence_iff` (`✓ std3`). ∎

*Resolves.* `Problems/nadler-2026-profile-future-count-equivalence` (proved) by `D5/S3/Combinatorics/Nadler/NadlerProfiles.paper_bounded_equivalence_iff`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"nadler-2026-profile-future-count-equivalence","declaration_gid":"D5/S3/Combinatorics/Nadler/NadlerProfiles.paper_bounded_equivalence_iff","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Nathaniel Nadler (2026). *123-Avoiding permutations with an adjacency constraint*. DOI: [10.48550/arXiv.2610.02526](https://doi.org/10.48550/arXiv.2610.02526). URL: <https://arxiv.org/abs/2610.02526v1>.

*Commentary.*

The full threshold vector recovers the length and each running maximum. Every nonterminal deficit sets a new maximum. If the last maximum is unchanged, the last deficit is the minimum excluded value of the preceding list. Distinct profiles therefore differ at a positive time at most m. Equality at every time also characterizes profile equality. Corollary 4 yields 2^(m+1) − m − 1 classes. Section 9.1's question about the minimum size of a representation of the scalar counting sequence remains open here.

**Theorem 1.8 (Sharpness of the horizon).**

$$\forall m \in \mathbb{N},\; 1<m\implies \operatorname{PaperProfile}\left(m, [1]\right)\land \operatorname{PaperProfile}\left(m, [0]\right)\land (\forall t \in \mathbb{N},\; t<m\implies \operatorname{paperWalks}\left(m, t, [1]\right) = \operatorname{paperWalks}\left(m, t, [0]\right))\land \operatorname{paperWalks}\left(m, m, [1]\right)<\operatorname{paperWalks}\left(m, m, [0]\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Nadler/NadlerProfiles.paper_sharp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nathaniel Nadler (2026). *123-Avoiding permutations with an adjacency constraint*. DOI: [10.48550/arXiv.2610.02526](https://doi.org/10.48550/arXiv.2610.02526). URL: <https://arxiv.org/abs/2610.02526v1>.

*Commentary.*

For m at least two, the singleton deficits 1 and 0 are both realizable. Their counts agree below m, and the count from deficit 1 is smaller at time m. At radius one, the dead state and singleton deficit 0 first differ at time one.

## References

- Truth anchor: `D5/S3/Combinatorics/Nadler/NadlerProfiles.IsMex`
- Truth anchor: `D5/S3/Combinatorics/Nadler/NadlerProfiles.PaperProfile`
- Truth anchor: `D5/S3/Combinatorics/Nadler/NadlerProfiles.live`
- Truth anchor: `D5/S3/Combinatorics/Nadler/NadlerProfiles.paperChild`
- Truth anchor: `D5/S3/Combinatorics/Nadler/NadlerProfiles.paperWalks`
- Truth anchor: `D5/S3/Combinatorics/Nadler/NadlerProfiles.paper_bounded_equivalence_iff`
- Truth anchor: `D5/S3/Combinatorics/Nadler/NadlerProfiles.paper_sharp`
- Truth anchor: `D5/S3/Combinatorics/Nadler/NadlerProfiles.paper_walks_prefix_iff`
