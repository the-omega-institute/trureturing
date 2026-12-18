# Uniform multiplicity of real prefix images

## Abstract

Lattice spacing and uniform counts of prefix images entering a real interval.

**Definition 1.1 (Chronological pairs of words).**

Lean statement: `D5/S3/Geometry/FrankTiles/PrefixGeometry.Prefix`

*Formalization.* `D5/S3/Geometry/FrankTiles/PrefixGeometry.Prefix` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

A prefix of length n consists of two digit words of that length, the first for the point x and the second for x-s.

**Definition 1.2 (Most-significant-first integer value).**

Lean statement: `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixValue`

*Formalization.* `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixValue` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Reverse the chronological word before applying wordValue. Its integer value P(w) is the sum of digitValue(k,w_i)·3^(n-1-i).

**Definition 1.3 (Terminal signed displacement).**

Lean statement: `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixEnd`

*Formalization.* `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixEnd` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For a pair p=(u,v), the terminal displacement is 3^n s + P(v)-P(u).

**Theorem 1.4 (Empty prefix state).**

Lean statement: `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixEnd_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixEnd_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The terminal displacement for an empty pair is s.

**Theorem 1.5 (Recursion on the chronological head).**

Lean statement: `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixEnd_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixEnd_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For a nonempty prefix, apply the signed step 3s+b-a from its two first digits a,b, then use the two remaining tails.

**Theorem 1.6 (Translate and terminal state determine labels).**

Lean statement: `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixValue_end_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixValue_end_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For fixed k,s,n the map from a prefix (u,v) to (P(u),prefixEnd(k,s,(u,v))) is injective. The terminal displacement determines P(v) from P(u). Residue injectivity modulo 3^n then recovers both words.

**Definition 1.7 (Actual scaled overlap image).**

Lean statement: `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixImage`

*Formalization.* `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixImage` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For p=(u,v) with final state t, the image consists of (P(u)+z)/3^n where z is in O_t.

**Theorem 1.8 (Empty-prefix image).**

Lean statement: `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixImage_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixImage_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The affine image for the empty pair is the initial overlap.

**Theorem 1.9 (Signed cylinder recursion).**

Lean statement: `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixImage_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixImage_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

A nonempty prefix image factors into its first affine contraction composed with the prefix image of the two tails from the updated state.

**Theorem 1.10 (The geometric inclusion of each cylinder).**

Lean statement: `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixImage_subset_overlap`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixImage_subset_overlap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For every ordered prefix its image is a subset of the original signed overlap, by the exact forward recursion.

**Definition 1.11 (Finite nonzero displacement interval).**

Lean statement: `D5/S3/Geometry/FrankTiles/PrefixGeometry.signedStates`

*Formalization.* `D5/S3/Geometry/FrankTiles/PrefixGeometry.signedStates` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For integer R the state set consists of the integers between -R and R with zero removed.

**Theorem 1.12 (Signed-state membership).**

Lean statement: `D5/S3/Geometry/FrankTiles/PrefixGeometry.mem_signedStates`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/PrefixGeometry.mem_signedStates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

An integer belongs to signedStates(R) exactly when it is nonzero and lies between -R and R.

**Definition 1.13 (The actual nonzero overlaps).**

Lean statement: `D5/S3/Geometry/FrankTiles/PrefixGeometry.overlapStates`

*Formalization.* `D5/S3/Geometry/FrankTiles/PrefixGeometry.overlapStates` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Use the signed interval at radius floor((M+1)/2), including the endpoint singleton states when M is odd.

**Theorem 1.14 (Exact overlap-state membership).**

Lean statement: `D5/S3/Geometry/FrankTiles/PrefixGeometry.mem_overlapStates`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/PrefixGeometry.mem_overlapStates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Membership is equivalent to a nonzero displacement with nonempty actual overlap.

**Definition 1.15 (Signed lifts of the core).**

Lean statement: `D5/S3/Geometry/FrankTiles/PrefixGeometry.contactCoreStates`

*Formalization.* `D5/S3/Geometry/FrankTiles/PrefixGeometry.contactCoreStates` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Use the signed interval at radius floor(M/2), omitting zero and any odd-M extreme singleton states.

**Theorem 1.16 (Signed-core size).**

Lean statement: `D5/S3/Geometry/FrankTiles/PrefixGeometry.contactCoreStates_card`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/PrefixGeometry.contactCoreStates_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The signed core has exactly twice the folded core size.

**Definition 1.17 (Prefixes meeting a real set).**

Lean statement: `D5/S3/Geometry/FrankTiles/PrefixGeometry.enteringPrefixes`

*Formalization.* `D5/S3/Geometry/FrankTiles/PrefixGeometry.enteringPrefixes` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Keep the labelled pairs of length n whose terminal state lies in a specified finite integer set S and whose actual affine overlap image meets a specified real set U.

**Theorem 1.18 (Membership in the entering-prefix set).**

Lean statement: `D5/S3/Geometry/FrankTiles/PrefixGeometry.mem_enteringPrefixes`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/PrefixGeometry.mem_enteringPrefixes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

A prefix belongs exactly when its terminal state lies in S and the intersection of its actual prefix image with U is nonempty.

**Theorem 1.19 (Uniform Euclidean prefix count).**

Lean statement: `D5/S3/Geometry/FrankTiles/PrefixGeometry.enteringPrefixes_card_le`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/PrefixGeometry.enteringPrefixes_card_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For any k,s,n and finite signed state set S, if all pairs of points of U are at distance at most 3^(-n), the number of entering labelled prefixes is at most (floor(1+diam K_k)+1)·|S|. The bound is independent of n for fixed k and S.

Two first-word lattice translates with images meeting U differ by at most 1+diam K_k in integer coordinates. Their possible integer values therefore number at most floor(1+diam K_k)+1. Each such value together with a terminal state determines both ordered words by prefixValue_end_injective. This counts labelled prefixes even when their geometric images coincide.

## References

- Truth anchor: `D5/S3/Geometry/FrankTiles/PrefixGeometry.Prefix`
- Truth anchor: `D5/S3/Geometry/FrankTiles/PrefixGeometry.contactCoreStates`
- Truth anchor: `D5/S3/Geometry/FrankTiles/PrefixGeometry.contactCoreStates_card`
- Truth anchor: `D5/S3/Geometry/FrankTiles/PrefixGeometry.enteringPrefixes`
- Truth anchor: `D5/S3/Geometry/FrankTiles/PrefixGeometry.enteringPrefixes_card_le`
- Truth anchor: `D5/S3/Geometry/FrankTiles/PrefixGeometry.mem_enteringPrefixes`
- Truth anchor: `D5/S3/Geometry/FrankTiles/PrefixGeometry.mem_overlapStates`
- Truth anchor: `D5/S3/Geometry/FrankTiles/PrefixGeometry.mem_signedStates`
- Truth anchor: `D5/S3/Geometry/FrankTiles/PrefixGeometry.overlapStates`
- Truth anchor: `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixEnd`
- Truth anchor: `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixEnd_succ`
- Truth anchor: `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixEnd_zero`
- Truth anchor: `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixImage`
- Truth anchor: `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixImage_subset_overlap`
- Truth anchor: `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixImage_succ`
- Truth anchor: `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixImage_zero`
- Truth anchor: `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixValue`
- Truth anchor: `D5/S3/Geometry/FrankTiles/PrefixGeometry.prefixValue_end_injective`
- Truth anchor: `D5/S3/Geometry/FrankTiles/PrefixGeometry.signedStates`
- Dependency: [D5/S3/Geometry/FrankTiles/IntegerOverlaps](IntegerOverlaps.md)
