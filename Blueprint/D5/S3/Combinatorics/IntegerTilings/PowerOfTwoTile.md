# A three-element tile among the powers of two

## Abstract

A three-element subset of the powers of two tiles the integers by translation.

**Definition 1.1 (Translational tiling).**

$$\forall (S:\operatorname{Finset}\left(\mathbb{Z}\right)), \operatorname{Tiles}\left(S\right)\iff (\exists (T:\operatorname{Set}\left(\mathbb{Z}\right)), \forall (x:\mathbb{Z}), \exists (s:\mathbb{Z}), (s\in S\land x- s\in T)\land (\forall (u:\mathbb{Z}), (u\in S\land x- u\in T)\implies u=s))$$

*Formalization.* `D5/S3/Combinatorics/IntegerTilings/PowerOfTwoTile.Tiles` (`✓ std3`).

*Citation.* Itai Benjamini, Gady Kozma, Elad Tzalik (2026). *The Number of Tiles of ℤᵈ*. DOI: [10.37236/14513](https://doi.org/10.37236/14513). URL: <https://arxiv.org/abs/2303.07956v2>.

*Commentary.*

Page 1 defines a tile by a disjoint union of translates. At x, the unique tile element s specifies the unique translation x − s.

**Definition 1.2 (The size restriction in Question 9).**

$$claim\iff (\forall (n:\mathbb{N}), \forall (S:\operatorname{Finset}\left(\mathbb{Z}\right)), (\forall (s:\mathbb{Z}), s\in S\implies \exists (i:\mathbb{N}), i\le n\land s=2^{i})\implies \operatorname{Tiles}\left(S\right)\implies (\operatorname{card}\left(S\right)=1\lor \operatorname{card}\left(S\right)=2))$$

*Formalization.* `D5/S3/Combinatorics/IntegerTilings/PowerOfTwoTile.claim` (`✓ std3`).

*Citation.* Itai Benjamini, Gady Kozma, Elad Tzalik (2026). *The Number of Tiles of ℤᵈ*. DOI: [10.37236/14513](https://doi.org/10.37236/14513). URL: <https://arxiv.org/abs/2303.07956v2>.

*Commentary.*

Question 9 on page 6 asks whether every tile contained in the powers from 2⁰ through 2ⁿ has size one or two. The tiling predicate forces S to be nonempty by requiring a representation of zero.

**Theorem 1.3 (Refutation at cutoff four).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/PowerOfTwoTile.result` (`✓ std3`). ∎

*Resolves.* `Problems/benjamini-kozma-tzalik-2026-power-of-two-tiles` (refuted) by `D5/S3/Combinatorics/IntegerTilings/PowerOfTwoTile.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"benjamini-kozma-tzalik-2026-power-of-two-tiles","declaration_gid":"D5/S3/Combinatorics/IntegerTilings/PowerOfTwoTile.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Itai Benjamini, Gady Kozma, Elad Tzalik (2026). *The Number of Tiles of ℤᵈ*. DOI: [10.37236/14513](https://doi.org/10.37236/14513). URL: <https://arxiv.org/abs/2303.07956v2>.

*Commentary.*

At n = 4 take S = {1, 4, 16} and T = {0, 1, 2} + 9ℤ. The three sums of each tile point with the representatives 0, 1, 2 yield the residue triples (1, 2, 3), (4, 5, 6), and (7, 8, 0) modulo 9. Each integer therefore selects one tile point s and one translation x − s. The tile has cardinality three. Question 9 also asks for the full count at each cutoff.

## References

- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/PowerOfTwoTile.Tiles`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/PowerOfTwoTile.claim`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/PowerOfTwoTile.result`
