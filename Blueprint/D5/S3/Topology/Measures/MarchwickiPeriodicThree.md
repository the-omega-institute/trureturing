# A multigeometric counterexample at the third power

## Abstract

The complete periodic block (156, 47, 16) at ratio 1/64 gives a centre interval in the threefold sum and gaps accumulating at the centre of the fourfold sum.

**Definition 1.1 (The implication in the multigeometric clause of Question 4.8).**

$$claim \Leftrightarrow \begin{aligned}\forall (a : \mathbb{N} \to \mathbb{R}), (\forall (n : \mathbb{N}), 0<\operatorname{a}\left(n\right)) \Rightarrow \operatorname{Summable}\left(a\right) \Rightarrow \operatorname{tsum}\left(a\right)=1 \Rightarrow \\(\forall (n : \mathbb{N}), \operatorname{tail}\left(a, n\right)<\operatorname{a}\left(n\right)) \Rightarrow \\(\exists (l : \mathbb{N}), 0<l \land \exists (k : \operatorname{Fin}\left(l\right) \to \mathbb{Z}) (r : \mathbb{R}) (c : \mathbb{R}),\\(\forall (i : \operatorname{Fin}\left(l\right)), 0<\operatorname{k}\left(i\right)) \land 0<r \land r<1 \land 0<c \land \\\forall (n : \mathbb{N}) (i : \operatorname{Fin}\left(l\right)), \operatorname{a}\left(l \cdot n+\operatorname{val}\left(i\right)\right)=c \operatorname{realCast}\left(\operatorname{k}\left(i\right)\right) r^{n+1}) \Rightarrow \\\operatorname{let} C := \operatorname{achievement}\left(a\right) \operatorname{in}\\\frac{3}{2} \in \operatorname{interior}\left(\operatorname{minkowski}\left(3, C\right)\right) \Rightarrow 2 \in \operatorname{interior}\left(\operatorname{minkowski}\left(4, C\right)\right)\end{aligned}$$

*Formalization.* `D5/S3/Topology/Measures/MarchwickiPeriodicThree.claim` (`✓ std3`).

*Citation.* Jacek Marchwicki (2026). *Sum of two central Cantor sets which is a Cantorval with no interval in the middle*. URL: <https://arxiv.org/abs/2612.25562v1>.

*Commentary.*

The series is positive, summable, has sum one, and each term exceeds the tail starting at the next index. It consists of a nonempty block of positive integer coefficients with positive scale c and ratio r in (0, 1). The first block uses exponent one. The achievement set takes sums over all subsets of the series indices. The m-fold Minkowski sum consists of sums of families indexed by Fin m with every value in C.

**Theorem 1.2 (Refutation by a complete periodic block).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/MarchwickiPeriodicThree.result` (`✓ std3`). ∎

*Resolves.* `Problems/marchwicki-2026-question-4-8-multigeometric` (refuted) by `D5/S3/Topology/Measures/MarchwickiPeriodicThree.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"marchwicki-2026-question-4-8-multigeometric","declaration_gid":"D5/S3/Topology/Measures/MarchwickiPeriodicThree.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Jacek Marchwicki (2026). *Sum of two central Cantor sets which is a Cantorval with no interval in the middle*. URL: <https://arxiv.org/abs/2612.25562v1>.

*Commentary.*

Use q = 1/64 and weights 156, 47, 16 in that order. The unscaled geometric series starting at exponent one has total 73/21. Multiplication by 21/73 makes its sum one and gives C = (21/73) E(156, 47, 16; 1/64). In each block the three margins over the remaining tail are positive, so the series is strictly fast-convergent.

Each digit in an m-fold sum records how many copies of each term are selected. For the third power the 64 digits cover all residues modulo 64. The unscaled exponent-one digit set K is compact, lies in [0, 73/7], and its integer translates cover the real line. The covering follows by prepending a digit of the required residue and taking limits of the resulting base-64 grid points.

Among the nonzero integer shifts of 73/14, ten lie in the hull of K. In units of 1/14, a candidate numerator n can survive a first digit d only if 64n − 14d is still in the hull. Four steps leave no candidate. The complement of the union of nonzero translates is open and contained in K. It contains 73/14, which normalizes to 3/2.

For the fourth power, subtract two from each digit coefficient. In the exponent-zero expansion the largest signed digit is 438 and the next largest is 422. The tail after the first digit has absolute value at most 146/21, leaving a gap containing 861/2. Every nonzero signed digit has absolute value at least 15, so the scaled gap points recur after any number of zero digits. After normalization and translation they approach 2 through points outside the fourfold sum.

## References

- Truth anchor: `D5/S3/Topology/Measures/MarchwickiPeriodicThree.claim`
- Truth anchor: `D5/S3/Topology/Measures/MarchwickiPeriodicThree.result`
- Dependency: [D5/S3/Topology/Measures/MarchwickiOddCentre](MarchwickiOddCentre.md)
