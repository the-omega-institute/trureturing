# A least subtraction set with a nonzero difference

## Abstract

A period-five single-heap game refutes the proposed necessary condition for least subtraction sets.

**Definition 1.1 (Maki's necessary condition).**

$$claim=(\forall (d:\mathbb{N}), 0<d\implies \forall (W:\operatorname{Set}\left((\operatorname{Fin}\left(d\right)\to \mathbb{N})\right)), \forall (S:\operatorname{Set}\left((\operatorname{Fin}\left(d\right)\to \mathbb{N})\right)), \operatorname{realizes}\left(W, S\right)\implies (\forall (U:\operatorname{Set}\left((\operatorname{Fin}\left(d\right)\to \mathbb{N})\right)), \operatorname{realizes}\left(W, U\right)\implies S\subseteq U)\implies \{ w\mid w\in W\land (\exists (s:(\operatorname{Fin}\left(d\right)\to \mathbb{N})), s\in S\land (\exists (m:(\operatorname{Fin}\left(d\right)\to \mathbb{N})), m\in \operatorname{allowed}\left(W\right)\land s=w+m))\}=\left\{0\right\})$$

*Formalization.* `D5/S3/Combinatorics/Games/MakiLeastSubtractionRefutation.claim` (`✓ std3`).

*Citation.* Takuto Maki (2026). *Extremal elements of the family of subtraction sets with common P-positions in subtraction games*. DOI: [10.48550/arXiv.2612.03786](https://doi.org/10.48550/arXiv.2612.03786). URL: <https://arxiv.org/abs/2612.03786v1>.

*Commentary.*

Theorem 2.1 gives realizes(W,S): S excludes zero and a position lies outside W exactly when it is the sum of a position in W and a move in S. The set allowed(W) contains a vector m precisely when no two elements a,b of W satisfy a = b + m. The subset condition states that S is least among all sets realizing W. Conjecture 4.2 asserts the displayed singleton equality.

**Theorem 1.2 (A one-heap refutation).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Games/MakiLeastSubtractionRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/maki-2026-least-subtraction-set` (refuted) by `D5/S3/Combinatorics/Games/MakiLeastSubtractionRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"maki-2026-least-subtraction-set","declaration_gid":"D5/S3/Combinatorics/Games/MakiLeastSubtractionRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Takuto Maki (2026). *Extremal elements of the family of subtraction sets with common P-positions in subtraction games*. DOI: [10.48550/arXiv.2612.03786](https://doi.org/10.48550/arXiv.2612.03786). URL: <https://arxiv.org/abs/2612.03786v1>.

*Commentary.*

Maki uses the P-position residues zero and one modulo five in the example after Theorem 4.3, where Conjecture 4.2 implies that no least move set exists. For this same set of P-positions, take moves two and three. The two translates cover exactly the other three residues. Every set realizing W must contain two to cover heap two and three to cover heap four. Move one would take heap one to zero, and move four would take heap five to one. Those pairs of P-positions forbid the two alternative moves. Two is allowed because no two P-positions differ by two. The move three minus the allowed move two gives the P-position one, violating the proposed singleton equality.

## References

- Truth anchor: `D5/S3/Combinatorics/Games/MakiLeastSubtractionRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Games/MakiLeastSubtractionRefutation.result`
