# Sharp adjunction can fail for overlapping lists

## Abstract

A seven-colour family has adjunction ratio 5/8 at s = d = 3.

**Definition 1.1 (Weight of an indexed family).**

$$\forall n \in \mathrm{Nat},\; \forall s \in \mathrm{Nat},\; \forall A \in \operatorname{List}\left(\operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right)\right),\; \operatorname{weight}\left(s, A\right) = \sum_{T \in \operatorname{minima}\left(A\right)} s^{-\operatorname{card}\left(T\right)}$$

*Formalization.* `D5/S0/Certificates/Combinatorics/AllaganSharpAdjunctionRefutation.weight` (`✓ std3`).

*Citation.* Julian Allagan, Benkam Bobga Jr, Kevin Pereyra, Fidele F. Ngwane, and Shanzhen Gao (2026). *Beyond the First Two Choice-Number Thresholds of Complete Bipartite Graphs*. URL: <https://arxiv.org/abs/2612.00371v1>.

*Commentary.*

In §1, minima(A) consists of those colour sets meeting every list in A for which no proper subset meets every list. The weight sums s to the negative of each set’s cardinality. The empty family has weight one and a family containing an empty list has weight zero.

**Definition 1.2 (Conjecture 8.3).**

$$claim \Leftrightarrow \left(\forall n \in \mathrm{Nat},\; \forall s \in \mathrm{Nat},\; \forall d \in \mathrm{Nat},\; \forall A \in \operatorname{List}\left(\operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right)\right),\; \forall D \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; 1 \le s \Rightarrow \left(d \le s \Rightarrow \left(\left(\forall L \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; L \in A \Rightarrow \operatorname{card}\left(L\right) = s\right) \Rightarrow \left(\operatorname{card}\left(D\right) = d \Rightarrow (1-\operatorname{exp}\left(-\frac{d}{s}\right)) \operatorname{weight}\left(s, A\right) \le \operatorname{weight}\left(s, \operatorname{append}\left(A, D\right)\right)\right)\right)\right)\right)$$

*Formalization.* `D5/S0/Certificates/Combinatorics/AllaganSharpAdjunctionRefutation.claim` (`✓ std3`).

*Citation.* Julian Allagan, Benkam Bobga Jr, Kevin Pereyra, Fidele F. Ngwane, and Shanzhen Gao (2026). *Beyond the First Two Choice-Number Thresholds of Complete Bipartite Graphs*. URL: <https://arxiv.org/abs/2612.00371v1>.

*Commentary.*

A is a finite indexed family, represented as a list so its members may repeat. The palette Fin(n) can contain every colour used by A and D after relabelling. A minimal hitting set contains no unused colour. append(A,D) adds D as a new list, and both weights use s. The division d/s in the exponential is real division.

**Theorem 1.3 (Refutation with three-element lists).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/AllaganSharpAdjunctionRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/allagan-et-al-2026-sharp-adjunction` (refuted) by `D5/S0/Certificates/Combinatorics/AllaganSharpAdjunctionRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"allagan-et-al-2026-sharp-adjunction","declaration_gid":"D5/S0/Certificates/Combinatorics/AllaganSharpAdjunctionRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Julian Allagan, Benkam Bobga Jr, Kevin Pereyra, Fidele F. Ngwane, and Shanzhen Gao (2026). *Beyond the First Two Choice-Number Thresholds of Complete Bipartite Graphs*. URL: <https://arxiv.org/abs/2612.00371v1>.

*Commentary.*

Append 012 to the eight three-element lists 034, 135, 245, 345, 236, 146, 346 and 056. A set is an inclusion-minimal hitting set exactly when it hits every list and each single-colour deletion fails to hit some list. Checking the 128 subsets for each family gives ten triples and two quadruples before adjunction, and six triples and two quadruples afterwards. Thus the weights are 32/81 and 20/81. Since exp(-1) < 3/8, the proposed factor at s = d = 3 exceeds the actual ratio 5/8.

## References

- Truth anchor: `D5/S0/Certificates/Combinatorics/AllaganSharpAdjunctionRefutation.claim`
- Truth anchor: `D5/S0/Certificates/Combinatorics/AllaganSharpAdjunctionRefutation.result`
- Truth anchor: `D5/S0/Certificates/Combinatorics/AllaganSharpAdjunctionRefutation.weight`
