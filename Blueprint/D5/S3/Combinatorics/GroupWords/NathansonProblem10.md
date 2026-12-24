# Binary fibers and inclusion-minimal supports

## Abstract

Nathanson Problem 10 is equivalent to an infinite binary multiplication fiber and finite inclusion-minimal supports at every length and target.

**Definition 1.1 (Asymptotically strict decrease).**

$$\forall (S : \operatorname{Type}), \forall (A : \mathbb{N} \to \operatorname{Set}\left(S\right)), \operatorname{ASD}\left(A\right) = ((\forall (j : \mathbb{N}), A\left(j + 1\right) \subseteq A\left(j\right)) \land (\operatorname{Set}.\operatorname{Infinite}\left(\{j : \mathbb{N} \mid A\left(j\right) \ne A\left(j + 1\right)\}\right)))$$

*Formalization.* `D5/S3/Combinatorics/GroupWords/NathansonProblem10.ASD` (`✓ std3`).

*Citation.* Melvyn B. Nathanson (2026). *Problems and results on intersections of product sets and sumsets in semigroups*. DOI: [10.48550/arXiv.2604.04781](https://doi.org/10.48550/arXiv.2604.04781). URL: <https://arxiv.org/abs/2604.04781v3>.

*Commentary.*

Nathanson calls a sequence decreasing when each next set is contained in its predecessor and asymptotically strictly decreasing when infinitely many adjacent pairs are strict. The Lean sequence index j corresponds to the paper's positive index q = j + 1.

**Definition 1.2 (The full positive spectrum).**

$$\forall (S : \operatorname{Type}), [\operatorname{Semigroup}\left(S\right)], \forall (A : \mathbb{N} \to \operatorname{Set}\left(S\right)), \operatorname{spectrum}\left(A\right) = \{n : \mathbb{N} \mid \operatorname{hfold}\left((\operatorname{Set}.\operatorname{iInter}\left(\operatorname{fun} (j : \mathbb{N}) \mapsto A\left(j\right)\right)), n\right) = \operatorname{Set}.\operatorname{iInter}\left(\operatorname{fun} (j : \mathbb{N}) \mapsto \operatorname{hfold}\left(A\left(j\right), n\right)\right)\}$$

*Formalization.* `D5/S3/Combinatorics/GroupWords/NathansonProblem10.spectrum` (`✓ std3`).

*Citation.* Melvyn B. Nathanson (2026). *Problems and results on intersections of product sets and sumsets in semigroups*. DOI: [10.48550/arXiv.2604.04781](https://doi.org/10.48550/arXiv.2604.04781). URL: <https://arxiv.org/abs/2604.04781v3>.

*Commentary.*

The spectrum records the positive lengths for which the product of the common intersection equals the intersection of the products. Ordered factors and repetitions are retained. In Lean the exponent n is the zero-based representative of the paper's h = n + 1, so spectrum A = univ denotes every positive length and spectrumFamily S = {univ} denotes the singleton family of spectra.

**Definition 1.3 (The ambient binary fiber).**

$$\forall (S : \operatorname{Type}), [\operatorname{Semigroup}\left(S\right)], \forall (x : S), \operatorname{BinaryFiber}\left(x\right) = \{p : S\times S \mid \operatorname{fst}\left(p\right) \cdot \operatorname{snd}\left(p\right) = x\}$$

*Formalization.* `D5/S3/Combinatorics/GroupWords/NathansonProblem10.BinaryFiber` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Melvyn B. Nathanson (2026). *Problems and results on intersections of product sets and sumsets in semigroups*. DOI: [10.48550/arXiv.2604.04781](https://doi.org/10.48550/arXiv.2604.04781). URL: <https://arxiv.org/abs/2604.04781v3>.

*Commentary.*

BinaryFiber x is the subtype of ordered pairs (a,b) with a*b = x. An infinite binary fiber pads on the left to give an infinite representation fiber at every positive length h >= 2, and conversely any eventual infinite representation fiber forces an infinite binary fiber.

**Definition 1.4 (Finite inclusion-minimal supports).**

$$\forall (S : \operatorname{Type}), [\operatorname{Semigroup}\left(S\right)], \forall (n : \mathbb{N}), \forall (x : S), \operatorname{minimalSupports}\left(n, x\right) = \{F : \operatorname{Finset}\left(S\right) \mid \operatorname{Minimal}\left((\operatorname{fun} (G : \operatorname{Finset}\left(S\right)) \mapsto x \in \operatorname{hfold}\left(G, n\right)), F\right)\}$$

*Formalization.* `D5/S3/Combinatorics/GroupWords/NathansonProblem10.minimalSupports` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Melvyn B. Nathanson (2026). *Problems and results on intersections of product sets and sumsets in semigroups*. DOI: [10.48550/arXiv.2604.04781](https://doi.org/10.48550/arXiv.2604.04781). URL: <https://arxiv.org/abs/2604.04781v3>.

*Commentary.*

minimalSupports n x is the family of finite inclusion-minimal supports F for which x belongs to the exact (n+1)-fold product of F. Every such support has at most n+1 elements. Finiteness is exactly the condition that product membership commutes with intersections along asymptotically strictly decreasing families.

**Theorem 1.5 (Characterization of Problem 10).**

$$\forall (S : \operatorname{Type}), [\operatorname{Semigroup}\left(S\right)], \left((\exists (n0 : \mathbb{N}), \forall (n : \mathbb{N}), n0 \le n \Rightarrow \exists (x : S), \operatorname{Infinite}\left((\operatorname{Rep}\left(\operatorname{univ}, n, x\right))\right)) \land (\operatorname{spectrumFamily}\left(S\right) = \{\operatorname{univ}\})\right) \Leftrightarrow \left((\exists (x : S), \operatorname{Infinite}\left((\operatorname{BinaryFiber}\left(x\right))\right)) \land (\forall (n : \mathbb{N}), \forall (x : S), \operatorname{Set}.\operatorname{Finite}\left((\operatorname{minimalSupports}\left(n, x\right))\right))\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupWords/NathansonProblem10.result` (`✓ std3`). ∎

*Resolves.* `Problems/nathanson-2026-problem10-binary-fiber-minimum-supports` (proved) by `D5/S3/Combinatorics/GroupWords/NathansonProblem10.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"nathanson-2026-problem10-binary-fiber-minimum-supports","declaration_gid":"D5/S3/Combinatorics/GroupWords/NathansonProblem10.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Melvyn B. Nathanson (2026). *Problems and results on intersections of product sets and sumsets in semigroups*. DOI: [10.48550/arXiv.2604.04781](https://doi.org/10.48550/arXiv.2604.04781). URL: <https://arxiv.org/abs/2604.04781v3>.

*Commentary.*

Nathanson's v3 Problem 10 (v2 Problem 8) asks which semigroups satisfy both eventual infinite representation fibers and the condition that the family of spectra is a singleton. The source is Melvyn B. Nathanson, Problems and results on intersections of product sets and sumsets in semigroups, arXiv:2604.04781v3, p. 6. The issue for this resolution is #46391.

The theorem translates the paper's positive length h to the Lean index n with h = n + 1. The paper's threshold h0 corresponds to n0 + 1, and its sequence index q corresponds to j + 1. Its left side is the conjunction of an n0 such that every n >= n0 has a target with infinitely many ordered (n+1)-factor representations, and spectrumFamily S = {univ}. Its right side is the conjunction of an x with an infinite BinaryFiber x and finite minimalSupports n x for every n and x.

For the representation clause, repSet and Rep retain the complete ordered tuple and repetitions. The equivalence at binary length identifies Rep univ 1 x with BinaryFiber x. Splitting off the first factor gives the successor representation equivalence, so one infinite binary fiber pads to every length h >= 2. In the reverse direction, finiteness of every binary fiber would inductively make every representation fiber finite.

For the spectrum clause, each representation has a finite support and the minimal-support lemma gives an inclusion-minimal finite support. Finite inclusion-minimal support families stabilize through an antitone intersection, so every positive length remains in the spectrum. If a family of inclusion-minimal supports is infinite, its uniformly bounded supports yield a sunflower with a common root and nonempty pairwise disjoint petals. The unions of successive tails of those supports are strictly decreasing, every tail still represents x at length n+1, and the common intersection is the root, whose (n+1)-fold product omits x by inclusion-minimality. This supplies the missing exponent.

An infinite binary fiber also makes S infinite. A tail family of an injection from the naturals into S is strictly decreasing. With finite families of inclusion-minimal supports, every ASD sequence has spectrum univ. The strictly decreasing tail sequence supplies the reverse inclusion, giving spectrumFamily S = {univ}. The conclusion is for semigroups, with no identity or commutativity assumption.

The Lean example uses the left-zero semigroup on the naturals, with a*b = a. Every positive product is its first factor. The binary fiber over 0 contains every pair (0,b), and the only inclusion-minimal support for a target x at any positive length is {x}.

## References

- Truth anchor: `D5/S3/Combinatorics/GroupWords/NathansonProblem10.ASD`
- Truth anchor: `D5/S3/Combinatorics/GroupWords/NathansonProblem10.BinaryFiber`
- Truth anchor: `D5/S3/Combinatorics/GroupWords/NathansonProblem10.minimalSupports`
- Truth anchor: `D5/S3/Combinatorics/GroupWords/NathansonProblem10.result`
- Truth anchor: `D5/S3/Combinatorics/GroupWords/NathansonProblem10.spectrum`
