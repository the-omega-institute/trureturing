# Nathanson Problem 12 on three-element sumset trajectories

## Abstract

Exactly ℓ distinct prefixes of ordinary sumset cardinalities occur for three-element integer sets when ℓ ≥ 4.

**Theorem 1.1 (Classification of the finite prefixes).**

$$\forall (\ell : \mathbb{N}) (h_{\ell} : 4 \le \ell), \operatorname{let} profile : \mathbb{N} \to \left(\operatorname{Fin}\left(\ell\right) \to \mathbb{N}\right) := \lambda (b : \mathbb{N}) \mapsto \lambda (i : \operatorname{Fin}\left(\ell\right)) \mapsto \operatorname{Nat}.\operatorname{choose}\left(\operatorname{Fin}.\operatorname{val}\left(i\right) + 1 + 2, 2\right) - \operatorname{Nat}.\operatorname{choose}\left(\operatorname{Fin}.\operatorname{val}\left(i\right) + 1 + 2 - b, 2\right); \operatorname{let} trajectories : \operatorname{Finset}\left((\operatorname{Fin}\left(\ell\right) \to \mathbb{N})\right) := \operatorname{Finset}.\operatorname{image}\left(profile, \operatorname{Finset}.\operatorname{Icc}\left(2, \ell + 1\right)\right); (\operatorname{Finset}.\operatorname{card}\left(trajectories\right) = \ell) \land (\forall t \in \operatorname{Fin}\left(\ell\right) \to \mathbb{N},\; (t \in trajectories) \Leftrightarrow (\exists A \in \operatorname{Finset}\left(\mathbb{Z}\right),\; (\operatorname{Finset}.\operatorname{card}\left(A\right) = 3) \land (\forall i \in \operatorname{Fin}\left(\ell\right),\; t\left(i\right) = \operatorname{Finset}.\operatorname{card}\left(\operatorname{nsmul}\left(\operatorname{Fin}.\operatorname{val}\left(i\right) + 1, A\right)\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/NathansonTripleSumsetTrajectories.three_element_sumset_trajectories` (`✓ std3`). ∎

*Resolves.* `Problems/nathanson-2025-problem-12-triple-sumset-trajectories` (proved) by `D5/S3/Arith/Additive/NathansonTripleSumsetTrajectories.three_element_sumset_trajectories`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"nathanson-2025-problem-12-triple-sumset-trajectories","declaration_gid":"D5/S3/Arith/Additive/NathansonTripleSumsetTrajectories.three_element_sumset_trajectories","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Melvyn B. Nathanson (2025). *Problems in additive number theory. VI: Sizes of sumsets of finite sets*. DOI: [10.1007/s10474-025-01559-7](https://doi.org/10.1007/s10474-025-01559-7). URL: <https://arxiv.org/abs/2411.02365v5>.

*Commentary.*

Problem 12 of arXiv:2411.02365v5, §7, p. 17 asks for R♯ℤ(ℓ, 3) for ℓ ≥ 4.

The coordinate i counts the ordinary (i.val + 1)-fold sumset, allowing repeated summands from the same A at all orders. Subtractions in the profile take place in ℕ. The first conjunct gives exactly ℓ distinct profiles. The equivalence requires every listed profile to be realized and every length-ℓ trajectory of a three-element integer set to occur in the list.

Nathanson's Theorem 9 states the fixed-order spectrum. Its proof counts canonical coefficient pairs for a normalized triple {0, a, b}, with the same b at every order. Shin's Corollary 2.7 also states a fixed-order spectrum. Its proof gives a single Hilbert series for each triple, whose coefficients supply all orders. The prefix classification compares the profiles at order b, the first order where the count falls below the full binomial count. All b ≥ ℓ + 1 share the length-ℓ prefix of full binomial counts, and {0, 1, b} realizes every listed profile.

## References

- Truth anchor: `D5/S3/Arith/Additive/NathansonTripleSumsetTrajectories.three_element_sumset_trajectories`
