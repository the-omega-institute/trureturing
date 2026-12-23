# Hussain Question 4 on membership depth

## Abstract

A finite binary language has deterministic membership depth four and arbitrary membership depth two.

**Definition 1.1 (Universal equality of the two membership depths).**

$$\operatorname{claim} \Leftrightarrow \left(\begin{aligned}&\forall (A: \operatorname{Type}) [\operatorname{Fintype}\left(A\right)],\quad2 \le \operatorname{Fintype.card}\left(A\right) \longrightarrow\\&\forall (L: \operatorname{Set}\left(\operatorname{List}\left(A\right)\right)) (n: \mathbb{N}),\quad1 \le n \longrightarrow \operatorname{SubwordClosed}\left(L\right) \longrightarrow\\&\operatorname{deterministicMembershipDepth}\left(L, n\right) = \operatorname{arbitraryMembershipDepth}\left(L, n\right)\end{aligned}\right)$$

*Formalization.* `D5/S3/Observer/Budget/HussainMembershipDepth.claim` (`✓ std3`).

*Citation.* Shahid Hussain (2026). *Decision trees for subword-closed languages over arbitrary finite alphabets*. DOI: [10.48550/arXiv.2611.27454](https://doi.org/10.48550/arXiv.2611.27454). URL: <https://arxiv.org/abs/2611.27454v1>.

*Commentary.*

Question 4 in §6 concerns both membership depths from §2, Definitions 3–5 and 7–8. Every word of length n must have a compatible complete path, and every compatible complete path must return its membership label. The bound covers all complete paths and counts query nodes. A constant false leaf gives depth zero when the member slice is empty.

A deterministic tree has one unlabeled edge out of the root and distinct letter branches at each query node. An arbitrary tree may have several unlabeled root edges and several branches carrying the same letter at a query. Its minimum depth is the maximum minimum certificate size over the entire finite input domain, as in Proposition 1. A complete path yields a certificate by taking its distinct queried positions. Conversely, one root branch per input can query that input’s certificate and return its label.

**Theorem 1.2 (The two membership depths differ).**

$$\neg\left(\begin{aligned}&\forall (A: \operatorname{Type}) [\operatorname{Fintype}\left(A\right)],\quad2 \le \operatorname{Fintype.card}\left(A\right) \longrightarrow\\&\forall (L: \operatorname{Set}\left(\operatorname{List}\left(A\right)\right)) (n: \mathbb{N}),\quad1 \le n \longrightarrow \operatorname{SubwordClosed}\left(L\right) \longrightarrow\\&\operatorname{deterministicMembershipDepth}\left(L, n\right) = \operatorname{arbitraryMembershipDepth}\left(L, n\right)\end{aligned}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Budget/HussainMembershipDepth.result` (`✓ std3`). ∎

*Resolves.* `Problems/hussain-2026-membership-depth-question-4` (refuted) by `D5/S3/Observer/Budget/HussainMembershipDepth.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hussain-2026-membership-depth-question-4","declaration_gid":"D5/S3/Observer/Budget/HussainMembershipDepth.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Shahid Hussain (2026). *Decision trees for subword-closed languages over arbitrary finite alphabets*. DOI: [10.48550/arXiv.2611.27454](https://doi.org/10.48550/arXiv.2611.27454). URL: <https://arxiv.org/abs/2611.27454v1>.

*Commentary.*

Take the scattered-subword closure of the binary words of length four with two ones in the first pair or two ones in the second pair. The language is finite. A scattered subword of the same length as its generator equals that generator, so membership on the four-letter slice is exactly the disjunction of those two conditions.

To certify acceptance, show two ones in one pair. To certify rejection, show a zero in each pair. For the all-ones word, a singleton coordinate can also agree with a rejected word that has a one only at that coordinate. Thus the arbitrary depth is two.

Against a deterministic tree, answer one on the first distinct coordinate queried in each pair and zero on the second, keeping repeated replies consistent. Until all four coordinates have been queried, the replies admit both an accepted and a rejected completion. Reading all four coordinates attains the lower bound.

## References

- Truth anchor: `D5/S3/Observer/Budget/HussainMembershipDepth.claim`
- Truth anchor: `D5/S3/Observer/Budget/HussainMembershipDepth.result`
- Dependency: [D5/S3/Observer/Budget/HussainRecognitionDepth](HussainRecognitionDepth.md)
