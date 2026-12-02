# A bad Bruhat interval with no slide between competing chains

## Abstract

The strong Bruhat interval [12435, 53142] is bad and contains no slide between competing chains.

**Definition 1.1 (Position transposition).**

$$\forall u : \operatorname{List}\left(\mathbb{N}\right), \forall p : \mathbb{N} \times \mathbb{N}, \operatorname{swap}\left(u, p\right) = \operatorname{set}\left(\operatorname{set}\left(u, \operatorname{fst}\left(p\right), \operatorname{getD}\left(u, \operatorname{snd}\left(p\right), 0\right)\right), \operatorname{snd}\left(p\right), \operatorname{getD}\left(u, \operatorname{fst}\left(p\right), 0\right)\right)$$

*Formalization.* `D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.swap` (`✓ std3`).

*Citation.* Shah, K. C. (2026). *A counterexample to the conjecture on single-chain Newton polytopes of Postnikov–Stanley polynomials*. DOI: [10.48550/arXiv.2611.37903](https://doi.org/10.48550/arXiv.2611.37903). URL: <https://arxiv.org/abs/2611.37903v1>.

*Commentary.*

A permutation is written in one-line notation. Values run from 1 to n, while positions and variable indices start at 0. The two assignments use the original entries of u.

**Definition 1.2 (Strong Bruhat cover).**

$$\forall u : \operatorname{List}\left(\mathbb{N}\right), \forall p : \mathbb{N} \times \mathbb{N}, (\operatorname{Cover}\left(u, p\right)) \Leftrightarrow ((\operatorname{fst}\left(p\right) < \operatorname{snd}\left(p\right)) \land ((\operatorname{snd}\left(p\right) < \operatorname{length}\left(u\right)) \land ((\operatorname{getD}\left(u, \operatorname{fst}\left(p\right), 0\right) < \operatorname{getD}\left(u, \operatorname{snd}\left(p\right), 0\right)) \land (\forall k : \mathbb{N}, (\operatorname{fst}\left(p\right) < k) \Rightarrow ((k < \operatorname{snd}\left(p\right)) \Rightarrow (\neg ((\operatorname{getD}\left(u, \operatorname{fst}\left(p\right), 0\right) < \operatorname{getD}\left(u, k, 0\right)) \land (\operatorname{getD}\left(u, k, 0\right) < \operatorname{getD}\left(u, \operatorname{snd}\left(p\right), 0\right)))))))))$$

*Formalization.* `D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.Cover` (`✓ std3`).

*Citation.* Shah, K. C. (2026). *A counterexample to the conjecture on single-chain Newton polytopes of Postnikov–Stanley polynomials*. DOI: [10.48550/arXiv.2611.37903](https://doi.org/10.48550/arXiv.2611.37903). URL: <https://arxiv.org/abs/2611.37903v1>.

*Commentary.*

Definition 1.1 exchanges increasing entries at a pair of valid positions when no intervening position carries a value strictly between those entries.

**Definition 1.3 (Saturated chains).**

$$\forall u : \operatorname{List}\left(\mathbb{N}\right), \forall w : \operatorname{List}\left(\mathbb{N}\right), ((\operatorname{Chain}\left(u, w, []\right)) \Leftrightarrow (u = w)) \land (\forall p : \mathbb{N} \times \mathbb{N}, \forall t : \operatorname{List}\left((\mathbb{N} \times \mathbb{N})\right), (\operatorname{Chain}\left(u, w, \operatorname{cons}\left(p, t\right)\right)) \Leftrightarrow ((\operatorname{Cover}\left(u, p\right)) \land (\operatorname{Chain}\left(\operatorname{swap}\left(u, p\right), w, t\right))))$$

*Formalization.* `D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.Chain` (`✓ std3`).

*Citation.* Shah, K. C. (2026). *A counterexample to the conjecture on single-chain Newton polytopes of Postnikov–Stanley polynomials*. DOI: [10.48550/arXiv.2611.37903](https://doi.org/10.48550/arXiv.2611.37903). URL: <https://arxiv.org/abs/2611.37903v1>.

*Commentary.*

The empty list stays at its start. A nonempty list is a chain exactly when its first pair gives a cover and the remaining list is a chain from the resulting permutation to the end.

**Definition 1.4 (Support of the chain product).**

$$\forall n : \mathbb{N}, \forall m : \operatorname{List}\left(\mathbb{N}\right), ((\operatorname{HasMonomial}\left(n, [], m\right)) \Leftrightarrow (m = \operatorname{replicate}\left(n - 1, 0\right))) \land (\forall p : \mathbb{N} \times \mathbb{N}, \forall t : \operatorname{List}\left((\mathbb{N} \times \mathbb{N})\right), (\operatorname{HasMonomial}\left(n, \operatorname{cons}\left(p, t\right), m\right)) \Leftrightarrow (\exists k : \mathbb{N}, (\operatorname{fst}\left(p\right) \le k) \land ((k < \operatorname{snd}\left(p\right)) \land (\exists e : \operatorname{List}\left(\mathbb{N}\right), (\operatorname{HasMonomial}\left(n, t, e\right)) \land (m = \operatorname{modify}\left(e, k, succ\right))))))$$

*Formalization.* `D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.HasMonomial` (`✓ std3`).

*Citation.* Shah, K. C. (2026). *A counterexample to the conjecture on single-chain Newton polytopes of Postnikov–Stanley polynomials*. DOI: [10.48550/arXiv.2611.37903](https://doi.org/10.48550/arXiv.2611.37903). URL: <https://arxiv.org/abs/2611.37903v1>.

*Commentary.*

The label of (a,b) is the sum of the variables with indices in [a,b). Expanding the product chooses one such variable at each step and increments its exponent. The empty product has the all-zero exponent vector. Positive coefficients ensure that each exponent vector obtained this way belongs to the support.

**Definition 1.5 (Bad pairs).**

$$\forall n : \mathbb{N}, \forall u : \operatorname{List}\left(\mathbb{N}\right), \forall w : \operatorname{List}\left(\mathbb{N}\right), (\operatorname{BadPair}\left(n, u, w\right)) \Leftrightarrow ((\exists c : \operatorname{List}\left((\mathbb{N} \times \mathbb{N})\right), \operatorname{Chain}\left(u, w, c\right)) \land (\neg (\exists c : \operatorname{List}\left((\mathbb{N} \times \mathbb{N})\right), (\operatorname{Chain}\left(u, w, c\right)) \land (\forall m : \operatorname{List}\left(\mathbb{N}\right), (\operatorname{HasMonomial}\left(n, c, m\right)) \Leftrightarrow (\exists d : \operatorname{List}\left((\mathbb{N} \times \mathbb{N})\right), (\operatorname{Chain}\left(u, w, d\right)) \land (\operatorname{HasMonomial}\left(n, d, m\right)))))))$$

*Formalization.* `D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.BadPair` (`✓ std3`).

*Citation.* Shah, K. C. (2026). *A counterexample to the conjecture on single-chain Newton polytopes of Postnikov–Stanley polynomials*. DOI: [10.48550/arXiv.2611.37903](https://doi.org/10.48550/arXiv.2611.37903). URL: <https://arxiv.org/abs/2611.37903v1>.

*Commentary.*

The endpoints must admit a saturated chain. The positive sum in Definition 1.2 has support equal to the union of the individual chain supports, since the factorial denominator is a positive scalar. A bad pair has no chain attaining that union.

**Definition 1.6 (Window counts).**

$$\forall c : \operatorname{List}\left((\mathbb{N} \times \mathbb{N})\right), \forall i : \mathbb{N}, \forall j : \mathbb{N}, \operatorname{windowCount}\left(c, i, j\right) = \operatorname{length}\left(\operatorname{filter}\left((\Lambda p : \mathbb{N} \times \mathbb{N}, (i \le \operatorname{fst}\left(p\right)) \land (\operatorname{snd}\left(p\right) \le j)), c\right)\right)$$

*Formalization.* `D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.windowCount` (`✓ std3`).

*Citation.* Shah, K. C. (2026). *A counterexample to the conjecture on single-chain Newton polytopes of Postnikov–Stanley polynomials*. DOI: [10.48550/arXiv.2611.37903](https://doi.org/10.48550/arXiv.2611.37903). URL: <https://arxiv.org/abs/2611.37903v1>.

*Commentary.*

The half-open window [i,j) represents all variables from i through j−1. The count is the number of steps whose entire label lies in that window, including repeated labels if they occur.

**Definition 1.7 (Order on window vectors).**

$$\forall n : \mathbb{N}, \forall c : \operatorname{List}\left((\mathbb{N} \times \mathbb{N})\right), \forall d : \operatorname{List}\left((\mathbb{N} \times \mathbb{N})\right), (\operatorname{WindowLE}\left(n, c, d\right)) \Leftrightarrow (\forall i : \mathbb{N}, \forall j : \mathbb{N}, (i < j) \Rightarrow ((j < n) \Rightarrow (\operatorname{windowCount}\left(c, i, j\right) \le \operatorname{windowCount}\left(d, i, j\right))))$$

*Formalization.* `D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.WindowLE` (`✓ std3`).

*Citation.* Shah, K. C. (2026). *A counterexample to the conjecture on single-chain Newton polytopes of Postnikov–Stanley polynomials*. DOI: [10.48550/arXiv.2611.37903](https://doi.org/10.48550/arXiv.2611.37903). URL: <https://arxiv.org/abs/2611.37903v1>.

*Commentary.*

The componentwise comparison runs over every nonempty contiguous window in the n−1 variables.

**Definition 1.8 (Competing chains).**

$$\forall n : \mathbb{N}, \forall u : \operatorname{List}\left(\mathbb{N}\right), \forall w : \operatorname{List}\left(\mathbb{N}\right), \forall c : \operatorname{List}\left((\mathbb{N} \times \mathbb{N})\right), (\operatorname{Competing}\left(n, u, w, c\right)) \Leftrightarrow ((\operatorname{Chain}\left(u, w, c\right)) \land (\forall d : \operatorname{List}\left((\mathbb{N} \times \mathbb{N})\right), (\operatorname{Chain}\left(u, w, d\right)) \Rightarrow ((\operatorname{WindowLE}\left(n, d, c\right)) \Rightarrow (\operatorname{WindowLE}\left(n, c, d\right)))))$$

*Formalization.* `D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.Competing` (`✓ std3`).

*Citation.* Shah, K. C. (2026). *A counterexample to the conjecture on single-chain Newton polytopes of Postnikov–Stanley polynomials*. DOI: [10.48550/arXiv.2611.37903](https://doi.org/10.48550/arXiv.2611.37903). URL: <https://arxiv.org/abs/2611.37903v1>.

*Commentary.*

Definition 1.7 takes minimal window vectors. A chain competes when every chain with a componentwise smaller or equal window vector also has a componentwise larger or equal vector. Distinct chains with the same minimal vector all compete.

**Definition 1.9 (Sliding the first value transposition).**

$$\forall u : \operatorname{List}\left(\mathbb{N}\right), \forall c : \operatorname{List}\left((\mathbb{N} \times \mathbb{N})\right), \forall d : \operatorname{List}\left((\mathbb{N} \times \mathbb{N})\right), (\operatorname{Slide}\left(u, c, d\right)) \Leftrightarrow ((c \ne d) \land (\exists p : \mathbb{N} \times \mathbb{N}, \exists t : \operatorname{List}\left((\mathbb{N} \times \mathbb{N})\right), \exists q : \mathbb{N} \times \mathbb{N}, (c = \operatorname{cons}\left(p, t\right)) \land ((d = \operatorname{append}\left(t, [q]\right)) \land ((\operatorname{getD}\left(u, \operatorname{fst}\left(p\right), 0\right), \operatorname{getD}\left(u, \operatorname{snd}\left(p\right), 0\right)) = (\operatorname{getD}\left(\operatorname{foldl}\left(swap, u, t\right), \operatorname{fst}\left(q\right), 0\right), \operatorname{getD}\left(\operatorname{foldl}\left(swap, u, t\right), \operatorname{snd}\left(q\right), 0\right))))))$$

*Formalization.* `D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.Slide` (`✓ std3`).

*Citation.* Shah, K. C. (2026). *A counterexample to the conjecture on single-chain Newton polytopes of Postnikov–Stanley polynomials*. DOI: [10.48550/arXiv.2611.37903](https://doi.org/10.48550/arXiv.2611.37903). URL: <https://arxiv.org/abs/2611.37903v1>.

*Commentary.*

The second chain keeps the remaining position pairs in order and appends a final position pair. The fold applies those remaining swaps to the common start. The first and relocated swaps exchange the same values. Both swaps are covers, so their value pairs are written in increasing order.

**Definition 1.10 (Shah's Open Problem 3).**

$$(claim) \Leftrightarrow (\forall n : \mathbb{N}, \forall u : \operatorname{List}\left(\mathbb{N}\right), \forall w : \operatorname{List}\left(\mathbb{N}\right), (\operatorname{Perm}\left(u, \operatorname{rangeFromOne}\left(n\right)\right)) \Rightarrow ((\operatorname{Perm}\left(w, \operatorname{rangeFromOne}\left(n\right)\right)) \Rightarrow ((\operatorname{BadPair}\left(n, u, w\right)) \Rightarrow (\exists c : \operatorname{List}\left((\mathbb{N} \times \mathbb{N})\right), \exists d : \operatorname{List}\left((\mathbb{N} \times \mathbb{N})\right), (\operatorname{Competing}\left(n, u, w, c\right)) \land ((\operatorname{Competing}\left(n, u, w, d\right)) \land (\operatorname{Slide}\left(u, c, d\right)))))))$$

*Formalization.* `D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.claim` (`✓ std3`).

*Citation.* Shah, K. C. (2026). *A counterexample to the conjecture on single-chain Newton polytopes of Postnikov–Stanley polynomials*. DOI: [10.48550/arXiv.2611.37903](https://doi.org/10.48550/arXiv.2611.37903). URL: <https://arxiv.org/abs/2611.37903v1>.

*Commentary.*

For every dimension and every bad pair of permutations, the question asks whether there are two competing chains related by the slide of Example 4.2. The permutation conditions compare each one-line list with the list of values from 1 through n.

**Theorem 1.11 (The interval [12435, 53142]).**

$$\neg (claim)$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/shah-2026-bruhat-slide` (refuted) by `D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"shah-2026-bruhat-slide","declaration_gid":"D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Shah, K. C. (2026). *A counterexample to the conjecture on single-chain Newton polytopes of Postnikov–Stanley polynomials*. DOI: [10.48550/arXiv.2611.37903](https://doi.org/10.48550/arXiv.2611.37903). URL: <https://arxiv.org/abs/2611.37903v1>.

*Commentary.*

In this interval in S₅, every saturated chain has six steps. The cover enumeration checks that every S₅ cover stays in S₅ and raises inversion rank by one. The endpoints have ranks 1 and 7. The monomials with exponent vectors (1,2,0,3) and (4,1,0,1) each occur in a chain support. No chain support contains both, so the pair is bad. Comparing the distinct window vectors identifies the competing chains. Their five-step tails are disjoint from their five-step prefixes, which excludes a slide for every choice of the final position pair.

## References

- Truth anchor: `D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.BadPair`
- Truth anchor: `D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.Chain`
- Truth anchor: `D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.Competing`
- Truth anchor: `D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.Cover`
- Truth anchor: `D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.HasMonomial`
- Truth anchor: `D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.Slide`
- Truth anchor: `D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.WindowLE`
- Truth anchor: `D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.claim`
- Truth anchor: `D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.result`
- Truth anchor: `D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.swap`
- Truth anchor: `D5/S0/Certificates/Combinatorics/ShahBruhatSlideRefutation.windowCount`
