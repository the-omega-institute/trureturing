# Parity limits for all-odd randomized subtraction games

## Abstract

Every finite all-odd subtraction set with gcd one has exact parity limits.

**Definition 1.1 (Signed prefix mean).**

$$\forall S \in \operatorname{Finset}\left(\mathbb{N}\right),\; \operatorname{signedPrefixMean}\left(S\right) = \frac{\sum_{s \in S} (\sum_{r \in \operatorname{Finset}.\operatorname{range}\left(s\right)} (\operatorname{b}\left(S, r\right)))}{\sum_{s \in S} ((s:\mathbb{R}))}$$

*Formalization.* `D5/S3/Combinatorics/Games/CapitelliSommaParityLimits.signedPrefixMean` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Nicolás Capitelli, Francisco Somma (2024). *On sequences arising from randomizing subtraction games*. DOI: [10.48550/arXiv.2405.19593](https://doi.org/10.48550/arXiv.2405.19593). URL: <https://arxiv.org/abs/2405.19593v1>.

*Commentary.*

For each subtraction s, sum the signed transformed probabilities over the prefix r < s, then divide the total by the sum of the move sizes. The transformed value is (-1)^r (1 - 2 winProb S r). This is the real-valued limit parameter.

**Definition 1.2 (Rational signed prefix mean).**

$$\forall S \in \operatorname{Finset}\left(\mathbb{N}\right),\; \operatorname{signedPrefixMeanRat}\left(S\right) = \frac{\sum_{s \in S} (\sum_{r \in \operatorname{Finset}.\operatorname{range}\left(s\right)} (\operatorname{signedWinProbRat}\left(S, r\right)))}{\sum_{s \in S} ((s:\mathbb{Q}))}$$

*Formalization.* `D5/S3/Combinatorics/Games/CapitelliSommaParityLimits.signedPrefixMeanRat` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Nicolás Capitelli, Francisco Somma (2024). *On sequences arising from randomizing subtraction games*. DOI: [10.48550/arXiv.2405.19593](https://doi.org/10.48550/arXiv.2405.19593). URL: <https://arxiv.org/abs/2405.19593v1>.

*Commentary.*

The rational sequence signedWinProbRat S n equals (-1)^n at a terminal position. Elsewhere it is the uniform average of its values at the legal predecessors. For all-odd S, casting the rational mean to the reals gives the real prefix mean.

**Theorem 1.3 (Exact even and odd limits).**

$$\forall S \in \operatorname{Finset}\left(\mathbb{N}\right),\; (\forall s \in \mathbb{N},\; (s \in S) \Rightarrow (\operatorname{Odd}\left(s\right))) \Rightarrow ((\operatorname{Finset}.\operatorname{gcd}\left(S, \operatorname{id}\right) = 1) \Rightarrow (((\operatorname{Filter}.\operatorname{Tendsto}\left((\lambda (n:\mathbb{N})\mapsto\operatorname{winProb}\left(S, 2 \cdot n\right)), \operatorname{Filter}.\operatorname{atTop}, \operatorname{nhds}\left(\frac{1 - \operatorname{signedPrefixMean}\left(S\right)}{2}\right)\right)) \land (\operatorname{Filter}.\operatorname{Tendsto}\left((\lambda (n:\mathbb{N})\mapsto\operatorname{winProb}\left(S, 2 \cdot n + 1\right)), \operatorname{Filter}.\operatorname{atTop}, \operatorname{nhds}\left(\frac{1 + \operatorname{signedPrefixMean}\left(S\right)}{2}\right)\right))) \land ((\operatorname{signedPrefixMeanRat}\left(S\right):\mathbb{R}) = \operatorname{signedPrefixMean}\left(S\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Games/CapitelliSommaParityLimits.parityLimits_and_rational_prefix` (`✓ std3`). ∎

*Resolves.* `Problems/capitelli-somma-2024-parity-limits` (proved) by `D5/S3/Combinatorics/Games/CapitelliSommaParityLimits.parityLimits_and_rational_prefix`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"capitelli-somma-2024-parity-limits","declaration_gid":"D5/S3/Combinatorics/Games/CapitelliSommaParityLimits.parityLimits_and_rational_prefix","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Nicolás Capitelli, Francisco Somma (2024). *On sequences arising from randomizing subtraction games*. DOI: [10.48550/arXiv.2405.19593](https://doi.org/10.48550/arXiv.2405.19593). URL: <https://arxiv.org/abs/2405.19593v1>.

*Commentary.*

Section 3, p. 7, leaves the exact even and odd limits open for general all-odd sets. For two moves, Theorem 2.5 already claims exact limits using Equation (13). Section 4.1, p. 9, suggests finding those limits for particular sets and all three-move sets. Odd natural-number moves are positive, and gcd one forces S to be nonempty because the empty set has gcd zero. For the signed values b_n = (-1)^n (1 - 2 a_n), uniform averaging over legal predecessors conserves the window that sums f(max(N-s, 0) + r) with f = b, for s in S and 0 <= r < s. The window for b squared drops by a sum of squares, so b_(n+s) - b_n tends to zero for each s in S. Vanishing lags are closed under addition, and gcd one supplies consecutive lengths in the additive closure of S. Subtracting the shorter lag evaluated at n + 1 from the longer lag evaluated at n gives lag one. Repeated addition gives every fixed lag. Conservation identifies the signed limit with the initial window divided by the sum of move sizes. At even indices the sign gives (1 - L)/2 and at odd indices it gives (1 + L)/2, where L is the real signed prefix mean. The singleton gcd-one set is {1}, with parity limits 0 and 1.

## References

- Truth anchor: `D5/S3/Combinatorics/Games/CapitelliSommaParityLimits.parityLimits_and_rational_prefix`
- Truth anchor: `D5/S3/Combinatorics/Games/CapitelliSommaParityLimits.signedPrefixMean`
- Truth anchor: `D5/S3/Combinatorics/Games/CapitelliSommaParityLimits.signedPrefixMeanRat`
- Dependency: [D5/S3/Combinatorics/Games/CapitelliSommaAllOddNonconvergence](CapitelliSommaAllOddNonconvergence.md)
