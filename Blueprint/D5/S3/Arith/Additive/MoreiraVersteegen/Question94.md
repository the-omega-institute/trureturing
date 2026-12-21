# Moreira–Versteegen Question 9.4

## Abstract

Every set of ordinary density one contains a full sumset with an infinite first summand and a density-one second summand.

**Theorem 1.1 (Full sumsets in sets of ordinary density one).**

$$\forall A \in \operatorname{Set}\left(\mathbb{N}\right),\; \operatorname{lim}_{N \in \mathbb{N}, N\to\infty} \frac{\operatorname{card}\left(\operatorname{inter}\left(A, \operatorname{Icc}\left(1, N\right)\right)\right)}{N} = 1 \Rightarrow (\exists B \in \operatorname{Set}\left(\mathbb{N}\right),\; \exists C \in \operatorname{Set}\left(\mathbb{N}\right),\; B \subseteq \operatorname{Ici}\left(1\right) \land \left(C \subseteq \operatorname{Ici}\left(1\right) \land \left(\operatorname{Infinite}\left(B\right) \land \left(B + C \subseteq A \land \operatorname{lim}_{N \in \mathbb{N}, N\to\infty} \frac{\operatorname{card}\left(\operatorname{inter}\left(C, \operatorname{Icc}\left(1, N\right)\right)\right)}{N} = 1\right)\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/MoreiraVersteegen/Question94.ordinary_density_one_sumset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Joel Moreira and Leo Versteegen (2026). *Growth rates for infinite sumsets in sets with positive density*. DOI: [10.48550/arXiv.2612.30790](https://doi.org/10.48550/arXiv.2612.30790). URL: <https://arxiv.org/abs/2612.30790v1>.

*Commentary.*

The ambient type is Set ℕ. The prefix proportion counts members in the closed interval from 1 through N and divides by N in the reals. A may contain zero. The theorem produces sets B and C of positive integers with B infinite and C of ordinary density one.

The prefix miss count F(t) for A is o(t). For each i starting at zero, choose a positive shift b(i) beyond the previous shift by maximizing F(t)−2^(−i−1)t on that tail. Every prefix shifted by b(i) then misses A in at most a 2^(−i−1) proportion of positions. Put in C each positive c for which b(i)+c belongs to A for every i. A finite collection of shifts has vanishing combined miss proportion. The rest contribute at most the corresponding geometric tail, so C has ordinary density one. The increasing shifts form an infinite B and every sum in B+C belongs to A.

**Theorem 1.2 (Refutation of the full and restricted variants).**

$$\neg ((\forall H \in \mathbb{N}^{+} \to \mathbb{N}^{+},\; \operatorname{lim}_{N \in \mathbb{N}^{+}, N\to\infty} H\left(N\right) = \infty \Rightarrow (\exists A \in \operatorname{Set}\left(\mathbb{N}\right),\; A \subseteq \operatorname{Ici}\left(1\right) \land \left(\operatorname{liminf}_{N \in \mathbb{N}^{+}, N\to\infty} \operatorname{inf}_{M \in \mathbb{N}^{+}} \frac{\operatorname{card}\left(\operatorname{inter}\left(A, \operatorname{Icc}\left(M + 1, M + N\right)\right)\right)}{N} = 1 \land (\forall B \in \operatorname{Set}\left(\mathbb{N}\right),\; \forall C \in \operatorname{Set}\left(\mathbb{N}\right),\; (B \subseteq \operatorname{Ici}\left(1\right) \land \left(C \subseteq \operatorname{Ici}\left(1\right) \land \left(\operatorname{Infinite}\left(B\right) \land B + C \subseteq A\right)\right)) \Rightarrow (\forall epsilon \in \mathbb{R},\; 0 < epsilon \Rightarrow (\forall K \in \mathbb{N}^{+},\; \exists N \in \mathbb{N}^{+},\; K \le N \land \frac{\operatorname{card}\left(\operatorname{inter}\left(C, \operatorname{Icc}\left(1, N\right)\right)\right)}{H\left(N\right)} < epsilon)))\right))) \lor (\forall H \in \mathbb{N}^{+} \to \mathbb{N}^{+},\; \operatorname{lim}_{N \in \mathbb{N}^{+}, N\to\infty} H\left(N\right) = \infty \Rightarrow (\exists A \in \operatorname{Set}\left(\mathbb{N}\right),\; A \subseteq \operatorname{Ici}\left(1\right) \land \left(\operatorname{liminf}_{N \in \mathbb{N}^{+}, N\to\infty} \operatorname{inf}_{M \in \mathbb{N}^{+}} \frac{\operatorname{card}\left(\operatorname{inter}\left(A, \operatorname{Icc}\left(M + 1, M + N\right)\right)\right)}{N} = 1 \land (\forall B \in \operatorname{Set}\left(\mathbb{N}\right),\; \forall C \in \operatorname{Set}\left(\mathbb{N}\right),\; (B \subseteq \operatorname{Ici}\left(1\right) \land \left(C \subseteq \operatorname{Ici}\left(1\right) \land \left(\operatorname{Infinite}\left(B\right) \land \{x \in \mathbb{N} \mid \exists b \in \mathbb{N},\; \exists c \in \mathbb{N},\; b \in B \land \left(c \in C \land \left(b < c \land b + c = x\right)\right)\} \subseteq A\right)\right)) \Rightarrow (\forall epsilon \in \mathbb{R},\; 0 < epsilon \Rightarrow (\forall K \in \mathbb{N}^{+},\; \exists N \in \mathbb{N}^{+},\; K \le N \land \frac{\operatorname{card}\left(\operatorname{inter}\left(C, \operatorname{Icc}\left(1, N\right)\right)\right)}{H\left(N\right)} < epsilon)))\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/MoreiraVersteegen/Question94.question_9_4` (`✓ std3`). ∎

*Resolves.* `Problems/moreira-versteegen-2026-question-9-4` (refuted) by `D5/S3/Arith/Additive/MoreiraVersteegen/Question94.question_9_4`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"moreira-versteegen-2026-question-9-4","declaration_gid":"D5/S3/Arith/Additive/MoreiraVersteegen/Question94.question_9_4","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Joel Moreira and Leo Versteegen (2026). *Growth rates for infinite sumsets in sets with positive density*. DOI: [10.48550/arXiv.2612.30790](https://doi.org/10.48550/arXiv.2612.30790). URL: <https://arxiv.org/abs/2612.30790v1>.

*Commentary.*

Each source variant quantifies over every divergent function H from positive naturals to positive naturals. It asks for a single A of lower Banach density one that works for every eligible pair B, C with B infinite. The full sumset contains all sums. The restricted sumset retains sums with b<c. The nonnegative quotient in Equation (2) has lower limit zero exactly when it is arbitrarily small at arbitrarily large positive indices.

The infima of the window proportions lie between zero and one, so the displayed lower-limit condition for A is equivalent to convergence of those infima to one. The window at offset one differs from the ordinary prefix by at most one in its count. It follows that A has ordinary density one.

Fix H(N)=N. For every candidate A the ordinary-density theorem supplies an infinite B and a C whose quotient tends to one. The restricted sumset lies in the full sumset, so the same witnesses contradict Equation (2) in both variants.

## References

- Truth anchor: `D5/S3/Arith/Additive/MoreiraVersteegen/Question94.ordinary_density_one_sumset`
- Truth anchor: `D5/S3/Arith/Additive/MoreiraVersteegen/Question94.question_9_4`
- Dependency: [D5/S3/Arith/Additive/MoreiraVersteegen/InfiniteAssembly](InfiniteAssembly.md)
