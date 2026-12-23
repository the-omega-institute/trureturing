# Universal realization of Buchweitz sets

## Abstract

Every finite Buchweitz set of indices at least two is realized at depth two with unbounded conductor.

Eliahou, García-García, Marín-Aragón and Vigneron-Tenorio, Question 4.3. “In sharp contrast with the above questions, let T ⊂ 2 + N be any finite subset. Does there exist a finite subset A ⊂ N, or more specifically a gapset, such that B(A) = T?” [Original question, p. 12](https://arxiv.org/pdf/2011.09187v2#page=12)

**Theorem 1.1 (Every finite target occurs with arbitrarily large conductor).**

$$\begin{aligned}&\forall T \subseteq \{x \in \mathbb{N} \mid 2 \le x\} (finite), \forall B \in \mathbb{N},\\&\exists S \in \operatorname{AddSubmonoid}\left(\mathbb{N}\right), \exists G \in \operatorname{Finset}\left(\mathbb{N}\right), \exists m,c \in \mathbb{N},\\&\quad\operatorname{set}\left(G\right) = \mathbb{N}\setminus\operatorname{carrier}\left(S\right) \land \operatorname{IsLeast}\left(\{x \in \mathbb{N} \mid 0 < x \land x \in S\}, m\right)\\&\quad\land \operatorname{IsLeast}\left(\{x \in \mathbb{N} \mid \forall y \in \mathbb{N}, x \le y \implies y \in S\}, c\right) \land \left\lfloor\frac{c + m - 1}{m}\right\rfloor = 2 \land B < c \land \mathcal{B}\left(G\right) = T\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Buchweitz/Realization.exists_gapset_with_buchweitz_set` (`✓ std3`). ∎

*Resolves.* `Problems/eliahou-et-al-buchweitz-universal-realization` (proved) by `D5/S3/Arith/NumericalSemigroups/Buchweitz/Realization.exists_gapset_with_buchweitz_set`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"eliahou-et-al-buchweitz-universal-realization","declaration_gid":"D5/S3/Arith/NumericalSemigroups/Buchweitz/Realization.exists_gapset_with_buchweitz_set","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Shalom Eliahou, Juan Ignacio García-García, Daniel Marín-Aragón, and Alberto Vigneron-Tenorio (2023). *The Buchweitz Set of a Numerical Semigroup*. DOI: [10.1007/s00574-022-00322-8](https://doi.org/10.1007/s00574-022-00322-8). URL: <https://arxiv.org/abs/2011.09187v2>.

*Commentary.*

The number m is the least positive member of S, and c is the least natural number from which all numbers belong to S. The floor in the depth formula expresses natural division.

Choose the cutoff N as the maximum of 2 and the natural supremum of the finite target, so the empty target is allowed. Inverse finite differences give the cap counts. The separated fringe realizes the square profile H. With cutoff L in the fringe construction, reflection gives the actual n-fold sumset cardinality H(n)+n(c−2)+1−L at every n ≥ 1. At those same orders the signed excess agrees with the signed profile, which is nonpositive for every n > N. This gives equality of the positive support and T over all indices from two onward.

The finite complement makes S a numerical semigroup. The same G answers the finite-set part of Question 4.3. Unbounded least conductors give infinitely many distinct semigroups for each T.

## References

- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Realization.exists_gapset_with_buchweitz_set`
- Dependency: [D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer](GapsetTransfer.md)
- Dependency: [D5/S3/Arith/NumericalSemigroups/Buchweitz/Profile](Profile.md)
