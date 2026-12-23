# Anholcer et al., Problem 7.4, second question

## Abstract

Every fixed thirteen-turn word on the five-cycle fails EFX for some positive Borda profile.

**Definition 1.1 (A universal thirteen-turn word on the five-cycle).**

$$\exists w \in \operatorname{Fin}\left(13\right) \to \operatorname{Fin}\left(5\right),\; \forall p \in \operatorname{Fin}\left(5\right) \to \operatorname{Perm}\left(\operatorname{Fin}\left(13\right)\right),\; \exists q \in \operatorname{Perm}\left(\operatorname{Fin}\left(13\right)\right),\; \operatorname{Sincere}\left(w, p, q\right) \land \operatorname{EFX}\left(C_{5}, w, p, q\right)$$

*Formalization.* `D5/S3/Combinatorics/FairDivision/AnholcerC5Refutation.claim` (`✓ std3`).

*Citation.* M. Anholcer, M. Bartkowiak, B. Bosek and J. Grytczuk (2026). *First in, last out: fair drafts along a line and in the long run*. DOI: [10.48550/arXiv.2612.02800](https://doi.org/10.48550/arXiv.2612.02800). URL: <https://arxiv.org/abs/2612.02800v1>.

*Commentary.*

Problem 7.4 (Menus), printed page 14, asks “Is 13 ∈ σ(C₅)?” as its second question. A word assigns an agent to each of the thirteen turns and is fixed before the profile. A profile gives each of the five agents a permutation of the thirteen goods, with score 13 minus the zero-based rank. All agents may choose their rankings independently. The permutation q lists the goods in picking order. Sincere means that each picked good outranks all goods at later turns for the agent picking it. The sincere run is unique. C₅ is the cycle on labels zero through four, including the closing edge. EFX requires, in both directions along every edge and for each good in the target bundle, that the observer's own bundle have at least the additive score of the target bundle after deleting that good. An empty target has no deletion.

**Theorem 1.2 (No universal thirteen-turn word on the five-cycle).**

$$\neg (\exists w \in \operatorname{Fin}\left(13\right) \to \operatorname{Fin}\left(5\right),\; \forall p \in \operatorname{Fin}\left(5\right) \to \operatorname{Perm}\left(\operatorname{Fin}\left(13\right)\right),\; \exists q \in \operatorname{Perm}\left(\operatorname{Fin}\left(13\right)\right),\; \operatorname{Sincere}\left(w, p, q\right) \land \operatorname{EFX}\left(C_{5}, w, p, q\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/AnholcerC5Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/anholcer-2026-problem-7-4-c5-universality` (proved) by `D5/S3/Combinatorics/FairDivision/AnholcerC5Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"anholcer-2026-problem-7-4-c5-universality","declaration_gid":"D5/S3/Combinatorics/FairDivision/AnholcerC5Refutation.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* M. Anholcer, M. Bartkowiak, B. Bosek and J. Grytczuk (2026). *First in, last out: fair drafts along a line and in the long run*. DOI: [10.48550/arXiv.2612.02800](https://doi.org/10.48550/arXiv.2612.02800). URL: <https://arxiv.org/abs/2612.02800v1>.

*Acknowledgement.* M. Anholcer, M. Bartkowiak, B. Bosek and J. Grytczuk (2026). *How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile*. DOI: [10.48550/arXiv.2611.41596](https://doi.org/10.48550/arXiv.2611.41596). URL: <https://arxiv.org/abs/2611.41596v1>.

*Commentary.*

This is the negative answer to the second question of Problem 7.4. Use the companion paper's top-block rankings to force any proposed universal word to give two agents two picks each and three agents three picks each. On an edge between two three-pick agents, both must take their second turn by turn eight. Each two-pick neighbor of such an endpoint must also finish by turn eight. When the two two-pick agents are adjacent, all five agents would need two turns in those eight positions. When those agents are separated, four agents fill the first eight turns. The remaining agent has three late picks totaling at most 12 under a ranking that gives a retained good of a neighboring agent score 13. This violates EFX. The published five-rotation menu allows a choice of word after the profile and supplies the upper bound of five on menu size.

## References

- Truth anchor: `D5/S3/Combinatorics/FairDivision/AnholcerC5Refutation.claim`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/AnholcerC5Refutation.result`
