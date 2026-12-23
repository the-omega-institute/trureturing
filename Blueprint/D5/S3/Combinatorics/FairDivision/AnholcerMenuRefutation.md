# Anholcer et al., Problem 7.4, first question

## Abstract

Two fixed six-turn words cannot guarantee EFX for four agents with positive Borda scores.

**Definition 1.1 (Positive Borda profiles).**

Lean statement: `D5/S3/Combinatorics/FairDivision/AnholcerMenuRefutation.Profile`

*Formalization.* `D5/S3/Combinatorics/FairDivision/AnholcerMenuRefutation.Profile` (`✓ std3`).

*Citation.* M. Anholcer, M. Bartkowiak, B. Bosek and J. Grytczuk (2026). *First in, last out: fair drafts along a line and in the long run*. DOI: [10.48550/arXiv.2612.02800](https://doi.org/10.48550/arXiv.2612.02800). URL: <https://arxiv.org/abs/2612.02800v1>.

*Commentary.*

Each of the four agents gives a permutation of all six goods, best first. The good at zero-based position r has score 6 minus r. This is equivalent to giving a bijection from the goods to the scores 1 through 6.

**Definition 1.2 (Sincere picking).**

Lean statement: `D5/S3/Combinatorics/FairDivision/AnholcerMenuRefutation.draft`

*Formalization.* `D5/S3/Combinatorics/FairDivision/AnholcerMenuRefutation.draft` (`✓ std3`).

*Citation.* M. Anholcer, M. Bartkowiak, B. Bosek and J. Grytczuk (2026). *First in, last out: fair drafts along a line and in the long run*. DOI: [10.48550/arXiv.2612.02800](https://doi.org/10.48550/arXiv.2612.02800). URL: <https://arxiv.org/abs/2612.02800v1>.

*Commentary.*

Given a list of called agents and a list of remaining goods, the draft records the current agent and a good of greatest score to her, removes that good, and recurs. It stops once the word or the remaining goods are exhausted. In the question the run starts with all six distinct goods, and every word has six turns.

**Definition 1.3 (Envy-free up to any good).**

Lean statement: `D5/S3/Combinatorics/FairDivision/AnholcerMenuRefutation.EFX`

*Formalization.* `D5/S3/Combinatorics/FairDivision/AnholcerMenuRefutation.EFX` (`✓ std3`).

*Citation.* M. Anholcer, M. Bartkowiak, B. Bosek and J. Grytczuk (2026). *First in, last out: fair drafts along a line and in the long run*. DOI: [10.48550/arXiv.2612.02800](https://doi.org/10.48550/arXiv.2612.02800). URL: <https://arxiv.org/abs/2612.02800v1>.

*Commentary.*

For every ordered pair of distinct agents and each good in the target bundle, the observer values her own bundle at least as much as the target bundle after deleting that good. Bundles collect the goods assigned in the draft and values add the observer's scores. A target with an empty bundle has no deletion to check.

**Definition 1.4 (Two fixed words suffice).**

Lean statement: `D5/S3/Combinatorics/FairDivision/AnholcerMenuRefutation.claim`

*Formalization.* `D5/S3/Combinatorics/FairDivision/AnholcerMenuRefutation.claim` (`✓ std3`).

*Citation.* M. Anholcer, M. Bartkowiak, B. Bosek and J. Grytczuk (2026). *First in, last out: fair drafts along a line and in the long run*. DOI: [10.48550/arXiv.2612.02800](https://doi.org/10.48550/arXiv.2612.02800). URL: <https://arxiv.org/abs/2612.02800v1>.

*Commentary.*

Problem 7.4 (Menus), p. 14 of arXiv:2612.02800v1, asks "Do two words suffice for K₄?" There exist two words, each a list of six labels from the four agents, such that for every positive Borda profile at least one of those words gives an EFX draft. A word may omit agents, and the two words may coincide.

**Theorem 1.5 (Every pair of words misses a profile).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/AnholcerMenuRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/anholcer-2026-problem-7-4-k4-menus` (refuted) by `D5/S3/Combinatorics/FairDivision/AnholcerMenuRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"anholcer-2026-problem-7-4-k4-menus","declaration_gid":"D5/S3/Combinatorics/FairDivision/AnholcerMenuRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* M. Anholcer, M. Bartkowiak, B. Bosek and J. Grytczuk (2026). *First in, last out: fair drafts along a line and in the long run*. DOI: [10.48550/arXiv.2612.02800](https://doi.org/10.48550/arXiv.2612.02800). URL: <https://arxiv.org/abs/2612.02800v1>.

*Commentary.*

On the unanimous profile at least one word in a covering pair must pass. The checker enumerates every six-letter word and verifies that all passing words are agent relabelings of 123344, 123434, or 123443. Each of the five certificate profiles found in the preregistered probe (#39114) defeats all three displayed words. For each of the 4096 possible second words, at least one of those five profiles also defeats it. Renaming agents in both words and the selected profile preserves the assignments of goods and all EFX comparisons.

## References

- Truth anchor: `D5/S3/Combinatorics/FairDivision/AnholcerMenuRefutation.EFX`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/AnholcerMenuRefutation.Profile`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/AnholcerMenuRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/AnholcerMenuRefutation.draft`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/AnholcerMenuRefutation.result`
