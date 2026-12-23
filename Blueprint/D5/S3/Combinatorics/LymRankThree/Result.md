# The limiting minimum at rank three

## Abstract

The minimum LYM weight for maximal antichains of rank at most three tends to one half.

**Definition 1.1 (The minimum on a finite ground set).**

Lean statement: `D5/S3/Combinatorics/LymRankThree/Result.minLymWeight`

*Formalization.* `D5/S3/Combinatorics/LymRankThree/Result.minLymWeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Paul Horn, Adam Paprzycki, and Sebastian L. Walsh (2026). *Maximal antichains of small LYM weight*. DOI: [10.48550/arXiv.2612.22488](https://doi.org/10.48550/arXiv.2612.22488). URL: <https://arxiv.org/abs/2612.22488v1>.

*Commentary.*

Take the minimum of the LYM weight over all maximal antichains of rank at most three. There are finitely many families and the family consisting of the empty set is admissible, so the minimum exists and is attained.

**Theorem 1.2 (The rank-three minimum tends to one half).**

$$\operatorname{Tendsto} (\lambda N \mapsto \operatorname{minLymWeight}(\operatorname{Fin} N)) \operatorname{atTop} (\mathcal{N}(\frac{1}{2}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/LymRankThree/Result.tendsto_minLymWeight_fin` (`✓ std3`). ∎

*Resolves.* `Problems/horn-paprzycki-walsh-lym-rank-three` (proved) by `D5/S3/Combinatorics/LymRankThree/Result.tendsto_minLymWeight_fin`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"horn-paprzycki-walsh-lym-rank-three","declaration_gid":"D5/S3/Combinatorics/LymRankThree/Result.tendsto_minLymWeight_fin","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Paul Horn, Adam Paprzycki, and Sebastian L. Walsh (2026). *Maximal antichains of small LYM weight*. DOI: [10.48550/arXiv.2612.22488](https://doi.org/10.48550/arXiv.2612.22488). URL: <https://arxiv.org/abs/2612.22488v1>.

*Commentary.*

For ground set Fin N, the attained minimum converges to 1/2 as N tends to infinity. This resolves the K = 3 subproblem of Horn, Paprzycki and Walsh, §6, Question 3.

For N ≥ 3 the minimum lies between 1/2 − 1/N and 1/2 + 3/(N − 2). The uniform lower bound covers families that contain one or more singleton members. For the upper bound, relabel the balanced construction with n = N − 1 to Fin N. Both errors tend to zero.

## References

- Truth anchor: `D5/S3/Combinatorics/LymRankThree/Result.minLymWeight`
- Truth anchor: `D5/S3/Combinatorics/LymRankThree/Result.tendsto_minLymWeight_fin`
- Dependency: [D5/S3/Combinatorics/LymRankThree/Construction](Construction.md)
- Dependency: [D5/S3/Combinatorics/LymRankThree/LowerBound](LowerBound.md)
