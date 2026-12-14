---
slug: wu-hou-dong-2026-pmms-surplus-six-linear-weights
bibkey: wuhoudong2026pmms
doi: 10.48550/arXiv.2612.14349
url: https://arxiv.org/abs/2612.14349v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/FairDivision/PMMSSurplusSix.surplus_six_family
---

# Wu–Hou–Dong’s exact surplus-six linear-weight branch

## Problem

The fourth item of §6 opens with the distinct full-rank strict ranking condition and asks, in its last branch, for “an explicit O(m)-weight surplus-6 family attaining at most 78/79 for all n ≥ 3, including n = 4, 5.” For every integer n ≥ 3, the profile must have exactly n agents and m = n+6 indivisible goods, with strictly positive integer additive weights. Each row gives a strict order on all goods. Every pair of rows must give distinct orders, and the weight matrix must have row rank n over the reals. [Pinned source, PDF pp. 7–8](https://arxiv.org/pdf/2612.14349v1#page=7) · [Library note](../Library/Resource/wuhoudong2026pmms.md)

## Motivation

Theorem 5 gives distinct strict rankings and full real row rank with a PMMS upper bound of C(L,r), which equals 490/491 at zero padding (r = 0) and is larger for positive padding (r > 0). Corollary 2 gives separate 78/79 witnesses from cloning. The branch asks for one explicit family combining the stricter endpoint with the ranking, rank and linear-weight requirements at every size. The first branch of the same fourth question concerns broader padding regimes with bounded m/n and r growing faster than the square root of m. [Theorem 5 and §6](https://arxiv.org/pdf/2612.14349v1#page=6) · [Preregistration #44059](https://github.com/the-omega-institute/trureturing/issues/44059)

## Gap

One nine-good obstruction does not supply distinct rankings or full row rank after cloning. Perturbing clones needs a proof that the new profile still keeps the exact endpoint. Wu, Hou and Dong record the historical 78/79 core from Gölz’s §3. Its last two rows are inherited here. The two choices of first row, their checked cuts, and the reduction of a hypothetical allocation with no obstructing cut to one of those cores supply the exact certificate for the displayed family. The scope of the historical attribution is the matrix and example. Gölz’s v1 PDF links the original checker. The coordinator inspected the pinned raw revision and verified that the last two rows of its final approximation instance exactly match the overlay’s `rowA` and `rowB`, respectively. [Gölz, §3](https://arxiv.org/abs/2609.08954v1) · [Wu–Hou–Dong, Appendix B.1](https://arxiv.org/pdf/2612.14349v1#page=10) · [Original checker, pinned gist revision](https://gist.github.com/pgoelz/e213cebb5ff6ee7ee00acd802246f88a/567b875afb4d43ae54f995c4bfc75d6d8ef32c68)

## Route

Put k = n−3 and L = k+1. Use players D, A, B, C₀ through Cₖ₋₁, with nine old goods and k special goods dⱼ. Scale every old row by L. The unscaled rows are

| Player | Goods 0 through 8 |
| --- | --- |
| D | 3, 9, 8, 13, 18, 34, 36, 44, 55 |
| A | 10, 2, 15, 6, 8, 22, 31, 30, 32 |
| B | 14, 2, 22, 13, 15, 27, 42, 38, 48 |
| Cᵢ | 2, 3, 5, 6, 9, 16, 18, 20, 26 |

A and B value dⱼ at j+1. Its value to D is 224L+j. Its value to Cᵢ is 224L+j plus L when i=j.

For the upper bound, every complete allocation must have an obstructing cut of some pair’s pooled bundles with positive side values ℓ and r and 79u ≤ 78 min(ℓ,r), where u is the observer’s own value. Among the k+1 players of type C or D, choose one with no special. A holder of two specials gives that observer a split with both sides worth at least 224L. For a mixed holder, the observer splits off the special, leaving her own bundle and an old good of the mixed holder on the other side. In the C row the old total is 105L and the old good contributes at least 2L. In the D row the corresponding bounds are 220L and 3L. The special alone is worth at least 224L, so the cut minimum is at least the observer’s own value plus the value of that old good. The resulting upper ratios are at most 103/105 and 217/220, both below 78/79. If all specials are singletons, an A or B holder values her special below L and can obtain a cut worth at least 2L on each side by separating two old goods in one of the three remaining bundles. Under the assumption that the allocation has no obstructing cut, the nine old goods are allocated among (C,A,B) or (D,A,B). Their upper certificates cover all 3⁹ labelled allocations per core. Their cut inequalities scale by L and supply an obstructing cut, contradicting the assumption.

For attainment, give the masks (266,192,53) to D,A,B and dᵢ to Cᵢ. For ordered pairs of old players the corresponding six comparisons of the D core scale by L. For an old observer against a special singleton, the side without that special has value at most the observer’s own value. For a C observer against an old bundle, that side is worth at most 220L while her own special is worth at least 224L. For two C players, each values her own special more highly than the other. These cases give every ordered pair a score at least 78/79. The universal upper bound then gives equality on this allocation.

Within each row, the strict old values and the indexed special values are distinct in their respective ranges. The ranges are disjoint. Each pair involving D, A or B reverses a comparison on old goods. Two C players reverse the order of their own specials. In a real row dependence the first four old columns eliminate the D, A and B coefficients and the sum of the C coefficients. Each special column then eliminates the corresponding C coefficient. The maximum is 55 at n=3, attained at D’s old good 8. For n≥4 it is 226(n−2)−2 at the last C player’s own special.

## Falsifier

A score above 78/79 for any complete owner map of the displayed family would falsify its upper bound. A positive-benchmark comparison below 78/79 on the specified attaining map would falsify attainment. A row tie, two identical rankings, a nonzero real row relation, or an entry violating the stated maximum would falsify the corresponding structural claim.

## Evidence

The single endpoint selector is `D5/S3/Combinatorics/FairDivision/PMMSSurplusSix.surplus_six_family`. Its score uses actual maximum cut minima over both sides of the pool, ordered pairs, the cap at one and neutral zero benchmarks. The two upper-core branches use nine certificate trees per core, indexed by the owners of goods 8 and 6. The C and D certificates have 417 and 425 witness leaves respectively. Coverage follows from the three owner choices at every split and the checked worst-completion margin and positivity at each leaf. These support declarations belong to the endpoint’s proof closure.

The mirrored Reg declaration selects the allocation-score observation in the universal upper bound and preserves the full result statement, including the fixed attaining map. Compiled-artifact assessment returned `declared_validated`. The continuation records an unknown residual.

## Triage

### Proved by the endpoint

The family has exact optimum 78/79 and the same construction supplies all structural properties. The n=3 case has no specials and uses D,A,B. At n=4 and n=5 there are one and two specials. Both sizes are included by the arbitrary-k proof, as are all n≥6. The linear weight bound uses m=n+6 and the explicit maximum. Since m distinct positive integers have maximum at least m, the construction has the required linear order of growth.

### Other source branches

The endpoint concerns the surplus-six branch. The broader O(m)-weight question with bounded m/n and r growing faster than the square root of m remains unresolved here. So do the additive nonexistence threshold at smaller surpluses, the class-wide optimal approximation factor, and exact attainment after adding padding goods. The historical 78/79 optimum and the separate Corollary 2 witness optima are literature results. [Section 6](https://arxiv.org/pdf/2612.14349v1#page=7)

## ASSUMED-UNVERIFIED

Checks of Wu–Hou–Dong’s author-posted v1 and the project’s Problems catalog, issues and pull requests found no previous solution to the surplus-six linear-weight branch. Independent priority beyond those sources remains unverified. [Wu–Hou–Dong v1, §6](https://arxiv.org/pdf/2612.14349v1#page=7)
