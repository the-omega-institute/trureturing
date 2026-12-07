---
slug: lee-liu-2025-integer-two-domination-four-row
bibkey: leeliu2025integerdomination
doi: 10.48550/arXiv.2502.00134
url: https://arxiv.org/abs/2502.00134
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Domination/LeeLiuFourRowIntegerDomination.result
---

# Lee–Liu integer {2}-domination of four-row grids

## Problem

Jia-Ying Lee and Chia-An Liu, *The integer {2}-domination number of grids*,
arXiv:2502.00134v1, Conjecture 3.7, p. 18:

> If n ≥ 49, then γ{2}(G4,n) = 2n − ⌊(n − 9)/10⌋.

The problem was preregistered in [#17664](https://github.com/the-omega-institute/trureturing/issues/17664).

### Statement echo

| Source clause | Lean counterpart | Correspondence |
| --- | --- | --- |
| Four-row grid \(G_{4,n}=P_4\mathbin{\square}P_n\) | `grid 4 n` | Vertices are the pairs in `Fin 4 × Fin n`. |
| Integer \(\{2\}\)-dominating function | `IsTwoDominating 4 n f` | A natural value at most 2 is in \(\{0,1,2\}\). The vertex value and its open-neighbour sum give its closed-neighbourhood sum. |
| \(\gamma_{\{2\}}(G_{4,n})\) | `gamma2 4 n` | The natural-number infimum is taken over weights attained by feasible functions. The upper construction supplies an attained weight. |
| Every \(n\ge49\) | `(n : ℕ) (hn : 49 ≤ n)` | The quantifier has no upper cutoff. |
| \(2n-\lfloor(n-9)/10\rfloor\) | `2 * n - (n - 9) / 10` | Lean uses natural division. On the stated domain both subtractions agree with integer subtraction. |

For the definition in Section 1 that allows arbitrary nonnegative integer
values, truncating every value at 2 preserves each neighbourhood inequality
and can only decrease weight. This identifies the two optimization problems.

## Motivation

Theorem 3.6 gives the four-row values for \(1\le n\le100\). Its overlap with
Conjecture 3.7 is \(49\le n\le100\). The conjecture asserts one exact expression
across all ten residue classes and arbitrarily large widths.

## Gap

Local transfer rules compute finite-width minima. The conjecture requires a
lower bound and an attaining function uniformly at every width \(n\ge49\).

## Route

Write the padded columns as \(0,x_1,\ldots,x_n,0\). Each column has four
ternary digits. After reading \(b\) with preceding column \(a\), its remaining
demand is the rowwise positive deficit after counting \(a\) and the vertical
closed neighbourhood in \(b\). The next column \(c\) is legal when it covers
that demand. The pair consisting of \(b\) and the demand determines every
successor and whether the right boundary can be reached with a zero column.
The correspondence with the grid preserves total weight in both directions.

Set \(\delta(c)=10|c|-19\). The full reduced cost is \(10W-19n\).
The finite checker verifies nonnegative adjusted edge costs
\(\delta(c)+p(t)-p(s)\) and \(p(t)\le0\) at terminal states. Therefore any
terminal suffix from \(s\) has reduced cost at least \(p(s)\).
If the full reduced cost is at most 8, the checked first-column condition
gives an available budget between 0 and 4 and a positive rank at most 48.
Each legal step spends its adjusted cost and strictly decreases the positive
rank at the remaining budget. Thus a walk of full reduced cost at most 8
has width at most 48. At \(n\ge49\), every feasible weight satisfies
\(10W-19n\ge9\), giving the required lower bound by integer arithmetic.

For each width residue modulo 10, a checked prefix and suffix enclose a
closed ten-column walk of weight 19. For every width at least 49 in that
residue class, concatenating the appropriate number of copies preserves
legality and has the required weight. The upper and lower bounds identify
the minimum over the original dominating functions.

## Falsifier

A feasible function at some \(n\ge49\) with weight strictly below the claimed
value would disprove the lower bound. A width in that range where every
feasible function has larger weight would disprove attainment. The edge
and rank conditions and the splice conditions give finite tests of the
respective proof ingredients.

## Evidence

| Declaration | Role |
| --- | --- |
| `LeeLiuThreeRowIntegerDomination.column_reduction` | Converts closed-neighbourhood domination to padded-column inequalities at any row count. |
| `LeeLiuFourRowCertificate.rows_checked` | Checks the initial, terminal, edge and budget-rank conditions for all 81 choices of current column. |
| `LeeLiuFourRowCertificate.lower_word` | Derives the lower bound for any complete path of width at least 49. |
| `LeeLiuFourRowCertificate.upper_word` | Constructs a complete path of the claimed cost for each width in the same range. |
| `LeeLiuFourRowIntegerDomination.result` | Applies both bounds to the minimum defining `gamma2`. |

## Triage

The path-length invariant gives a width cutoff for a feasible path with
reduced cost at most 8. The closed walk supplies exact growth by 19 upon
adding ten columns in the range \(n\ge49\). The formula and growth statement
have the same four-row grid and domination predicate as Conjecture 3.7.

## ASSUMED-UNVERIFIED

The source quotation and the range of Theorem 3.6 follow the repository's
locator for arXiv v1. Literature completeness beyond that version is
unverified.
