---
slug: sills-cycle-length-expectation
bibkey: sills2019integerpartitions
doi: 10.48550/arXiv.1912.05306
url: https://arxiv.org/html/1912.05306v2#S4.E4
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Permutation/SillsCycleLengthExpectation.ranked_cycle_length_expectation
---

# Sills’s binomial expansion for ranked cycle lengths

## Problem

Equation (4.4) asks whether for each integer $j\ge1$ there are positive
integers $a_2,\ldots,a_{2j}$, shared by every $n\ge2j+1$, such that

$$
n!\,\mathbb E[X^{(n)}_{n-j}]=1+\sum_{i=2}^{2j}a_i\binom ni.
$$

The specified coefficients are $a_{2j}=(2j-1)!!$, and, for $j\ge2$,
$a_{2j-1}=(2j+1)!!/3-(2j-1)!!$. The low coefficients are $a_2=1$,
$a_3=2$ for $j\ge2$, and $a_4=9$ for $j\ge3$.
[arXiv:1912.05306v2, Equation (4.4)](https://arxiv.org/html/1912.05306v2#S4.E4) · [Literature note](../Library/PermutationPatterns/sills2019integerpartitions.md) · [#37252](https://github.com/the-omega-institute/trureturing/issues/37252)

### Statement echo

| Source clause | Lean interpretation |
| --- | --- |
| A partition drawn from the cycle type of an equally likely permutation | A permutation of `Fin n` has probability $1/n!$. `uniformExpectation` sums the observed statistic and divides by the cardinality of this symmetric group in $\mathbb Q$. |
| The $(n-j)$th entry of the partition vector | `cycleLength σ (n - j)` uses all cycles, including fixed points. It sorts the lengths in decreasing order and pads to length $n$ with zeros. The rank is one-based. |
| Fixed $j\ge1$ and all $n\ge2j+1$ | The witness `a : ℕ → ℕ` is chosen after $j$ and before the universal quantifier for $n$. It equals `supportCoefficient j`. |
| Inclusive range and positive coefficients | The sum ranges over `Finset.Icc 2 (2 * j)`. Every coefficient there is strictly positive. The constant term is one. |
| Two highest and three low coefficients | The theorem gives the displayed double-factorial values, with the second-highest formula guarded by $j\ge2$. The three low values have the respective guards $j\ge1$, $j\ge2$, and $j\ge3$. The division by three is exact because $(2j+1)!!$ contains the factor three. |

## Motivation

The near-terminal cycle lengths tell when a permutation has almost as
many cycles as the identity. The binomial basis makes each coefficient a
count on one fixed set of moved labels.

## Gap

Equations (4.1)–(4.3) give the first three conjectural rows. Equation (4.4)
requires a count that applies at every deficit budget and explains the
edges and low indices of the coefficient array.

## Route

A rank $n-j$ past half the ambient size has only the values zero and one.
It equals one exactly when the permutation has cycle deficit at most
$j$. Each nontrivial cycle contributes its size minus one to the deficit,
so the moved support has at most $2j$ labels. For each support of size
$i$, restriction and extension by fixed points give a bijection with
the eligible derangements on $i$ labels. Thus the same coefficient is
used for all $\binom ni$ supports. The unique empty support contributes
one and a singleton support contributes zero.

Transpositions, with one three-cycle when $i$ is odd, give positive
coefficients throughout the interval. At sizes $2j$ and $2j-1$, the
cycle types must be all transpositions and one three-cycle with the rest
transpositions, respectively. At size $i>0$ and budget at least $i-1$,
every derangement qualifies. This gives the specified low coefficients.

## Falsifier

A discrepancy between the exact uniform sum and the stated expansion
for an admissible pair $(j,n)$ would refute the corresponding equality
for the fixed-support coefficients. The exact expansions over $2j+1$
distinct admissible sizes determine the coefficients uniquely because
the binomial polynomials have distinct degrees.

## Evidence

`ranked_cycle_length_expectation` proves the positive expansion and all specified coefficients
using support-fiber counting and Mathlib’s permutation cycle-type class
sizes. The support-fiber equivalence is used in the proof of the
expansion.
[Lean source](../D5/S3/Combinatorics/Permutation/SillsCycleLengthExpectation.lean)

## Triage

The theorem covers Equation (4.4), including its specializations
(4.1)–(4.3). At $j=2$, the index four coefficient is the top coefficient
$a_4=3$. At $j=3$, it is $9$ under the source’s explicit guard.

The monomial approximation printed just above (4.4) has a sign error.
The coefficient of $n^{2j-1}$ obtained by expanding the two highest
binomial terms is $-(2j+1)/(3\cdot2^j(j-1)!)$. At $j=1$ this is the
$-1/2$ in Equation (4.1).
[§4](https://arxiv.org/html/1912.05306v2#S4)

## ASSUMED-UNVERIFIED

The bounded duplicate search covered the versioned paper, the local
repository and its frozen index, and the pinned Mathlib and OmegaMath
source trees. The paper’s OEIS reference A322384 supplies the ambient
array of sums. Mathlib supplies cycle-type existence and cardinality,
and the repository has a derangement count for a single long cycle.
The searched sources yielded no duplicate of the positive binomial
expansion with the specified coefficients. Literature priority beyond
that scope remains open.
[§4](https://arxiv.org/html/1912.05306v2#S4) · [OEIS A322384](https://oeis.org/A322384)
