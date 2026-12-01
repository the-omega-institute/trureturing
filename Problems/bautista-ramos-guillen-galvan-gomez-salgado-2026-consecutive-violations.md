---
slug: bautista-ramos-guillen-galvan-gomez-salgado-2026-consecutive-violations
bibkey: bautistaramos2026linear
doi: 10.1007/s00373-026-03054-4
url: https://arxiv.org/abs/2603.14204v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.exists_tree_consecutive_violations
---

# Arbitrarily long blocks of log-concavity violations in trees

## Problem

Bautista-Ramos, Guillén-Galván and Gómez-Salgado write in the introduction to *Linear recurrences for non-log-concave independence polynomials of trees*:

> Our methods suggest that arbitrarily many consecutive violations are possible.

For every positive integer $K$, is there a finite simple tree $G$ with $K$ consecutive interior indices at which its independence polynomial fails log-concavity? Write $a_i$ for the number of independent vertex sets of size $i$, and $N$ for the independence number. The target is an index $b$ with $0<b$ and $b+K-1<N$ such that $a_i^2<a_{i-1}a_{i+1}$ for each $i=b,\ldots,b+K-1$. [Introduction, p. 1](https://arxiv.org/pdf/2603.14204v1#page=1) · [Preregistration #35404](https://github.com/the-omega-institute/trureturing/issues/35404)

## Motivation

The final paragraph of §4.4 exhibits five consecutive violations in the family with $k=3$, $\ell=7$, $n=10$ and $171\le m\le214$, at the original indices $33m-1$ through $33m+3$. The independence number is $33m+8$, so the corresponding reflected indices are 5 through 9. The question asks whether the length of such a block has any uniform bound over all finite trees. [§4.4, p. 12](https://arxiv.org/pdf/2603.14204v1#page=12)

## Gap

The published factorization gives access to individual coefficients. An arbitrary block requires one parameter choice that makes all its strict determinant inequalities hold simultaneously, with both neighbors of every index inside the polynomial's coefficient range.

## Route

Join hubs $v$ and $w$, attach $\ell$ disjoint two-edge arms to $w$, and join $v$ to the middle vertex of each of $m$ disjoint seven-vertex paths. This is the $k=2$, $n=1$ specialization of the published tree family. Reflection about $N=\ell+1+4m$ yields
$$
((1+x)^\ell+x(2+x)^\ell)(1+10x+15x^2+7x^3+x^4)^m
 + (2+x)^\ell(1+3x+x^2)^{2m}.
$$
The summands follow from whether the independent set contains $v$. [Definition 2.1 and Theorem 4.11(i)–(ii)](https://arxiv.org/pdf/2603.14204v1#page=10) · [Version of record, Theorem 5](https://doi.org/10.1007/s00373-026-03054-4)

At fixed reflected index $r$, the coefficient is a polynomial in $m$ with leading coefficient $(10^r+2^\ell 6^r)/r!$. At positive $r$, the coefficient of degree $2r$ in the determinant has the sign of $\frac{4r}{15}t-(1+t)^2$, where $t=2^\ell(3/5)^r$. Set $\ell=15\cdot5^K$ and choose the least $j$ with $(5/3)^j\ge 2^\ell$. The bracket is positive at every $j\le r<j+K$. Since these are finitely many polynomials with positive leading coefficients, every sufficiently large $m$ makes all the determinants positive. Taking $m\ge j+K$ also places the block in the interior. Reflection reverses the order and gives $b=N-(j+K-1)$.

## Falsifier

The construction requires a finite simple tree, the exact reflected coefficient count on the same graph, and strict positivity for one common $m$ at all $K$ indices. Failure of any of these conditions would invalidate the proposed witness for that $K$.

## Evidence

The frozen declaration `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.exists_tree_consecutive_violations` proves the stated quantifiers with `SimpleGraph.IsTree`, `indepSetFinset` and `indepNum`. The same module's `reflected_coefficients` connects the polynomial to the independent-set counts of the constructed graph. The Mathlib report lists `Classical.choice`, `Quot.sound` and `propext`.

The Reg report validates the bindings for `reflected_coefficients` and `exists_tree_consecutive_violations` at their `indepNum` occurrences, with unknown continuation. The compiled registration for `graph_isTree` is unresolved with diagnostic `IE-C050 source.unlinked_operand`. Six further declarations have missing owner-mirror bindings, enumerated in the preregistration issue. [Registration evidence and open gaps](https://github.com/the-omega-institute/trureturing/issues/35404#issue-body)

## Triage

### What the settlement shows

- **Proved.** The length of a strict violation block is unbounded over finite trees. The result is `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.exists_tree_consecutive_violations`.
- **Proved.** For each positive $K$, `D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationPolynomial.eventually_consecutive_violations` fixes one reflected starting index and one arm count and gives the entire strict block for all sufficiently large copy counts. The coefficient bridge transfers that block to the tree whenever the indices fit. The two exponential contributions to the coefficients remain in the range where their determinant has positive leading coefficient.
- **Open here.** The construction gives no optimal tree order or least copy count for a given $K$. The published finite examples and the more general factorization retain their original parameter ranges. [Theorem 4.11 and §4.4](https://arxiv.org/pdf/2603.14204v1#page=10)

## ASSUMED-UNVERIFIED

The preregistration records a bounded literature search. Global priority remains unverified. [Literature screen](https://github.com/the-omega-institute/trureturing/issues/35404#issue-body)
