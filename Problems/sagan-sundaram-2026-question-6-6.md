---
slug: sagan-sundaram-2026-question-6-6
bibkey: sagansundaram2026orderedsetpartitions
doi: 10.48550/arXiv.2506.23355
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Geometry/Permutohedra/OrderedPartitions
---

# Sagan–Sundaram’s Question 6.6

## Problem

“Is $\breve{\Omega}_n^{(d)}$ shellable?” For $d,n\ge1$,
$\breve{\Omega}_n^{(d)}$ consists of a fresh bottom and the ordered
partitions of $[n]$ whose nonempty blocks have size congruent to one
modulo $d$. The order is generated in the ambient ordered partition poset by
adjacent merges and then restricted to these partitions. In the
bounded case the paper takes chains of the proper part as faces and
includes the empty face. In the absence of a greatest element the reduced
complex retains every vertex above bottom. The full order complex
includes every native vertex. [Definition, p. 32](https://arxiv.org/pdf/2506.23355v3#page=32) ·
[Question 6.6, p. 40](https://arxiv.org/pdf/2506.23355v3#page=40) ·
[Order complex, p. 9](https://arxiv.org/pdf/2506.23355v3#page=9)

## Motivation

The paper's example at $d=2$, $n=7$ violates the priority condition
when the same lexicographic order is imposed at every upper interval.
Recursive atom ordering permits each interval to put its required
covers first. [Source example](https://arxiv.org/pdf/2506.23355v3#page=40) ·
[Recursive atom orderings](../Library/PermutationPatterns/wachs2006poset.md)

## Gap

The required order must satisfy both recursive priority and exchange
at every rooted interval. The exchange at bottom must work for
permutation atoms, while higher intervals must allow the promoted
covers to come first. At sizes without a greatest partition one
also needs shellability on precisely the native nonbottom vertices.

## Route

A cover above bottom merges $d+1$ consecutive blocks. Two cover
runs below a common native upper bound can be extended if they
overlap or applied independently if they are disjoint. In the
completed poset an artificial top covers both children when the
overlapping runs yield native maximal partitions. These common
covers ensure exchange for any chosen order in the higher
intervals, so those orders can satisfy recursive priority. At
bottom, swapping a suitable adjacent descent of the later
permutation gives an earlier permutation below a cover of the
later atom. This yields one coherent rooted cover order. The
lexicographic order of ascending cover paths then satisfies the
single-vertex facet exchange.

For $n=k+1$, the native rank of a partition with $s$ separators is
$1+\lfloor(k-s)/d\rfloor$. Delete the genuine top when $n\equiv1\bmod d$.
Otherwise use an artificial top in the proof and transfer the
shelling from its proper part back to the native vertices. Every
facet has $\lfloor k/d\rfloor$ vertices in the former case and
$1+\lfloor k/d\rfloor$ in the latter. The reduced rank is zero exactly when $n\le1$. At $n=1$ its sole facet is the empty face. The extension to $n=0$ takes the reduced complex to have the sole empty facet by convention. Restoring bottom and any distinct genuine top by coning preserves the facet exchange. The full native complex has $\lfloor(n-1)/d\rfloor+2$ vertices in each facet for $n\ge1$ and a single bottom vertex at $n=0$.

## Falsifier

Unequal sizes of maximal proper-part chains would refute the
purity conclusion. For shellability itself, a finite counterexample
would have no facet order satisfying the pairwise exchange test.
Failure for a particular lexicographic order of the facets or for
a particular choice of recursive atom orders is insufficient.

## Evidence

`Rossi.RemainderOne.question66_pure_shellable` gives a finite
enumeration of the maximal faces including the empty face, the
claimed cardinality for every facet, and the pairwise exchange law.
Its quantifiers are all $d,n\in\mathbb{N}$ with $0<d$. `Rossi.RemainderOne.question66_full_pure_shellable` proves the exact full native complex shellable by restoring comparable endpoints, with the stated full facet cardinality. The Scribe attaches the Proved claim to the reduced-complex theorem and records the full-complex theorem alongside it. [Lean theorem](../D5/S3/Combinatorics/Partitions/SaganSundaramShelling/Question66.lean) ·
[Scribe source](../Blueprint/D5/S3/Combinatorics/Partitions/SaganSundaramShelling/Question66.scribe.cs)

## Triage

**Tier 1.** Question 6.6 is a named question in the author v3.
The bounded source comparison covers the paper's example, its
Björner–Wachs reference, Wachs's recursive atom ordering exposition,
and the repository's neighboring divisible-partition results.
[Question 6.6](https://arxiv.org/pdf/2506.23355v3#page=40) ·
[Issue #45955](https://github.com/the-omega-institute/trureturing/issues/45955)

### What the settlement shows

- **Proved.** The rank and single-vertex facet exchange give pure
  shellability throughout the remainder-one family, including
  sizes without a genuine top.
  [Question66](../D5/S3/Combinatorics/Partitions/SaganSundaramShelling/Question66.lean)
- **Proved.** The method only requires the lexicographic order
  on singleton atoms at the bottom. Local common-cover exchange
  permits the higher orders to follow recursive priority.
  [RemainderOneOrdering](../D5/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneOrdering.lean)
- **Open here.** The theorem leaves the different block
  residue families of Question 6.7 unresolved. Its proof uses
  the residue-one property to identify the cardinality of each
  consecutive merge fiber modulo $d$.
  [Question 6.7](https://arxiv.org/pdf/2506.23355v3#page=41)

## ASSUMED-UNVERIFIED

Publication priority and later revisions remain unverified.
