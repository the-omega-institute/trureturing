---
slug: alvir-2015-conjecture-11
bibkey: alvir2015zerodivisor
doi: 10.48550/arXiv.1508.02432
url: https://arxiv.org/abs/1508.02432v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/ZeroDivisor/AlvirConjectureEleven.result
---

# Alvir’s Conjecture 11

## Problem

For any two commutative rings, is isomorphism of their ordinary zero-divisor
graphs equivalent to isomorphism of their compressed zero-divisor graphs
together with equality of the cardinalities of the complements of their
full zero-divisor sets?
[Conjecture 11, §4, p. 7](https://arxiv.org/pdf/1508.02432v1#page=7) ·
[Preregistration #45157](https://github.com/the-omega-institute/trureturing/issues/45157)

## Motivation

Annihilator equality compresses multiple actual vertices into a single
class. Products of two fields let the class sizes vary independently of
the shape of the compressed graph.

## Gap

The reverse implication would have to recover ordinary graph isomorphism
from the compressed graph and the single cardinality of the nonzero-divisor
set.

## Route

Use the products of prime fields with orders 3 and 7, and 2 and 13. Within
each product, the two coordinate axes give the two annihilator classes.
The classes give a single edge. Elements with both coordinates nonzero
form the complement of the zero-divisor set.

## Falsifier

The two products have 12 nonzero-divisors each, since
$(3-1)(7-1)=(2-1)(13-1)=12$. Their ordinary vertex counts are respectively
$(3-1)+(7-1)=8$ and $(2-1)+(13-1)=13$.

## Evidence

| Source clause | Lean counterpart |
| --- | --- |
| Two arbitrary commutative rings | Universe-polymorphic `claim` |
| Ordinary graph on actual nonzero zero-divisors | `Support.Vertex` and `Support.graph` |
| Compressed graph on annihilator classes | `Classes` and `compressedGraph` |
| Cardinality of each ring’s complement of all zero-divisors | `Cardinal.mk` of the subtype associated to `(zeroDivisors R)ᶜ` |
| Type 0 specialization and its refutation | `smallClaim` and `smallResult : ¬ smallClaim` |
| Refutation for every pair of carrier universes | `result : ¬ claim`, via transport along `ULift.ringEquiv` |

## Triage

**Proved (Stage B).** The two field products refute the implication from
the conjunction of (1) and (2) to ordinary graph isomorphism.
[Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/ZeroDivisor/AlvirConjectureEleven.md)

**Proved (by the following argument).** Let $R=F\times E$ with $F,E$ finite
fields and set $a=|F|-1$, $b=|E|-1$. The nonzero zero-divisors are the two
punctured coordinate axes. Each axis has the other full axis as its
annihilator. Products across the axes vanish, and products of nonzero
elements on the same axis are nonzero. Thus $\Gamma(R)=K_{a,b}$ up to
isomorphism and $\Gamma_C(R)\cong K_2$. The complement of the full
zero-divisor set consists of the pairs with both coordinates nonzero and
has size $ab$. Compression forgets the two class sizes, and the
regular-element count records only their product.

**Proved (exact classification on this family).** For two products of
exactly two finite fields, with repetition allowed, the ordinary graphs
are isomorphic exactly when the unordered pairs of class sizes agree,
counting multiplicity. Indeed, $K_{a,b}$ is connected since $a,b\geq 1$,
and its bipartition is unique up to exchange. The parity of the distance from a fixed
vertex determines each vertex’s side. Conversely,
bijections between corresponding sides give a graph isomorphism. At a
fixed regular-element count $N$, the possible ordinary graphs correspond
exactly to pairs $a\leq b$ with $ab=N$ for which $a+1$ and $b+1$ are prime
powers. Every such pair is realized by the finite fields of those orders.
In particular, within this family ordinary isomorphism forces the same
regular-element count and the compressed graphs are always isomorphic.

**Proved (repair on the same family).** With a common regular-element
count $N$, equality of the ordinary vertex counts $a+b$ is necessary and
sufficient for ordinary graph isomorphism. The sides are the two roots
of $t^2-(a+b)t+N$. Equivalently, add equality of ring orders to the
compressed-graph and regular-element conditions, since
$|R|=(a+1)(b+1)=N+(a+b)+1$.

**Computed.** At $N=12$ the complete list of unordered factor pairs is
$(1,12)$, $(2,6)$, and $(3,4)$. The corresponding field orders are
$(2,13)$, $(3,7)$, and $(4,5)$, all prime powers. Their ordinary vertex
counts are $13$, $8$, and $7$ respectively, so this count admits exactly
three ordinary graph types within the two-field family.

**Computed (paper check).** In the eight-page arXiv v1, Conjecture 11
appears on p. 7 as a standalone extension question about the ordinary
graph. Theorems 5–6 and 8, Corollaries 7 and 9, and Theorem 10 in §3
precede it. Theorem 10 already provides the compressed isomorphism for
the two squarefree integer moduli in the counterexample. After
Conjecture 11, Definition 2 and Conjectures 12–14 turn to compressed
graphs of UFD quotients by arbitrary ideals. The paper makes no use of
Conjecture 11 in a proof or as a premise of those later conjectures, so
the refutation leaves those statements unaffected.
[§3, pp. 3–7](https://arxiv.org/pdf/1508.02432v1#page=3) ·
[§4, pp. 7–8](https://arxiv.org/pdf/1508.02432v1#page=7)

**Unresolved.** Which larger classes of rings admit reconstruction from
the compressed graph, regular-element count, and ring order remains
unresolved here.

## ASSUMED-UNVERIFIED

Publication priority for this counterexample remains unverified.
