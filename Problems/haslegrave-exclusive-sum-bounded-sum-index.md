---
slug: haslegrave-exclusive-sum-bounded-sum-index
bibkey: haslegrave2023sumindex
doi: 10.1007/s00373-023-02624-0
url: https://arxiv.org/abs/2104.06959v3
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.result
---

# Haslegrave Question 5.4 on the exclusive sum number

## Problem

John Haslegrave, *Sum index, difference index and exclusive sum number of graphs*,
arXiv:2104.06959v3, p. 9, Question 5.4, asks:

> Do there exist graphs with arbitrarily large exclusive sum number and bounded sum index?

The journal version numbers it Question 3. Write \(s(G)\) for the minimum number
of distinct edge sums over injective integer vertex labellings. Write
\(\epsilon(G)\) for the least \(r\) for which the disjoint graph sum of \(G\) and
the edgeless graph on \(r\) vertices admits an injective positive integer
labelling. Distinct augmented vertices are adjacent exactly when their label
sum equals some augmented vertex label. Only added isolates may be working vertices. The construction
uses every added isolate. [Versioned PDF](https://arxiv.org/pdf/2104.06959v3#page=9) ·
[Definitions and Proposition 1.3](../Library/FiniteGeometry/haslegrave2023sumindex.md)

The question asserts
\[
\exists K\in\mathbb N\;\forall N\in\mathbb N\;
\exists n\in\mathbb N\;\exists G:\operatorname{SimpleGraph}(\operatorname{Fin} n),
\qquad s(G)\le K\;\land\;N<\epsilon(G).
\]
Relabelling the finite vertex set by \(\operatorname{Fin} n\) preserves both
labelling problems. This includes order zero, edgeless graphs and graphs with
isolates. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/37271)

## Motivation

The known inequality \(s(G)\le\epsilon(G)\) leaves open how far the exclusive
sum number can grow when the sum index stays fixed. Isolates and components
can vary with the order, so a bound in terms of order alone gives no answer.
[Harrington et al., Theorem 2.5](https://arxiv.org/abs/2008.09265v2)

## Gap

The literature search in the preregistration found no prior uniform bound in
its screened scope. Harrington et al., Theorem 2.1, use cancellation to show
that a single edge-sum colour forms a matching. The refutation uses the same
cancellation to recognize that a pair with the given original sum and the
incidence bit must be an edge.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/37271) ·
[Matching-colour result](../Library/FiniteGeometry/harrington2022sumindex.md)

## Route

Enumerate the \(k=s(G)\) sums of a minimizing labelling \(f\) as \(t_i\).
For each vertex use the incidence bit \(b_i(v)\) indicating whether \(v\)
has a neighbour with original sum \(t_i\). Set
\[
g(v)=3^k f(v)+\sum_{i<k}b_i(v)3^i.
\]
The low block of a pair sum has digits in \(\{0,1,2\}\) and lies below \(3^k\).
Euclidean division recovers the original sum even for negative labels.
A collision with an edge forces its colour digit to be two. A neighbour
witness for the incidence bit is the only possible partner of that sum by
injectivity of \(f\). For each \(i\), fixing digit \(i\) to two leaves
\(3^{k-1}\) possible refined sums, so the union has size at most \(k3^{k-1}\).

For Proposition 1.3, an exclusive labelling gives the positive two-set
representation by restricting to original and added vertices. For the
converse, keep only the sums used by edges. With \(D\) bounding all absolute
values of the original labels, shift those labels by \(5D+1\) and their
edge sums by \(10D+2\). The original labels lie in \([4D+1,6D+1]\) and the
added labels in \([8D+2,12D+2]\). Old–old sums exceed all original labels,
and mixed and added–added sums exceed every label. Each retained sum uses
one added isolate and witnesses an original edge. This interval separation
supplies the step missing from the printed direct assignment of disjoint
sets. The use of a finite supremum with default zero also covers the empty
vertex set. [Interval normalization in the preregistration](https://github.com/the-omega-institute/trureturing/issues/37271)

## Falsifier

An edge–nonedge collision after refinement, an excess over the number of
allowed colour–digit patterns, or a failure of adjacency on the augmented
graph would break the construction. A certified instance with
\(\epsilon(G)>s(G)3^{s(G)-1}\) would falsify the bound. The printed
untranslated representation fails already at \(S=\{1,2,4\}\) and \(T=\{3\}\).

## Evidence

The Lean module defines both original minima using `Nat.find` over attained
counts and checks the equivalent positive two-set minimum of Proposition 1.3.
The source graph and augmented graph use Mathlib's `SimpleGraph` and
`SimpleGraph.sum`. The public declaration
`D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.result`
has type `Not claim`. [Lean source](../D5/S3/Combinatorics/EdgeLabeling/HaslegraveExclusiveSums.lean)

## Triage

Tier 1 published question. The typed resolution is `Refuted`.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/37271)

### What the settlement shows

The incidence refinement bounds the exclusive sum number by \(k3^{k-1}\)
when the sum index is \(k\), with value zero at \(k=0\). Monotonicity gives
the contradiction at \(N=K3^{K-1}\). The same bound holds for connected
nontrivial graphs. The source's separately established unbounded additive
gap permits the sum index itself to grow. [Haslegrave, pp. 3 and 9](https://arxiv.org/pdf/2104.06959v3)

## ASSUMED-UNVERIFIED

The search scope does not establish priority. Optimality of the quantitative
bound is open here.
