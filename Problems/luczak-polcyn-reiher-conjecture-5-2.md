---
slug: luczak-polcyn-reiher-conjecture-5-2
bibkey: luczak2024strongbrandtthomasse
doi: 10.48550/arXiv.2406.10745
url: https://arxiv.org/abs/2406.10745v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Saturation/ClebschSequenceSeparation.HasD
---

# The induced-basis conjecture for maximal triangle-free D₄ graphs

## Problem

Conjecture 5.2 of Tomasz Łuczak, Joanna Polcyn and Christian Reiher,
*Strong Brandt–Thomassé Theorems*, arXiv:2406.10745v1, Section 5.1,
printed/PDF page 37, states:

> There exists a finite family ℱ of graphs such that 𝔇₄ is the class of
> maximal triangle-free graphs with at least two vertices not possessing
> induced subgraphs in ℱ.

The original event chooses one finite index type I, arbitrary finite
carriers V(i), and simple graphs F(i), before every finite carrier W and
simple graph G on W. If |W|≥2 and G is maximal
under edge inclusion among triangle-free graphs on this same W, it requires

$$
\left[\forall j\in\{1,2,3,4\}\;\forall s:\operatorname{Fin}(3j)\to W\;
\exists y\in W:\bigl|\{p:\operatorname{Fin}(3j):y\sim_G s(p)\}\bigr|\ge j+1\right]
\iff\left[\forall i\in I:\neg\exists f:V(i)\hookrightarrow W\;
\forall a,b\in V(i):a\sim_{F(i)}b\iff f(a)\sim_G f(b)\right].
$$

Sequences allow repetitions and count positions. Graphs are undirected,
irreflexive and simple; maximal does not mean maximum edge cardinality.
The family may be empty and its members may have zero vertices. Forbidden
members need not themselves be maximal. There is no graph-order cap.
The closed Lean proposition `InducedBasisRefutation.claim` uses the exact
finite-cardinal normal form: choose t∈ℕ, n:Fin t→ℕ, and F(i) on Fin n(i),
before every m∈ℕ and every graph on Fin m, with 2≤m and the same maximality
and equivalence. Every natural order is retained. The private theorem
`carrier_normal_form` proves equivalence to the arbitrary-carrier statement
at every universe level in both directions. Choose finite-cardinal
bijections for the index set, each member and each ambient carrier; pull
back adjacency. The resulting graph isomorphisms preserve and reflect
induced embeddings, every repeated-position neighbor count, and
triangle-freeness. Pulling back every containing triangle-free graph
transports edge maximality on the same carrier. Lifting finite carriers
into the arbitrary universe gives the converse presentation. Empty index
sets and zero-vertex members are included in this relabelling proof.

## Motivation

Avoidance of any family of induced subgraphs is inherited by induced
subgraphs. The proposed equivalence therefore requires D₄ to be inherited
whenever both ambient graphs remain maximal triangle-free. An explicit
violation of this relative heredity refutes every proposed family at once.
The generic sequence property is reused from
`D5/S3/Combinatorics/Graph/Saturation/ClebschSequenceSeparation.HasD`;
the prior Conjecture 5.3 witness is not part of this proof.

## Gap

The qualification and bounded later-resolution/ownership screen attached
to [issue #39046](https://github.com/the-omega-institute/trureturing/issues/39046)
found no exact prior whole answer in their inspected scope. That is not a
worldwide completeness or priority claim. The source note identifies the
exact preprint statement. Journal text comparison remains unresolved.
The positive blow-up classification by itself supplies no induced basis:
one would still have to prove the requisite relative induced heredity.

## Route

Let K have vertices 0,1,2,3,4,a,u,b,v,c,w,x,y. Its edges are the inner
five-cycle 02,03,13,14,24; the outer cycle a-v-c-u-b-w-a; every edge
between {0,1} and {a,u}, between {2,3} and {b,v}, and between {4} and
{c,w}; and exactly xy,xa,xb,xc,yu,yv,yw. Let G be its induced deletion
of x,y. Both graphs are triangle-free and every distinct nonadjacent pair
has a common neighbor. Hence each is edge-maximal triangle-free on its
unchanged vertex carrier.

In G each vertex sees exactly two positions of the sequence a,v,c,u,b,w.
The j=2 condition would require three, so G fails D₄. Give K the weights
(1,3,3,1,3,4,4,4,4,3,3,1,1) in the listed vertex order. Their total is 35,
and each full open neighborhood has weight 12. For any positive j and any
sequence s of length 3j, put c(y)=|{p:y∼s(p)}|. Then

$$
\sum_y w(y)c(y)
=\sum_{p\in\operatorname{Fin}(3j)}\sum_{y\sim s(p)}w(y)=36j.
$$

If every c(y)≤j, the same sum is at most 35j, a contradiction. Thus K
satisfies D₄, including all repeated-position sequences. The actual edge
list, triangle/common-neighbor checks, six-position counts, weight total
and neighborhood sums are recomputed from the definitions by Lean proofs;
the double-counting argument is symbolic for all positive j.

For any hypothesized family, D₄ at K implies its avoidance there. Every
induced embedding into G would compose with the induced inclusion G↪K.
Thus G also avoids the family. The asserted reverse implication gives D₄
at G, contradicting the six-position sequence. No finiteness or nonemptiness
assumption on the hypothesized family is needed in this contradiction.

## Falsifier

The argument would fail if either graph were not edge-maximal triangle-free,
if G were not induced in K, if the negative count were not two, or if the
positive full-neighborhood weights did not all equal twelve. These are
obligations in the actual Lean proof. Replacing induced embeddings by maps
which only preserve edges changes the event and is not an interpretation
used here. Source intent about a corrected conjecture is not inferred.

## Evidence

The formal refutation is
[InducedBasisRefutation.lean](../D5/S3/Combinatorics/Graph/Saturation/InducedBasisRefutation.lean),
with `claim : Prop` and designated `result : Not claim`. The
[Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/Saturation/InducedBasisRefutation.md)
expands the whole quantifiers and explains the construction and inference.
The result is a certified-instance refutation, with substantive finite
graph construction and weighted counting on its live proof path.
The designated literal refutation result falls under the four-slot escape
registration exemption, subject to the current typed utility check; the
remaining proof helpers are private and consumed. No completed utility or
axiom validation is inferred from this source description.
The canonical [frozen module record](../Golden/Frozen/state/D5/S3/Combinatorics/Graph/Saturation/InducedBasisRefutation.lean.json)
identifies the declarations, and the Scribe result binds this theorem as a
refutation of this exact problem. This dossier asserts no official acceptance,
merge, priority or prediction settlement. Producer and axiom receipts remain
separate machine evidence, not replaced by this exposition.

## Triage

### What the settlement shows

The failure mechanism is relative induced heredity within the allowed
maximal triangle-free class. The formal target is the whole Conjecture 5.2,
not one obstruction, a bounded table, a template classification or another
conjecture. The same pair also rules out arbitrary induced-forbidden-family
descriptions in ordinary mathematics; no additional public Lean theorem is
claimed for that stronger statement.

Theorem 1.2 of arXiv:2406.10745v1, with its actual nonempty-fiber
Andrásfai/Vega blow-up hypotheses, is unaffected. The direct positive proof
does not assume that classification. A corrected characterization using
additional ambient conditions or a different containment notion remains
open here. No corrected conjecture is supplied or asserted. The existing
Conjecture 5.3 result and other-owner Conjecture 5.4 work retain their scope
and attribution.

## ASSUMED-UNVERIFIED

Independent journal-version text comparison, worldwide priority and author
intent about a correction are unverified. The cited mathematical source is
arXiv:2406.10745v1. The ordinary review is not formal validation.
Formal declaration identity and the resolution binding are checked by the native frozen-state and Scribe
workflows; they do not establish priority or journal-version equivalence.
