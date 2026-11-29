---
slug: kaygorodov-martin-gonzalez-viruel-2026-q43-graph-automorphisms
bibkey: kaygorodov2026evolution
doi: 10.48550/arXiv.2610.22248
url: https://arxiv.org/abs/2610.22248v1
triage: theorem
motivation_gids:
  - D5/S3/QuadraticForms/EvolutionAlgebras/EvolutionAutomorphismControl.automorphism_monomial
  - D5/S3/FiniteGroups/SuccessorQuotient.relationAut
---

# Graph automorphisms of paired m-ary evolution algebras

## Problem

The second interrogative of Survey Question 43 asks, “Which results on graphs,
automorphism group schemes and universality extend?” Consider the branch in
which $K$ is any field, $m\ge2$, and $\Gamma$ is a finite nonempty strongly
connected loopless digraph. Consider the paired algebra with basis $e_v,f_v$ and
constant products
$e_v^{[m]}=e_v+f_v+\sum_{v\to w}e_w$ and $f_v^{[m]}=e_v$. Every nonconstant
basis tuple has zero product. The target is to classify the full group
functor of this product over arbitrary rings and determine the resulting
automorphism universality.
[Survey Question 43](https://arxiv.org/html/2610.22248v1#Thmquestion43)

## Motivation

In binary perfect evolution algebras the natural basis yields a directed
support graph, and monomial automorphisms produce a map to its permutation
group. Elduque and Labra’s Theorem 2.7 identifies the diagonal group scheme
of a connected graph with no sources as $\mu_{2^{b(\Gamma)}-1}$, with
$b(\Gamma)$ their balance. Theorem 3.2 gives the exact sequence from the
diagonal group to the full automorphism group scheme and then to the
constant graph automorphism group scheme for a binary algebra with
$\mathcal E^2=\mathcal E$ and a finite natural basis. The displayed sequence
ends at the graph group, with exactness at the full automorphism scheme.
[Elduque–Labra, Theorem 2.7](https://arxiv.org/html/1902.02191#S2.Thmtheorem7) ·
[Theorem 3.2](https://arxiv.org/html/1902.02191#S3.Thmtheorem2)

## Gap

In arity $m$, preserving a mixed product yields an $m$-fold zero relation
among entries in each row of an automorphism matrix. Recovering a rowwise
restriction needs the independence of constant products and the ability to
repeat a basis vector in the extra slots. The graph construction also needs
a support pattern whose permutations lift, and whose edge equations force a
single scalar. Over a general commutative $K$-algebra, nonzero entries can be
zero divisors, and permutation data must allow idempotent decompositions.

## Route

The linear map taking the natural basis to the constant products sends
$(x,y)$ to $((I+N)x+y,x)$, where $(Nx)_w=\sum_{v\to w}x_v$. Its inverse sends
$(u,v)$ to $(v,u-(I+N)v)$. This proves perfectness. A nonzero ideal element, put
in one slot with all other slots filled by a selected basis vector, produces
a nonzero multiple of one constant product. The partner edges and paths in
$\Gamma$ propagate this to every constant product, proving simplicity.

For a field-valued automorphism, a row with two nonzero entries would give
a nonzero coefficient of an independent constant product in the image of a
mixed product. Invertibility gives exactly one nonzero entry per row and
column. Comparing coefficients shows that its permutation preserves the
support of the constant products. Loops detect the first copy and the
matching identifies the partner of each vertex. The loop identity
$a_v^m=a_v$ and the edge equations identify every scale with one root
$\zeta$. The inverse construction acts by $e_v\mapsto\zeta e_{\sigma(v)}$
and $f_v\mapsto\zeta f_{\sigma(v)}$ and preserves the product on every tuple.

For a commutative coefficient ring $A$, preservation of mixed tuples
forces distinct entries of a unimodular row to annihilate one another.
The inverse matrix gives the row idempotents, and multiplying the chosen
row idempotents gives a complete partition indexed by permutations.
In each nonzero corner, the units satisfy the same support equations.
Only paired graph permutations survive and the corner scalars assemble to
one root $z$ in $A$. Thus an automorphism is specified by $z$ and a family
$(q_\sigma)_{\sigma\in\operatorname{Aut}(\Gamma)}$ of orthogonal idempotents
summing to one. The product multiplies the roots and sends the two partitions
to the convolution with coefficient $\sum_{\sigma\tau=\upsilon}q_\sigma r_\tau$
at $\upsilon$. A ring homomorphism acts on the scalar and each $q_\sigma$,
and on the actual linear map it acts entrywise in the paired basis.
This includes the zero ring, disconnected rings and nonreduced rings.

## Falsifier

A counterexample would be an actual product-preserving linear equivalence
with no unique root and idempotent partition, a failure of the stated action
to preserve the product, or a ring homomorphism for which entrywise base
change does not transport the parameters as specified.

## Evidence

The field module proves perfectness and simplicity. The ring modules prove
the natural multiplicative classification and checks equality with the
original field product and action. They also prove that the underlying
functor is represented by the integral polynomial ring in $z$ and the
$q_\sigma$, modulo $z^{m-1}-1$, $\sum_\sigma q_\sigma-1$, and
$q_\sigma q_\tau$ for $\sigma\ne\tau$. The latter two relations imply
$q_\sigma^2=q_\sigma$. The functor over any base field is obtained by
restricting to its commutative algebras. The group structure on the points
is the one in the natural multiplicative classification.
[Field proof](../D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphEvolutionAlgebra.lean) ·
[Ring proof](../D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphRingPoints.lean) ·
[Naturality and representation](../D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor.lean) ·
[Preregistration #35787](https://github.com/the-omega-institute/trureturing/issues/35787)

Four-slot source registration for the field theorems remains incomplete.
[Field registration issue #35803](https://github.com/the-omega-institute/trureturing/issues/35803)

For the ring theorems, the source registration for the corner projection
still needs a validated binding between the uniformly quantified readout
and its source occurrence. The remaining readouts for the matrix and
coefficient laws also need four-slot binding evidence.
[Preregistration #35787](https://github.com/the-omega-institute/trureturing/issues/35787)

## Triage

For each finite group $H$, Frucht’s construction in §§2–3 gives a finite
connected simple graph with automorphism group $H$. The paths replacing
the directed Cayley edges connect every pair of original vertices, and
all added vertices lie on these paths or attached tails. The singleton graph
suffices for the trivial group. Replace each undirected edge by its two
orientations. The resulting digraph is strongly connected and loopless, and
a permutation preserves its directed relation exactly when it preserves the
undirected adjacency. Reindex the idempotents along the graph-group
isomorphism to $H$. Their convolution is preserved because that isomorphism
preserves the condition $\sigma\tau=\upsilon$ in the indexing set of every
sum.

Consequently every $H$ occurs over each field $K$ in every arity $m\ge2$ in
the form $\mu_{m-1,K}\times\underline H_K$, where $\underline H_K$ is the
constant group scheme and $\mu_{m-1,K}$ is the group scheme of
$(m-1)$st roots of unity. For $m=2$ this realizes $\underline H_K$
itself. For general $m$ the same construction gives the group
$\mu_{m-1}(K)\times H$ on field points, which equals $H$ up to isomorphism
when $K$ has only the trivial $(m-1)$st root of unity. The scheme can retain
a nontrivial scalar factor even when the field-point factor is trivial.
The universal quantifier over finite groups in this consequence uses
Frucht’s published graph theorem. Lean verifies the classification and
representation for each graph satisfying the stated hypotheses. Realizing
arbitrary finite group schemes, or arbitrary finite constant group schemes
for a prescribed $m>2$ without the scalar factor, remains outside this
result.
[Frucht, §§2–3](https://www.numdam.org/item/CM_1939__6__239_0/)

## ASSUMED-UNVERIFIED

The binary literature supplies the graph and group-scheme precedent.
Publication priority for the uniform paired construction in arbitrary arity
remains unverified.
