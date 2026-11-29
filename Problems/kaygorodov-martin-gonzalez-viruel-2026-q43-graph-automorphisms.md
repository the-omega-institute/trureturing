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
the natural multiplicative classification and give the exact comparison with
the original field product and action. For every commutative base ring $K$,
the representing coordinate algebra is
$K[z]/(z^{m-1}-1)\otimes_K K^{\operatorname{Aut}(\Gamma)}$.
Its two comultiplications send $z$ to $z\otimes z$ and the characteristic
function at $\upsilon$ to $\sum_{\sigma\tau=\upsilon}\delta_\sigma\otimes\delta_\tau$.
Lean verifies that evaluation is natural in the commutative $K$-algebra and
that these convolutions give composition on the actual automorphisms.
The specialization over $\mathbb Z$ represents the underlying functor on
commutative rings. In generators this presentation has one variable $z$
and one $q_\sigma$ per graph automorphism, with $z^{m-1}=1$,
$\sum_\sigma q_\sigma=1$ and $q_\sigma q_\tau=0$ for $\sigma\ne\tau$.
Multiplying the sum relation by $q_\sigma$ gives idempotence.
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
constant group scheme. Over a field $K$, $\mu_{n,K}$ is constant exactly when
$K$ contains a primitive $n$th root of unity. Indeed, splitting the scheme
requires $X^n-1$ to have $n$ distinct roots in $K$, and those roots form a
cyclic group of order $n$. Conversely, a primitive root gives all $n$ distinct
roots. If the product scheme is constant then the identity point of the
constant graph factor specifies an open-and-closed copy of $\mu_{n,K}$ inside
that constant scheme, so the scalar scheme itself must be constant. Thus the
constant full group schemes in this family are precisely $\underline G_K$
with $G\cong C_{m-1}\times H$ for some finite $H$, provided the primitive root
exists. For $m=2$ this gives every finite constant group scheme. The exact
range on $K$-points is $C_d\times H$ with $d=|\mu_{m-1}(K)|$ and $H$ arbitrary
finite. The scalar factor on field points can be trivial while the scalar
scheme has rank greater than one.

In characteristic $p$ dividing $m-1$, every nonzero finite-dimensional
$m$-ary algebra has a nonidentity scalar automorphism $(1+\varepsilon)I$
over the dual numbers $K[\varepsilon]/(\varepsilon^2)$. The root equation
follows from $(1+\varepsilon)^{m-1}=1+(m-1)\varepsilon=1$. This automorphism
reduces to the identity, whereas a finite constant group scheme has identical
point groups over the dual numbers and over $K$. The obstruction therefore
applies to every such algebra. Full realizability by other constructions
in split characteristic remains open here.

The universal quantifier over finite groups uses Frucht’s published graph
theorem. Lean verifies the classification and representation for each graph
satisfying the stated hypotheses. Survey Theorem 10 supplies the paired
construction, absolute simplicity and finite-group realization in binary
arity. [Frucht, §§2–3](https://www.numdam.org/item/CM_1939__6__239_0/) ·
[Survey Theorem 10](https://arxiv.org/html/2610.22248v1#Thmtheorem10)

## ASSUMED-UNVERIFIED

The binary literature supplies the graph and group-scheme precedent.
Publication priority for the uniform paired construction in arbitrary arity
remains unverified.
