---
slug: costoya-fernandez-ouaridi-viruel-2026-m-ary-evolution-embedding
bibkey: costoya2026commutative
doi: 10.48550/arXiv.2609.32784
url: https://arxiv.org/abs/2609.32784v1
triage: theorem
motivation_gids:
  - D5/S3/QuadraticForms/EvolutionAlgebras/EvolutionEnvelopeBound.result
---

# The unrestricted m-ary evolution embedding question

## Problem

Question 4.7 of Costoya, Fernández Ouaridi and Viruel asks, “In particular,
does every finite-dimensional commutative $m$-ary algebra embed into a
$m$-ary evolution algebra?” Survey Question 43 repeats this as its first
question. [Question 4.7](https://arxiv.org/html/2609.32784v1#S4.Thmtheorem7) ·
[Survey Question 43](https://arxiv.org/html/2610.22248v1#Thmquestion43)

In the unrestricted arity reading with $2\ne 0$, the claim quantifies over
every $m\ge 2$, field $K$ with $2\ne 0$, and symmetric $K$-multilinear map
$\mu:A^m\to A$ on a finite-dimensional space. It asks for a symmetric
$K$-multilinear map $\nu:E^m\to E$, a Hamel basis of $E$ on which every
nonconstant basis tuple has zero product, and an injective $K$-linear map
$f:A\to E$ with $f(\mu(x))=\nu(f\circ x)$ for every input tuple $x$. The
target dimension and the cardinality of its basis are arbitrary.

## Motivation

Theorem 2.1 supplies embeddings for binary commutative products. The
higher-arity question asks when symmetric multilinearity and the natural-basis
condition are compatible with the source identities.
[Theorem 2.1](https://arxiv.org/html/2609.32784v1#S2.Thmtheorem1)

## Gap

In small characteristic a symmetric multilinear source can violate an
identity forced by every diagonal multiplication rule. The literature
identifies Frobenius exchange for symmetric multilinear algorithms. The
embedding question requires the identity in every Hamel natural-basis target
and an explicit source that violates it. [Randriambololona, Appendix A,
§A.5](https://arxiv.org/html/1312.0022v3#Ax1.entry5)

## Route

Over $\mathbb F_3$ let the source be $\mathbb F_3^2$ with coordinate vectors
$e_0,e_1$. Its four-linear product sends $x=(x_0,x_1,x_2,x_3)$ to
$\bigl(\sum_{j=0}^3(x_j)_1\prod_{k\ne j}(x_k)_0\bigr)e_0$. Permuting the
input slots permutes the four summands. The products on $(e_0,e_0,e_0,e_1)$
and $(e_0,e_1,e_1,e_1)$ are $e_0$ and $0$, respectively.

In the target, expand each slot of $\nu(x,x,x,y)$ and $\nu(x,y,y,y)$ over the
finite union of the supports of the two Hamel coordinate vectors. Only
constant basis tuples contribute. At each remaining index the coefficients
$a^3b$ and $ab^3$ coincide because $c^3=c$ in $\mathbb F_3$.
Multiplicativity identifies the images of the two distinct source values,
contradicting injectivity.

## Falsifier

The source above falsifies the unrestricted claim. The obstruction relies on
the two unequal source evaluations and the target identity
$\nu(x,x,x,y)=\nu(x,y,y,y)$ for every $x,y$ and every Hamel natural basis.

## Evidence

The Lean module defines the universal proposition `claim : Prop` and proves
`result : ¬ claim` with the target carrier in Lean’s `Type 1` and its basis index in
`Type 2`. The no-embedding proof works uniformly at independent universe
levels for those two types. It checks source symmetry, both source
evaluations and the finite-support expansion for arbitrary Hamel bases.
[Lean source](../D5/S3/QuadraticForms/EvolutionAlgebras/FourAryFrobeniusObstruction.lean) ·
[Statement and proof outline](../Blueprint/D5/S3/QuadraticForms/EvolutionAlgebras/FourAryFrobeniusObstruction.md)

## Triage

Theorem-level refutation in arity four over the three-element field. It
answers the broad reading of Question 4.7 and the first interrogative of
Survey Question 43. The characteristic-zero or characteristic-$p>m$
expectation and the survey’s second question on graphs, automorphism group
schemes and universality are outside the claim.

### Exact field-size classification

Fix an arity $m\ge 2$ and a field $K$. Every finite-dimensional symmetric
$m$-linear product over $K$ embeds into an evolution algebra when $K$ is
infinite. Over a finite field of size $q$, every such product embeds exactly
when $m\le q$, including $m=q$. For an individual symmetric product over a
finite field in any arity $m\ge 2$, an embedding into an arbitrary Hamel
natural-basis target exists if and only if Frobenius exchange holds. This
identity requires the two evaluations obtained by interchanging $u$ and $v$
in a block of $q$ repeated inputs and a singleton, with the remaining inputs
fixed, to coincide. It is vacuous for $m\le q$.
[Formal classification](../Blueprint/D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm.md)

A finite-dimensional source embeds into a Hamel natural-basis target if and
only if it has a finite symmetric multilinear algorithm. The finite union of
supports of the images of a source basis gives the linear forms, and a
linear left inverse recovers the source weights. In the other direction, an
algorithm of length $r$ yields a coordinate target of dimension
$r+\dim_K V$. The first $r$ coordinates carry the algorithm, while the
appended dual-basis coordinates force injectivity and have zero diagonal
products. Every target product lies in the embedded source. The target
carrier and basis index can be lifted independently.
[Formal transfer](../Blueprint/D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution.md)

The coordinate-plane product above extends to each $m>q$. It gives $e_0$
on the exchange tuple with one $e_1$ and vanishes on the swapped tuple with
$q\ge 2$ copies of $e_1$. Exchange is necessary even for embeddings of
infinite-dimensional sources. The same construction covers $q=2$, where
the first excluded arity is three. The frozen arity-four refutation over
$\mathbb F_3$ is the original resolution under [#35666](https://github.com/the-omega-institute/trureturing/issues/35666)
and its [formalization](https://github.com/the-omega-institute/trureturing/pull/35689).
The field-size and individual embedding results are the extension under
[#35779](https://github.com/the-omega-institute/trureturing/issues/35779).

Randriambololona gives the exchange identity and the finite-field symmetric
algorithm criterion in Appendix A.5 and A.7. A.11 credits Ignacio Cascudo
for the trilinear algorithm counterexample over $\mathbb F_2$. The formal
interpolation permits an arbitrary output space for the algorithm criterion.
It uses homogeneous vanishing through degree $q$, and in unrestricted
degree uses exchange to identify basis values with equal reductions of their
exponent vectors. A.8 attributes the underlying projective vanishing-ideal
generators to Mercier and Rolland.
[Randriambololona, Appendix A](https://arxiv.org/html/1312.0022v3#Ax1) ·
[Citation note](../Library/QuadraticForms/randriambololona2015products.md)

## ASSUMED-UNVERIFIED

Publication priority for this application of Frobenius exchange to evolution
embeddings remains unverified. The bounded literature screen records the
prior exchange identity and found no exact published resolution of the
unrestricted embedding question.
[Preregistration and literature scope](https://github.com/the-omega-institute/trureturing/issues/35666)
