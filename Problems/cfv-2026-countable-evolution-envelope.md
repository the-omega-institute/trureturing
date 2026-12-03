---
slug: cfv-2026-countable-evolution-envelope
bibkey: costoya2026commutative
doi: 10.48550/arXiv.2609.32784
url: https://arxiv.org/abs/2609.32784v1
triage: theorem
motivation_gids:
  - D5/S3/QuadraticForms/EvolutionAlgebras/EvolutionEnvelopeBound.result
---

# The finite-rank criterion for countable evolution envelopes

## Problem

Costoya, Fernández Ouaridi and Viruel ask in Question 2.3, “Can the embedding
theorem be extended to infinite-dimensional commutative algebras in any sense?”
The third sentence of Kaygorodov, Martín González and Viruel's survey Question
42 asks, “Does the embedding theorem extend to infinite-dimensional commutative
algebras?” [Question 2.3](https://arxiv.org/html/2609.32784v1#S2.Thmtheorem3) ·
[Survey Question 42](https://arxiv.org/html/2610.22248v1#Thmquestion42)

Let $K$ be any field, $A$ a $K$-space with a countable Hamel basis, and
$\mu:A\times A\to A$ a commutative bilinear product. An injective $K$-linear
multiplicative map from $A$ into an algebraic evolution $K$-algebra exists if and
only if $\operatorname{im}(\mu(x,-))$ is finite-dimensional for every $x\in A$.
Finite bases, including the empty basis, are included. The target can be taken
to have at most countably many coordinates, finitely supported on each vector. When
$A$ is infinite-dimensional the target has a Hamel natural basis indexed by
$\mathbb N$. For its product $\nu$ and embedding $f$,
$\operatorname{span}_K\{\nu(u,v):u,v\in E\}=f(\operatorname{span}_K\{\mu(x,y):x,y\in A\})$,
so $f(A)$ is an ideal. Necessity holds for a natural-basis target and source of
arbitrary dimensions.

## Motivation

The finite construction of Theorem 2.1 realizes a commutative algebra as an
ideal by adjoining coordinates for pairs of basis vectors. To extend that
construction algebraically, the image of each source basis vector must use
only finitely many coordinates. The necessary finite-rank condition gives
such a basis in the countable-dimensional case.
[Theorem 2.1](https://arxiv.org/html/2609.32784v1#S2.Thmtheorem1)

## Gap

Remark 2.2 supplies the finite-support obstruction using $K[t]$. Left
multiplication in any natural-basis target has image contained in the span
of the basis squares in the left factor's support. This gives necessity for
every source element. The countable-basis converse requires simultaneous
control of basis rows since finite-dimensional range alone says nothing
about how often the product is nonzero along an arbitrary basis.
[Remark 2.2](https://arxiv.org/html/2609.32784v1#S2.Thmtheorem2)

## Route

Let $H_n$ be the common kernel of multiplication by the first $n$ members of
a spanning sequence. Maintain finite-dimensional $U_n$ with $A=U_n+H_n$.
Inside $H_n$ choose a finite supplement to $H_{n+1}$ and add a representative
of the next spanning vector modulo $U_n$. Take a complement to the overlap
with $U_n$ to obtain the next finite block. The union of block bases spans
and is independent. For a fixed spanning vector, only finitely many blocks
can have a nonzero product with it. Every source element is a finite linear
combination of spanning vectors, so its row also has finite support.

Use a diagonal slot per new basis vector and a slot per unordered pair with
nonzero mixed product. Map each source basis vector to its diagonal slot
and the incident pair slots. Give a pair slot the embedded mixed product as
its square and correct the diagonal square by subtracting the incident mixed
products before embedding. Distinct slots multiply to zero. The resulting
products preserve multiplication on basis pairs and hence on all vectors.
The diagonal coordinates recover the input, and the prescribed squares and
multiplicativity give the two product-span inclusions.

## Falsifier

A countably based commutative bilinear algebra with finite-rank left
multiplications and no algebraic evolution embedding would contradict the
construction. A multiplicative linear injection into a Hamel natural-basis
target from any source with an infinite-rank left multiplication would
contradict necessity. Over every field, $K[t]$ tests the obstruction because
multiplication by $1$ has the whole polynomial space as its range.

## Evidence

The Lean module is
`D5/S3/QuadraticForms/EvolutionAlgebras/CountableEvolutionEnvelope`.
It uses the existing `IsEvolutionAlgebra` and `Annihilator.square` and
represents the constructed target by `Finsupp`. Both basis finiteness
arguments concern algebraic support. The proof applies in arbitrary field
characteristic.

## Triage

`evolution_embedding_iff_finiteRank` gives the criterion for countably based
sources. `exists_countable_full_envelope` gives the explicit target
representation, product-span equality, ideal conclusion and natural basis in
the countably infinite case. `finiteRank_of_natural_basis_embedding` gives
necessity for an arbitrary Hamel natural basis without a dimension bound.

### Uncountable source dimension

Over $K=\mathbb F_2$ take
$A=(K^{\mathbb N}\times K^{(\mathbb N)})\times K$ and write $w=(0,0,1)$.
For $x,y$ arbitrary sequences and $a,b$ finitely supported sequences, set
$\mu((x,a,s),(y,b,t))=(\sum_n a_ny_n+\sum_n b_nx_n)w$.
This uses the scalar-form construction of Martín Barquero, Martín González
and Sánchez-Ortega. The product is bilinear and commutative. Its image lies
on $Kw$, which annihilates $A$, so the product is associative and $A^3=0$.
The all-ones sequence paired with the zeroth tester gives $w$, hence
$A^2=Kw$ and every left multiplication has rank at most one. The uncountable
set of binary sequences injects into $A$. A countable Hamel basis over $K$
would express $A$ as a countable space of finitely supported functions.
[Commutative Algebras with One-Dimensional Square, Theorem 3.2](https://doi.org/10.1007/s00009-025-02812-7)

Given a hypothesized injective multiplicative linear map $f$ into a Hamel
natural-basis target, let $S$ be the union of the finite coordinate supports
of $f(0,\delta_n,0)$ over $n\in\mathbb N$. For each binary sequence $x$,
restrict the coordinates of $f(x,0,0)$ to $S$. Equal restrictions give equal
products with each tester image, since every mixed product of distinct basis
vectors is zero. Multiplicativity and injectivity recover $x_n$ for every
$n$. This would inject all binary sequences into the countable set of
finitely supported binary functions on $S$, contradicting Cantor's diagonal
argument.

The Lean theorem `UncountableRankOneEnvelope.registered_obstruction` gives
these properties and rules out such embeddings with the target carrier and
basis index in independently quantified universes. The counterexample
rules out pointwise finite rank as a sufficient condition without a
source dimension bound. The countable criterion above gives a positive
extension in the sense of Question 2.3.
[Counterexample statement](../D5/S3/QuadraticForms/EvolutionAlgebras/UncountableRankOneEnvelope.lean) ·
[Scope of issue #35711](https://github.com/the-omega-institute/trureturing/issues/35711)

## ASSUMED-UNVERIFIED

Publication priority of the countable-basis converse and of the countable
union of tester supports obstruction remains unverified. Other criteria
for uncountable sources and extensions to topological natural bases
remain outside the established results. The attainment and
uniqueness parts of survey Question 42 are separate questions.
