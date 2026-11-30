---
slug: kmv-2026-question-15-bounded-principal-nil
bibkey: kaygorodov2026evolution
doi: 10.48550/arXiv.2610.22248
url: https://arxiv.org/abs/2610.22248v1
triage: theorem
motivation_gids:
  - D5/S3/QuadraticForms/EvolutionAlgebras/NilpotencySpectrumRefutation.ordinaryPower
---

# Principal nilness and ordinary nilpotence of evolution algebras

## Problem

Kaygorodov, Martín González and Viruel, *Evolution algebras: a survey of
results and a list of open problems*, arXiv:2610.22248v1, §2.2.2,
Question 15 (Nil versus nilpotent), printed p. 22, ask:

> Give a combinatorial characterisation of nil evolution algebras of arbitrary
> dimension in terms of Γ(A, B). Is a finitely generated evolution algebra
> which is nil of bounded index (with respect to principal powers) necessarily
> nilpotent?

Let $A$ be a vector space with a bilinear evolution product over any field
$K$ and a Hamel natural basis $B=(e_i)_{i\in I}$. Distinct basis vectors
multiply to zero. Write $a_{ij}$ for the coefficient of $e_j$ in $e_i^2$.
The graph has arrow $i\to j$ exactly when $a_{ij}\ne0$. The principal
powers are $p_1(x)=x$, $p_{r+1}(x)=p_r(x)x$. Nilness means every $x$ has a
vanishing principal power. A common positive principal exponent $N$ means
$p_N(x)=0$ for every $x$. When $N=1$, every vector is zero, so $N=2$
is also a common exponent. The source's ordinary lower powers are
$A^1=A$ and $A^m=\sum_{r=1}^{m-1}A^rA^{m-r}$, with the products and sums
taken as linear subspaces. They include every bracketing.

## Motivation

Elementwise principal nilness concerns repeatedly multiplying by one
element whose support can depend on that element. Ordinary nilpotence
requires simultaneous vanishing under all products of a fixed length.
An arbitrary-dimensional natural basis makes the distinction substantive.

## Gap

Elduque and Labra, *Evolution algebras and graphs*, Theorem 3.4 and Remark
3.3, prove the finite-dimensional nilness–acyclicity–nilpotence criterion
and recall the commutative right-nilpotence equivalence. Their proof
chooses a shortest oriented cycle and the sum of its vertices.
[Versioned preprint](https://arxiv.org/abs/1312.4685v1).

Tian and Zou, *Finitely generated nil but not nilpotent evolution
algebras*, Definitions 2.1–2.2 and Theorem 2.3, give a criterion for
right nilpotence in finite or infinite dimension in terms of products of
structure coefficients along walks. Their ring-valued examples allow
nilpotent coefficients in the coefficient ring.
[Versioned preprint](https://arxiv.org/abs/1404.5523v1).

Ouattara and Savadogo, *Evolution train algebras*, Lemma 2.3, relate
principal nil index to the right nilpotence index in finite dimension.
The proof uses the unique increasing order of indices in a triangular
natural basis. [Article](https://doi.org/10.56947/gjom.v8i1.299).

Cadavid, Rodríguez and Vidal, *Hilbert evolution algebras, weighted
digraphs, and nilpotency*, work with orthonormal bases in Hilbert spaces.
Such spaces allow infinite-support elements.
[Versioned preprint](https://arxiv.org/abs/2311.08387v2).

The arbitrary-dimensional algebraic extension of both clauses is the
target of [preregistration #36177](https://github.com/the-omega-institute/trureturing/issues/36177).

## Route

For each $x$, right multiplication has coefficient formula
$[yx]_j=\sum_{i\in\operatorname{supp}(x)}[y]_i[x]_i a_{ij}$.
Consequently a nonzero coefficient of $p_{n+1}(x)$ gives a length-$n$
walk with all $n$ source vertices in the finite support of $x$.
Acyclicity makes all these vertices distinct, so the exponent
$|\operatorname{supp}(x)|+2$ suffices to kill $x$.

If a directed closed walk exists, choose one of shortest positive
length. An arrow between its vertices is necessarily one of the cycle
arrows, since a chord supplies a shorter closed walk. For the sum of
the cycle basis vectors every cycle coordinate remains nonzero by
induction, since its next value is a nonzero scalar multiple of the
unique predecessor coordinate.

With a common exponent $N\ge2$, acyclicity follows. Suppose there is a
walk of length $N-1$ and let $x$ be the sum of its source vertices,
omitting its terminal vertex. Backward or self arrows among those
positions would produce closed walks. At iteration $r$ the coordinates
at positions less than $r$ vanish, and the coefficient at position $r$
is the product of the first $r$ edge coefficients. The next-step
coefficient sum has exactly one nonzero term at the next vertex.
Thus $p_N(x)$ would have a nonzero terminal coefficient. Conversely,
without any walk of length $N-1$, the coefficient formula forces
$p_N(x)=0$ for all $x$.

Every basis index gives a length-zero walk to itself, so a length-zero
walk exists exactly when the basis index type is inhabited. At $N=1$
the equivalence says that every first power vanishes exactly when the
basis is empty.

For each degree $m$ let $F_m$ be the span of basis vertices which are
endpoints of a walk of length $l$ with $m\le2^l$. A vertex belongs to
$F_1$ using its length-zero walk. For equal basis indices in $F_r,F_s$,
choose the longer of the two witnessing walks and append an arrow of
that vertex's square. Each square coordinate then has a witness of
weight at least $r+s$. Mixed products vanish. Bilinearity and span
induction give $F_rF_s\subseteq F_{r+s}$. Every possible walk length is
at most $N-2$, so $F_{2^{N-2}+1}=0$. The existing all-bracketing
filtration theorem gives $A^{2^{N-2}+1}=0$ in every dimension.

## Falsifier

A cycle whose minimal-length support has two contributing predecessors,
a walk of length $N-1$ whose terminal coefficient in the specified sum
cancels, or an ordinary bracketing omitted by the filtration would
invalidate the corresponding argument. The formal coefficient and
filtration proofs resolve these obligations over arbitrary fields.

## Evidence

The primary declarations in
`D5/S3/QuadraticForms/EvolutionAlgebras/PrincipalNilGraph` are

- `principal_nil_iff_acyclic`, the first clause for a specified arbitrary
  Hamel natural basis.
- `bounded_principal_iff_no_walk`, the equivalent uniform constraint
  on directed walks, including length zero.
- `ordinaryPower_eq_bot_of_bounded_principal`, the second clause and
  the all-bracketing bound for a specified arbitrary Hamel natural basis.
  The field, carrier and basis index have independent Lean universes.

The index of `principalIter μ x n` denotes the exponent $n+1$.
`Walk` uses a Mathlib quiver path of exactly $n$ arrows, and `Acyclic`
excludes all positive-length closed walks. The degree bound uses the existing
`NilpotencySpectrumRefutation.ordinaryPower` and its
`power_le_filtration` theorem. The latter proof is public in its original
owner. The scoped compiled declarations have only standard axioms
`propext`, `Classical.choice` and `Quot.sound`.

A checked instance takes $A=\mathbb{F}_2$ with zero evolution product
and its singleton basis vector $1\ne0$. It has common principal
exponent two and its second ordinary power is zero.

## Triage

### What the settlement shows

- Proved in Lean: the first clause is the acyclicity criterion, with
  loops excluded and arbitrary basis cardinality.
- Proved in Lean: the common exponent gives the ordinary nilpotence
  bound $2^{N-2}+1$, and finite algebra generation is unnecessary.
- Proved in Lean: absence of a walk of length $N-1$ is equivalent to
  vanishing of the common principal exponent $N\ge1$. The coefficient
  argument holds in finite characteristic using the unique ordered
  contribution.
- Open in this delivery: the sharpness construction and corresponding
  lower bound on the ordinary nilpotence index.
- The source's plenary-power counterexample concerns a distinct power
  operation. The Hilbert completion and ring-valued examples are outside
  the Hamel-field category.

The resolution claim is pending freeze. It names both unrestricted results
`principal_nil_iff_acyclic` and `ordinaryPower_eq_bot_of_bounded_principal`.

## ASSUMED-UNVERIFIED

Worldwide publication priority and exhaustive literature coverage remain
unverified. The four-slot escape audit requires checked source bindings
for the entire dependent field, module, product and natural-basis
telescope. The two graph characterisations need validated graph or walk
readout binding, and the ordinary-power bound needs validated degree
readout binding. The audit inventory also includes the public filtration
supplier and its field, module, product and filtration telescope. Current
candidate graph and degree readouts preserve the source propositions in
Lean. The compiled source audit rejects the candidate laws at
`unclassified_form:source.statement_reconstruction`. Validated source
binding, variation, sensitivity and dependence evidence are pending.
The audit is linked to the
[preregistered research unit #36177](https://github.com/the-omega-institute/trureturing/issues/36177).
