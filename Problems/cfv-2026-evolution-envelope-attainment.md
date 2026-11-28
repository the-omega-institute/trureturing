---
slug: cfv-2026-evolution-envelope-attainment
bibkey: costoya2026commutative
doi: 10.48550/arXiv.2609.32784
url: https://arxiv.org/html/2609.32784v1#S3.Thmtheorem7
triage: theorem
motivation_gids:
  - D5/S3/QuadraticForms/EvolutionAlgebras/EvolutionEnvelopeBound.result
---

# Evolution-envelope attainment in dimensions at least five

## Problem

Costoya, Fernández Ouaridi and Viruel ask in Question 3.7,
“Fixed a field 𝔽. Is there any $n$-dimensional commutative algebra $A$ such that
$\operatorname{edim}(A)=n(n+1)/2$?” Survey Question 42 begins,
“Is the upper bound $n(n+1)/2$ for the minimal dimension of an evolution algebra
containing a given $n$-dimensional commutative algebra as an ideal attained?”
[Question 3.7](https://arxiv.org/html/2609.32784v1#S3.Thmtheorem7) ·
[Survey Question 42](https://arxiv.org/html/2610.22248v1#Thmquestion42)

For every field $K$, every integer $n\ge5$, and every $n$-dimensional
$K$-vector space $A$ with a commutative bilinear product $\mu$, there exist a
finite-dimensional evolution $K$-algebra $(E,\nu)$ and an injective $K$-linear
map $f:A\to E$ such that

$$
f(\mu(x,y))=\nu(f(x),f(y))\quad(x,y\in A),\qquad
\operatorname{span}_K\{\nu(u,v):u,v\in E\}\subseteq f(A),\qquad
\dim_K E\le \frac{n(n+1)}{2}-1.
$$

The ambient multiplication is commutative and bilinear and has an actual
natural basis, with zero product between distinct basis vectors. Its entire
product span lies in $f(A)$, so $(E,f)$ is an evolution envelope and $f(A)$ is
an ideal. Hence $\operatorname{edim}(A)<n(n+1)/2$ for every $A$ in this range.
Proposition 3.2 identifies the minimum over evolution-algebra embeddings
with the minimum over evolution envelopes.
This settles the attainment question for $n\ge5$ over every field, including
characteristic two. Attainment in smaller dimensions, uniqueness of minimal
envelopes and the infinite-dimensional question are outside this result.

## Motivation

Corollary 3.6 gives $\operatorname{edim}(A)=n+\varepsilon(A)$, where
$\varepsilon(A)$ is the minimum number of off-diagonal form terms over
**all** choices of basis of $A$. A strict saving for one suitably chosen
basis therefore suffices. The formal target
`D5/S3/QuadraticForms/EvolutionAlgebras/EvolutionEnvelopeBound.result`
constructs the envelope directly. [Theorem 3.5 and Corollary 3.6](https://arxiv.org/html/2609.32784v1#S3.Thmtheorem5)

## Gap

The named external question and its $n\ge5$ restriction are recorded in
[#35587](https://github.com/the-omega-institute/trureturing/issues/35587).
The source paper gives the triangular upper bound and asks about its
attainment. The survey also lists attainment as a question. The bounded
screen of the two source texts, related arXiv literature, D5 and Problems,
and GitHub issue and pull-request records found no published exact answer
for all fields and all $n\ge5$. Priority beyond that searched scope is
unverified.

Azoff's rank-one generation and reflexivity result, restated in de Seguins
Pazzis, *Range-compatible homomorphisms over fields with two elements*,
Proposition 7.4, identifies rank-one generation of a matrix space with
reflexivity of its trace-orthogonal complement over a general field.
The envelope bound here follows from a basis adapted to a particular kernel
relation and from the off-diagonal envelope construction.
[Proposition 7.4](https://arxiv.org/html/1407.4077v1#S7.Thmtheo4)

## Route

Split $A=U\oplus W$ with $\dim U=2$ and $\dim W=n-2$ and choose a basis
$e_0,e_1$ of $U$. The linear map $(w_0,w_1)\mapsto
\mu(e_0,w_0)+\mu(e_1,w_1)$ from $W\oplus W$ to $A$ has a nonzero kernel
because $2(n-2)>n$.

For a dependent nonzero kernel pair, the relation gives a zero cross product
between nonzero vectors of $U$ and $W$. Include those vectors in a basis and
omit their off-diagonal term. For an independent kernel pair, include
$e_0,e_1,w_0,w_1$ in a basis. The products at the disjoint pairs
$(e_0,w_0)$ and $(e_1,w_1)$ are opposite. A single linear form $\ell$ with
values $1,1,1,-1$ on these four vectors gives both products via
$\ell(x)\ell(y)\mu(e_0,w_0)$. Subtract this term and use one ordinary form
for each remaining pair in the residual. This uses at most
$\binom n2-1$ off-diagonal coordinates over any field.

Add $n$ basis coordinates. Map each input to its basis coordinates together
with all its form values. In the ambient coordinate basis set distinct
basis products to zero, assign the added basis squares to the images of
their corresponding form coefficients, and assign each original basis
square to the image of the diagonal value after subtracting the form
contributions. This preserves multiplication on every pair of basis
vectors of $A$, hence everywhere by bilinearity. The original coordinates
give injectivity and every ambient basis square lies in the image.

## Falsifier

An $n$-dimensional commutative algebra over any field with $n\ge5$ and
minimal envelope dimension $n(n+1)/2$ would contradict the bound. At the
construction level, each selected omitted pair is checked against the
correction, and multiplication preservation is checked on all input basis
pairs, including the diagonal.

## Evidence

The Lean result uses the existing `IsEvolutionAlgebra` predicate, which
requires an actual basis, and `Annihilator.square` for the span of all pair
products. The theorem constructs $E$ as $I\to K$ for a finite index type
$I$, with the ambient product and embedding as bilinear and linear maps.
The source theorem covers the field and input-space universes independently.

## Triage

| Statement | Status | Evidence |
| --- | --- | --- |
| Every commutative bilinear product in dimension $n\ge5$ over any field admits the displayed envelope. | Proved | Lean theorem `EvolutionEnvelopeBound.result` |
| The triangular bound is unattainable in this range. | Proved | The constructed envelope bounds the minimum from above. |
| Attainment in smaller dimensions, uniqueness and the infinite-dimensional extension. | Outside this result | These require separate arguments. |

### What the settlement shows

The strict inequality comes from adapting the input basis to a relation
among cross products. A zero pair removes one term. Two disjoint opposite
pairs take one shared term after correction. The proof uses no division
by two in the field. The published formula remains applicable and now yields
a strict bound on its minimum in the stated range.
