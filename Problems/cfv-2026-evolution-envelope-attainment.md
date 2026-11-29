---
slug: cfv-2026-evolution-envelope-attainment
bibkey: costoya2026commutative
doi: 10.48550/arXiv.2609.32784
url: https://arxiv.org/html/2609.32784v1#S3.Thmtheorem7
triage: theorem
motivation_gids:
  - D5/S3/QuadraticForms/EvolutionAlgebras/EvolutionEnvelopeBound.result
---

# Evolution-envelope attainment in dimensions at least four

## Problem

Costoya, Fernández Ouaridi and Viruel ask in Question 3.7,
“Fixed a field 𝔽. Is there any $n$-dimensional commutative algebra $A$ such that
$\operatorname{edim}(A)=n(n+1)/2$?” Survey Question 42 begins,
“Is the upper bound $n(n+1)/2$ for the minimal dimension of an evolution algebra
containing a given $n$-dimensional commutative algebra as an ideal attained?”
[Question 3.7](https://arxiv.org/html/2609.32784v1#S3.Thmtheorem7) ·
[Survey Question 42](https://arxiv.org/html/2610.22248v1#Thmquestion42)

For every field $K$, every integer $n\ge4$, and every $n$-dimensional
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
This settles the attainment question for $n\ge4$ over every field, including
characteristic two. In dimension four every commutative bilinear product over
any field admits an envelope of dimension at most nine. Attainment in dimensions
below four, uniqueness of minimal envelopes and the infinite-dimensional
question are outside this result.

## Motivation

Corollary 3.6 gives $\operatorname{edim}(A)=n+\varepsilon(A)$, where
$\varepsilon(A)$ is the minimum number of off-diagonal form terms over
**all** choices of basis of $A$. A strict saving for one suitably chosen
basis therefore suffices. The formal target
`D5/S3/QuadraticForms/EvolutionAlgebras/EvolutionEnvelopeBound.result`
constructs the envelope directly. [Theorem 3.5 and Corollary 3.6](https://arxiv.org/html/2609.32784v1#S3.Thmtheorem5)

## Gap

The source paper gives the triangular upper bound and asks about its
attainment. The survey also lists attainment as a question. The bounded
screen of the two source texts, related arXiv literature, D5 and Problems,
and GitHub issue and pull-request records found no published exact answer
for all fields and all $n\ge5$. The dimension-four literature screen found
finite-field results for field multiplication but no exact bound for all
commutative bilinear products over arbitrary fields. The binary dimension-four
case is included in the universal four-dimensional bound.
[#35587](https://github.com/the-omega-institute/trureturing/issues/35587) ·
[#35599](https://github.com/the-omega-institute/trureturing/issues/35599) ·
[#35594](https://github.com/the-omega-institute/trureturing/issues/35594) ·
[Finite-field ranks](https://arxiv.org/pdf/1912.06627v3#page=23)

Azoff's rank-one generation and reflexivity result, restated in de Seguins
Pazzis, *Range-compatible homomorphisms over fields with two elements*,
Proposition 7.4, identifies rank-one generation of a matrix space with
reflexivity of its trace-orthogonal complement over a general field.
The envelope bound here follows from a basis adapted to an independent zero
product or opposite products and from the off-diagonal envelope construction.
[Proposition 7.4](https://arxiv.org/html/1407.4077v1#S7.Thmtheo4)

## Route

### Dimensions at least five

Split $A=U\oplus W$ with $\dim U=2$ and $\dim W=n-2$ and choose a basis
$e_0,e_1$ of $U$. The linear map $(w_0,w_1)\mapsto
\mu(e_0,w_0)+\mu(e_1,w_1)$ from $W\oplus W$ to $A$ has a nonzero kernel
because $2(n-2)>n$.

For a dependent nonzero kernel pair, the relation gives a zero cross product
between nonzero vectors of $U$ and $W$. Include those vectors in a basis and
omit their off-diagonal term. For an independent kernel pair, include
$e_0,e_1,w_0,w_1$ in a basis. The products at the disjoint pairs
$(e_0,w_0)$ and $(e_1,w_1)$ are opposite.

### Dimension four

An independent zero-product pair already suffices. Otherwise, for each
nonzero $v$, the kernel of left multiplication $L_v$ is contained in $Kv$.
Hence $\operatorname{rank} L_v\ge3$.

If some $L_v$ is invertible, choose $u$ independent of $v$, put
$U=\operatorname{span}_K\{u,v\}$, and define $T=L_v^{-1}L_u$.
Suppose that $x$ and $Tx$ have dependent images in $A/U$ for every $x$.
For any $w\in U$, taking the difference of the images of $T(x+w)$ and
$Tx$ puts the image of $Tw$ in the line of the image of $x$. Taking two
independent quotient directions gives $T(U)\subseteq U$. The induced
quotient endomorphism preserves every line, so it equals $\lambda I$.
Then $L_{u-\lambda v}$ has image in $L_v(U)$ and rank at most two,
contradicting the rank bound for the nonzero vector $u-\lambda v$.
Consequently some $x$ and $Tx$ have independent images in $A/U$. The
four vectors $u,v,x,-Tx$ are independent and satisfy
$\mu(u,x)+\mu(v,-Tx)=0$.

If no $L_v$ is invertible, each nonzero $v$ has a nonzero kernel contained
in $Kv$, giving $\mu(v,v)=0$ for every $v$, including zero. Choose a nonzero
linear relation among the six mixed products of a basis $e_0,e_1,e_2,e_3$
and reorder the basis so that the coefficient $a$ of $\mu(e_0,e_1)$ is
nonzero. Write its other coefficients $b,c,d,e,f$ in pair order
$02,03,12,13,23$. With

$$
x=e_0+(d/a)e_2+(e/a)e_3,\qquad y=ae_1+be_2+ce_3,\qquad
g=f-(d/a)c-(e/a)b,
$$

bilinearity and vanishing squares give
$\mu(x,y)+g\mu(e_2,e_3)=0$. Since $x,y$ are independent, the assumption
of nonzero independent products implies $g\ne0$. The vectors
$x,e_2,y,ge_3$ are independent by their basis coordinates, producing two
disjoint opposite products.

### Envelope construction for both ranges

Extend the independent vectors to a basis. For a zero-product pair omit its
term. For opposite products of two disjoint pairs of four independent vectors,
a single linear form $\ell$ with values $1,1,1,-1$ on these four vectors
represents both products via $\ell(x)\ell(y)$ times the first of them.
Subtract this term and use one ordinary form for each remaining pair in the
residual. This uses at most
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

An $n$-dimensional commutative algebra over any field with $n\ge4$ and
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
| Every commutative bilinear product in dimension $n\ge4$ over any field admits the displayed envelope. | Proved | Lean theorem `EvolutionEnvelopeBound.result` |
| The triangular bound is unattainable in this range. | Proved | The constructed envelope bounds the minimum from above. |
| Attainment in smaller dimensions, uniqueness and the infinite-dimensional extension. | Outside this result | These require separate arguments. |

### What the settlement shows

The strict inequality comes from adapting the input basis to an independent
zero product or disjoint opposite products. The rank and mixed-product
arguments supply this alternative in dimension four, and the cross-product
kernel supplies it in higher dimensions. A zero pair removes one term. Two
disjoint opposite pairs take one shared term after correction. The proof uses no division
by two in the field. The published formula remains applicable and now yields
a strict bound on its minimum in the stated range.

## ASSUMED-UNVERIFIED

Literature completeness and priority beyond the searched scope are
unverified.
