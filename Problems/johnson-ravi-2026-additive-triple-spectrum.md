---
slug: johnson-ravi-2026-additive-triple-spectrum
bibkey: johnson2026additive
doi: null
url: https://arxiv.org/html/2611.37848v1#S7.Thmtheorem6
triage: theorem
motivation_gids:
  - D5/S3/Arith/Additive/SidonSet
---

# Additive triple counts for disjoint affine flats

## Problem

The paper takes $V=\mathbb F_3^n$ with integer $n\ge1$ and $N=3^n$.
For integers $1\le s,t\le N$ and $k\ge1$, determine the values of

$$
r(A,B,B)=\bigl|\{(a,b,b')\in A\times B\times B:a+b=b'\}\bigr|
$$

with $|A|=s$, $|B|=t$, and $B$ the union of at most $k$ pairwise disjoint
affine flats of possibly different dimensions. The triples are ordered and
their entries may coincide. Every $b=b'$ contributes at the shift $0$ when
$0\in A$. [Paper §1](https://arxiv.org/html/2611.37848v1#S1) ·
[Problem 7.6](https://arxiv.org/html/2611.37848v1#S7.Thmtheorem6) ·
[Library note](../Library/FiniteGeometry/johnson2026additive.md) ·
[Issue #36655](https://github.com/the-omega-institute/trureturing/issues/36655)

## Motivation

For a fixed $B$, the weight $w_B(a)=|\{(b,b')\in B^2:b'-b=a\}|$ gives
$r(A,B,B)=\sum_{a\in A}w_B(a)$. The paper uses the special case of Sidon
sets, where each nonzero ordered difference has weight at most one. The
repository's Sidon result uses the related ordered-difference count for a
cardinality bound on subsets of a natural-number interval.
[Paper §7.2.2](https://arxiv.org/html/2611.37848v1#S7.SS2.SSS2) ·
[SidonSet.lean](../D5/S3/Arith/Additive/SidonSet.lean) ·
[DifferenceWeights.lean](../D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.lean)

## Gap

For $B=\bigsqcup_i(b_i+U_i)$, the contribution from the ordered component
pair $(i,j)$ is $|U_i\cap U_j|$ at each shift in
$(b_j-b_i)+(U_i+U_j)$. Indeed, the map $(u,v)\mapsto v-u$ from
$U_i\times U_j$ has image $U_i+U_j$ and kernel the diagonal copy of
$U_i\cap U_j$. The weights add where these cosets overlap. All the cosets
come from one family of offsets and directions. For example,
$(b_j-b_i)+(b_h-b_j)=b_h-b_i$ links the offsets for three components.
Each component pair gives a count on its own coset. The spectrum depends
on which of those cosets meet at the same shifts in the shared configuration.

## Route

For each dimension list $d=(d_1,\ldots,d_\ell)$ with $1\le\ell\le k$,
$0\le d_i\le n$ and $\sum_i 3^{d_i}=t$, use the vector space

$$
E=\left(\bigoplus_{i=1}^{\ell}\mathbb F_3^{d_i}\right)\oplus\mathbb F_3^{\ell-1},
\qquad D=\dim E=\sum_i d_i+\ell-1.
$$

In $E$, form $T$ from the $\ell$ coordinate flats, translating the first by
$0$ and each other flat by its own basis vector in the last summand. Every
configuration of the prescribed dimensions is a translate of $L(T)$ for
a linear map $L:E\to V$ injective on $T$. To construct $L$, send the
direction bases to bases of the $U_i$ and the offset basis vectors to
$b_i-b_1$. Conversely, injectivity on $T$ preserves each direction dimension
and keeps the image flats disjoint.
[FlatTemplate.lean](../D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate.lean)

Take a partition $\pi$ of $\Delta=T-T$ with $\{0\}$ as one block. Let $Q$
be the within-block rows $x-y$ for $x,y\in\Delta$ in the same block.
Choose one representative $x_C$ per block and let $P$ index the ordered
pairs $(C,C')$ of distinct blocks. Set $r(J)$ to the dimension of the span
in $E$ of $Q$ and the rows $x_C-x_{C'}$ with $(C,C')\in J$. The number of
linear maps with exactly the prescribed equalities on $\Delta$ is

$$
R_n(\pi)=\sum_{J\subseteq P}(-1)^{|J|}3^{n(D-r(J))}.
$$

Annihilating the rows of rank $r(J)$ leaves $D-r(J)$ free domain dimensions.
Inclusion–exclusion excludes every collision between distinct blocks.
The opposite orientations in $P$ encode the same event, and the indexed
inclusion–exclusion sum still counts maps exactly. Thus $R_n(\pi)>0$ tests
joint realizability. The singleton condition at $0$ then makes every
realizing map injective on $T$, since equality of images of distinct points
would put their nonzero difference in the zero block.
[CollisionCount.lean](../D5/S3/Combinatorics/AdditiveTripleSpectrum/CollisionCount.lean)

For each admissible partition, put $m=|\pi|$ and
$W_C=\sum_{x\in C}w_T(x)$. Each block contributes one distinct shift of
weight $W_C$, and the remaining $N-m$ shifts have weight zero. The value
$z$ occurs if and only if some dimension list and admissible partition have

$$
[X^sY^z]\,(1+X)^{N-m}\prod_{C\in\pi}(1+XY^{W_C})>0.
$$

Each block can be chosen once. Equivalently, choose a subset of blocks and
enough distinct shifts outside the support to make the total selection
size $s$. For a realizing map this gives an actual set $A$, and the image
of $T$ gives an actual $B$. In the other direction every allowed $B$ induces
such a partition and every $A$ gives such a selection. The current Lean
theorem `exists_tripleCount_iff_partitionRealizes` states the rank and
bounded-sum form for `Finset` inputs with $t>0$ and allows $n=0$. In that
dimension the paper's size bounds give $s=t=1$, so $A=B=\{0\}$ and the
only count is $1$. The coefficient display expresses the same selection
rule using the separately formalized coefficient lemma.
[General equivalence](../D5/S3/Combinatorics/AdditiveTripleSpectrum/SpectrumFormula.lean) ·
[Coefficient lemma](../D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights.lean)

## Falsifier

An attainable count missing from the criterion, or a positive coefficient
for a rank-feasible partition with singleton zero whose count cannot be
realized, would refute the equivalence. The example below tests both
directions. In particular, $5$ and $8$ are absent and $9$ and $12$ are present.

## Evidence

### One flat

Proposition 7.2 gives the values $jt$, where $t=3^d$ and
$\max(0,s-(N-t))\le j\le\min(s,t)$, for a $d$-dimensional subspace $U$.
For a flat $b+U$ the same formula follows by translation. Precisely the
$t$ shifts in $U$ have weight $t$, so $j$ counts the selected shifts in
$U$. A single flat is possible precisely at the sizes $3^d$ with
$0\le d\le n$. [Proposition 7.2](https://arxiv.org/html/2611.37848v1#S7.Thmtheorem2) ·
[Lean translation identity](../D5/S3/Combinatorics/AdditiveTripleSpectrum/WeightPushforward.lean)

### Two flats

For a nonnegative integer $n$, the Lean theorem `twoFlat_dimensions_iff`
characterizes the integer triples $(i,u,w)$ realizable as
$(\dim(U\cap W),\dim U,\dim W)$ for disjoint affine flats with directions
$U,W\le V$. The sharp conditions are

$$
0\le i\le \min(u,w),\qquad u+w-i<n.
$$

After translation the flats are $U$ and $b+W$. They are disjoint exactly
when $b\notin U+W$, so $D=\dim(U+W)=u+w-i$ must be strictly less than $n$.
Conversely, index the coordinate basis from $0$ to $n-1$. Let $U$ be spanned
by indices in $[0,u)$ and $W$ by indices in $[u-i,D)$. Their common
indices are $[u-i,u)$, and taking $b=e_D$ separates the flats. When $n=0$
there is no feasible dimension triple.
[Dimension realizability](../D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlatParameters.lean#L60) ·
[Offset disjointness](../D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.lean#L147)

Write $S=U+W$, $I=U\cap W$, $p=3^u$, $q=3^w$, $c=3^i$, and
$h=3^{u+w-i}$. The two cross cosets $b+S$ and $-b+S$ are disjoint from
each other and from $S$ because $b\notin S$ and the field has characteristic
three. Each cross shift has $c$ ordered representations from its own
orientation.

| Shifts | Weight | Capacity |
| --- | ---: | ---: |
| $U\cap W$ | $p+q$ | $c$ |
| $U\setminus W$ | $p$ | $p-c$ |
| $W\setminus U$ | $q$ | $q-c$ |
| $(b+S)\cup(-b+S)$ | $c$ | $2h$ |
| All remaining shifts | $0$ | $N-(p+q-c+2h)$ |

The Lean theorem `twoAffineFlats_tripleCount_iff` states that $z$ is
attainable with $|A|=s$ and $|B|=t$ for exactly two disjoint affine flats
if and only if a feasible triple $(i,u,w)$ satisfies $t=3^u+3^w$ and admits
nonnegative integer row selections $m_1,\ldots,m_5$. With each $m_j$ at
most its row's capacity, the selections must satisfy

$$
\sum_{j=1}^5 m_j=s,\qquad (p+q)m_1+pm_2+qm_3+cm_4=z.
$$

The rows may have zero capacity or equal numerical weights. Each row
counts its own distinct shifts. For at most two flats and $t>0$, also
include the one-flat values above.
[Exact two-flat spectrum](../D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlatParameters.lean#L135) ·
[Fixed-union selection theorem](../D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.lean#L445)

### Exact example with $s=2$, $t=6$, $n=3$, $k=2$

The dimension list must be $(1,1)$ because the only sum of at most two
powers of three equal to six is $3+3$. The parallel case has $c=3$, with
weights $6,3,0$ of capacities $3,6,18$. Choosing two shifts gives
$\{0,3,6,9,12\}$. The distinct-direction case has $c=1$, with
weights $6,3,1,0$ of capacities $1,4,18,4$. Choosing two shifts gives
$\{0,1,2,3,4,6,7,9\}$. Both cases exist. With coordinate vectors
$e_0,e_1,e_2$, take $U=\langle e_0\rangle$, $b=e_2$, and use
$W=\langle e_0\rangle$ or $W=\langle e_1\rangle$ respectively.

The exact spectrum is $\{0,1,2,3,4,6,7,9,12\}$. The Lean declaration
`atMostTwoAffineFlats_example_spectrum` checks this exact set for arbitrary
offsets with up to two flats, including the exclusion of a one-flat union of
size six.
[Example theorem](../D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.lean)

## Triage

Theorem. The finite rank and partition criterion determines every attainable
value for every input in Problem 7.6. Before feasibility checks, the number
of partitions with singleton zero is the Bell number $\mathrm{Bell}(|\Delta|-1)$.
The rank sum also runs over subsets of the ordered pairs of distinct blocks.
These search spaces can grow rapidly as the number of flat components and
the size of the difference set grow.

## ASSUMED-UNVERIFIED

A simple closed classification of all intervals and gaps for arbitrary $k$
remains unproved here. The one-flat formula comes from Proposition 7.2,
with the affine case obtained by the translation argument above. The
displayed specialization of the coefficient product is an ordinary
mathematical formulation of the Lean bounded-sum theorem.
