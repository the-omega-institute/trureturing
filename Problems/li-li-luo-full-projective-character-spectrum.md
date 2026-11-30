---
slug: li-li-luo-full-projective-character-spectrum
bibkey: li2026extremal
doi: null
url: https://arxiv.org/html/2610.42006v1#S5.Thmtheorem1
triage: theorem
motivation_gids:
  - D5/S3/Observer/Linear/ObservationRankSubmodularity.observation_rank_submodularity
  - D5/S3/Combinatorics/Orthogonality/GaussianSubspaceCount.dimension_card
---

# Li–Li–Luo Problem 5.1 — full projective character spectra

## Problem

Shitao Li, Yang Li and Gaojun Luo, *Extremal character spectra of finite
projective systems*, arXiv:2610.42006v1, Problem 5.1, ask:

> Prove or disprove Conjecture 1 in the remaining range $2\leq r\leq k-2$.
> Equivalently, determine whether an $r$-FCS projective system of rank $k$
> and total multiplicity $n$ can exist when $n-r+1\geq 2^{k-r+1}$.
> In particular, can such a system exist outside the common-flat
> configuration described in Proposition 3.3?

Conjecture 1 states that for $1\le r\le k\le n$ an $r$-FCS projective
$[n,k]$ system exists if and only if

$$n-r+1<2^{k-r+1}.$$

Here $q$ is any prime power. The projective system is a spanning multiset
in $\operatorname{PG}(k-1,q)$ of total multiplicity $n$, with positive
integer multiplicities on its support. Its character on a flat is the
sum of those multiplicities on the flat. Fullness means that the character
spectrum on codimension-$r$ flats is $\{0,1,\ldots,n-r\}$, equivalently
that its complementary spectrum is $\{r,r+1,\ldots,n\}$.
[Problem 5.1](https://arxiv.org/html/2610.42006v1#S5.Thmtheorem1) ·
[Conjecture 1](https://arxiv.org/html/2610.42006v1#Thmconjecture1) ·
[Preregistration #36788](https://github.com/the-omega-institute/trureturing/issues/36788)

## Motivation

The repository's observation-rank submodularity theorem uses the
finite-dimensional subspace sum/intersection dimension identity. The
Gaussian-subspace count enumerates the actual binary submodule lattice
by independent frames. These frozen modules supply related rank geometry
for the present weighted incidence question. The proof below uses the
dimension identity and finite spanning families of occurrences for any
field, with no enumeration of the entire Grassmannian.
[ObservationRankSubmodularity.lean](../D5/S3/Observer/Linear/ObservationRankSubmodularity.lean) ·
[GaussianSubspaceCount.lean](../D5/S3/Combinatorics/Orthogonality/GaussianSubspaceCount.lean)

## Gap

Theorem 1.2(i) gives sufficiency by lifting an ordinary full weight
spectrum code. Proposition 3.3 gives necessity if a common projective
$(k-r)$-flat contains all but $r-1$ occurrences and all complementary
characters are realized by its hyperplanes. Remark 3.4 also proves
necessity for $(k,r)=(4,2)$ without that hypothesis. The general problem
requires a bound for arbitrary spanning multisets with unrestricted
choices of realizing flats. Merely knowing that a high-mass flat exists
does not establish the common-flat realization hypothesis.
[Theorem 1.2](https://arxiv.org/html/2610.42006v1#S1.Thmtheorem2) ·
[Proposition 3.3](https://arxiv.org/html/2610.42006v1#S3.Thmtheorem3) ·
[Remark 3.4](https://arxiv.org/html/2610.42006v1#S3.Thmtheorem4)

## Route

**Necessity by descending rank.** Work in the vector space $E=\mathbb F_q^k$.
Choose a nonzero representative $x_i$ of each labeled point occurrence,
$1\le i\le n$, repeating representatives for multiplicities. Their span
is $E$. All dimensions below are vector-space dimensions, so a
codimension-$r$ projective flat corresponds to a vector subspace of
dimension $d=k-r$, including $\{0\}$ when $d=0$. Write $N=n-r$, and for
every subspace $U\le E$ set

$$w(U)=|\{i:x_i\in U\}|.$$

We call $U$ supported if $U=\operatorname{span}\{x_i:x_i\in U\}$.
For every $U$, the images of the occurrences outside $U$ span $E/U$,
because the images of all occurrences span it and the other images are
zero. In particular,

$$n-w(U)\ge k-\dim U.$$

Thus every $d$-dimensional subspace has mass at most $N$, and fullness
supplies a $d$-dimensional subspace $H$ with $w(H)=N$. Let $H_0$ be the
span of the occurrences in $H$. Then $H_0\subseteq H$ and $w(H_0)=N$,
since every occurrence in $H$ belongs to its span. Applying the quotient
bound to $H_0$ gives $r=n-N\ge k-\dim H_0$, hence
$\dim H_0\ge k-r=d=\dim H$. Therefore $H_0=H$ and $H$ is supported.

Suppose now that $V\subseteq H$ is supported, $e=\dim V>0$ and $m=w(V)$.
As $V$ is supported, it contains at least $e$ occurrences, so
$1\le e\le m\le N$. Fullness supplies a $d$-dimensional subspace $F$
with $w(F)=m-1$. Put $h=\dim(V\cap F)$. If $h=e$, then $V\subseteq F$,
which contradicts $w(F)<w(V)$. Consequently $0\le h\le e-1$.

By the dimension formula,

$$\dim(V+F)=e+d-h.$$

The quotient bound for $V+F$ shows that there are at least
$k-(e+d-h)=r-e+h$ occurrences outside $V+F$, and hence at least that
many outside $V\cup F$. Since $V+F\subseteq E$, this bound is
nonnegative. Among the $n-m$ indices outside $V$, at most

$$n-m-(r-e+h)=N-m+e-h$$

belong to $F$. Splitting the occurrences in $F$ according to membership
in $V$ yields

$$w(V\cap F)\ge (m-1)-(N-m+e-h)=2m-N-1-e+h.$$

All inequalities involving differences here are inequalities of integers.
Let $W=\operatorname{span}\{x_i:x_i\in V\cap F\}$ and $h'=\dim W$.
Then $W\subseteq V\cap F$, $w(W)=w(V\cap F)$ and $0\le h'\le h\le e-1$.
Starting with $W$, extend its span by $e-1-h'$ occurrences from $V$,
each outside the span reached so far. At each step before dimension
$e-1$ is reached, such an occurrence exists because the occurrences in
$V$ span $V$. Each step raises the dimension by one and the mass by at
least one, counting the index chosen at that step. The resulting
subspace $V'\subseteq V$ is supported, has dimension $e-1$, and satisfies

$$\begin{aligned}
w(V')&\ge w(W)+e-h'-1\\
&\ge 2m-N-2+h-h'\\
&\ge 2m-N-2.
\end{aligned}$$

In terms of the deficit $\Delta(U)=N-w(U)$ for subspaces of $H$,
this gives $\Delta(V')\le 2\Delta(V)+2$. Repeated application starting
with $H$ constructs supported subspaces $V_j\subseteq H$ of dimension
$d-j$ for $0\le j\le d$, with $V_0=H$. Since $\Delta(V_0)=0$, induction
gives

$$\Delta(V_j)\le 2^{j+1}-2.$$

Indeed, the bound at $j=0$ is $0$, and doubling the bound and adding
two gives $2^{j+2}-2$. At $j=d$ the subspace is $\{0\}$, whose mass is
zero because all representatives are nonzero. Therefore

$$N=\Delta(\{0\})\le 2^{d+1}-2,$$

or $n-r+1<2^{k-r+1}$. This includes $d=0$ (the initial $H$ is already
the zero subspace). No conditions on the locations of the flats realizing
the masses were used beyond fullness.

**Existence and budget formulation.** Theorem 1.2(i) of the source
establishes existence for every prime power $q$ and every integer
$1\le r\le k\le n$ satisfying this strict inequality. Its construction
uses Proposition 3.2 with a rank-$k-r+1$ ordinary FCS system of size
$n-r+1$, whose existence follows from Theorem 2.2, and adds $r-1$
independent points in a complementary summand. Together with the
necessity proof this gives the entire criterion in Conjecture 1, including
the range of Problem 5.1. Also, if a spanning system of size $s\le n$
attains the budget bound $L_r(n,k,q)=n-r+1$, then its spectrum cardinality
is at most $s-r+1$. Equality therefore forces $s=n$ and fullness, so
the equivalent budget statement in Conjecture 1 follows as well.
[Theorem 1.2(i)](https://arxiv.org/html/2610.42006v1#S1.Thmtheorem2) ·
[Proposition 3.2](https://arxiv.org/html/2610.42006v1#S3.Thmtheorem2) ·
[Theorem 2.2](https://arxiv.org/html/2610.42006v1#S2.Thmtheorem2)

## Falsifier

A spanning multiset of nonzero projective point occurrences with
$n-r+1\ge 2^{k-r+1}$ and every mass from $0$ to $n-r$ on vector
subspaces of dimension $k-r$ would refute necessity. The descending-rank
proof would fail if a supported $e$-dimensional $V\subseteq H$ of
positive dimension could admit fullness yet have no supported
$(e-1)$-dimensional subspace of mass at least $2w(V)-N-2$.

## Evidence

For a boundary witness, give the first $d+1$ coordinate directions
multiplicities $1,2,\ldots,2^d$ (successive powers of two) and the other
$r-1$ coordinate directions multiplicity one. The system spans and has
$n=2^{d+1}-2+r$. Every integer from $0$ to $N=2^{d+1}-2$ is the
sum of a proper subset of the first $d+1$ multiplicities. Take the
hyperplane in their span defined by a linear functional with coefficient
zero on the selected coordinates and one on the other coordinates.
It has dimension $d$, contains exactly the selected basis directions
and contains none of the $r-1$ additional directions. This construction
works also for $d=0$ and every prime power.

Direct checks over the prime fields below enumerated only the
$d$-dimensional subspaces of each fixed witness. Specifically, for
each increasing list of $d$ pivot columns, enumerate all field values
in the nonpivot entries to the right of each row's pivot in a reduced
row echelon matrix. Form the set of its row combinations and sum the
weights of the coordinate representatives in that set. Duplicate
subspaces were checked absent. Every reported interval was attained
exactly. The first excluded $n$ column is derived from the necessity
bound, including the registered $q=2,k=4,r=2,n=9$ instance.

| $q$ | $k$ | $r$ | $d$ | Witness $n$ | Subspaces checked | Distinct masses | First excluded $n$ |
| ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: |
| 2 | 3 | 3 | 0 | 3 | 1 | $0$ | 4 |
| 2 | 2 | 1 | 1 | 3 | 3 | $0,1,2$ | 4 |
| 2 | 3 | 2 | 1 | 4 | 7 | $0,1,2$ | 5 |
| 2 | 4 | 2 | 2 | 8 | 35 | $0,1,\ldots,6$ | 9 |
| 3 | 4 | 2 | 2 | 8 | 130 | $0,1,\ldots,6$ | 9 |
| 2 | 5 | 2 | 3 | 16 | 155 | $0,1,\ldots,14$ | 17 |
| 2 | 6 | 2 | 4 | 32 | 651 | $0,1,\ldots,30$ | 33 |

The successive bounds on the deficits for $d=4$ are $0,2,6,14,30$.
For $d=2$, the terminal bound is $N\le6$, giving the predicted
nonexistence of the registered example with $N=7$. The source itself
settles this rank pair in Remark 3.4. These checks enumerate fixed
systems only, without a census of binary multisets of length nine.
[Remark 3.4](https://arxiv.org/html/2610.42006v1#S3.Thmtheorem4)

## Triage

Theorem-level candidate, Tier 1. Stage A mathematical assessment for
the route supplied after registration in #36788 is that the full
quantified necessity argument is substantive. Its descent uses a new
realizing flat at each step with no common-flat assumption. The source
already supplies the converse, yielding a prospective proof of the
whole criterion in Problem 5.1. This is a prose proof with fixed-instance
computational checks. Formal Stage A (exact Lean statement and targeted
build), mirror review, registration and freezing are pending.
[Preregistered problem](https://github.com/the-omega-institute/trureturing/issues/36788) ·
[Literature note](../Library/FiniteGeometry/li2026extremal.md)

## ASSUMED-UNVERIFIED

The ordinary mathematical argument above has yet to receive Lean kernel
verification and independent formal review. The source sufficiency
theorem is cited on its original hypotheses. The literature search in
the companion note has bounded coverage, including the authors' arXiv
version history and recent related papers. Global priority and the absence
of a proof in every other venue remain unverified.
