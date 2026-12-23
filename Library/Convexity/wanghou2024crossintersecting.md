---
bibkey: wanghou2024crossintersecting
authors: Hongkui Wang, Xinmin Hou
year: 2024
title: The maximal sum of sizes of cross intersecting families for multisets
doi: 10.48550/arXiv.2411.02960
url: https://arxiv.org/abs/2411.02960v1
claim: "Problem 5.4 asks for the maximum cross-t-intersecting k-multiset family product and whether the squared star size is a universal upper bound."
strata_touched:
  - D5/S3/Combinatorics/SetFamily/WangHouProductRefutation
  - D5/S3/Combinatorics/SetFamily/WangHouTwoLabels
license: citation-only
triage: anchor
---

# Wang–Hou Problem 5.4 on three labels

## Locator

[arXiv version 1](https://arxiv.org/abs/2411.02960v1) · [arXiv DOI](https://doi.org/10.48550/arXiv.2411.02960)

Problem 5.4 asks for the maximum product of the sizes of two
cross-$t$-intersecting families of $k$-multisets on $n$ labels. It also asks
whether the product is always at most $\binom{n+k-t-1}{k-t}^2$, the square of
the size of a $t$-star. Here a $t$-star consists of all $k$-multisets containing
a fixed $t$-multiset, with multiplicities. [Wang–Hou, arXiv:2411.02960v1, pp. 3 and 10](https://arxiv.org/pdf/2411.02960v1#page=10)

The three-label case becomes a distance problem on the integer points of a
triangle. The proof uses convex box slices and a log-concave bound on their
cardinalities.

## Exact maximum and all optimizers

Let $0\le t\le k$ be integers. A $k$-multiset on three labels is a vector
$a\in\mathbb Z_{\ge0}^3$ with $\sum_i a_i=k$. Let $A$ and $B$ be families of
these vectors such that $\sum_i\min(a_i,b_i)\ge t$ for every $a\in A$ and
$b\in B$. Write $d=k-t$ and $m=\min(k,\lfloor3d/2\rfloor)$. The maximum product is

$$
\left[\binom{m+2}{2}-3\binom{m-d+1}{2}\right]^2,
$$

where $\binom{u}{2}=0$ for integers $u<2$. Write $S$ for the expression inside
the square brackets.

Equality holds exactly when $A=B$ and their common family is

$$
\{a\in\mathbb Z_{\ge0}^3:\ \textstyle\sum_i a_i=k,\quad
  \ell_i\le a_i\le\ell_i+d\quad(1\le i\le3)\},
$$

where $\ell\in\mathbb Z_{\ge0}^3$ satisfies

$$
k-\sum_i\ell_i\in
\{\min(k,\lfloor3d/2\rfloor),\ \min(k,\lceil3d/2\rceil)\}.
$$

At $t=0$ the optimizer is the pair of full universes. At $t=k$ the optimizers
are the common singletons, including the pair whose single member is the
empty multiset when $k=0$. When $d=1$ the maximum is $9$. Slice level $1$
gives the three one-copy extensions of a fixed $(k-1)$-multiset. Level $2$,
available when $k\ge2$, gives the three one-copy deletions from a fixed
$(k+1)$-multiset containing every label.

## Proof

The deficit in a cross intersection is

$$
k-\sum_i\min(a_i,b_i)
=\tfrac12\sum_i|a_i-b_i|
=\max_i|a_i-b_i|.
$$

The differences sum to zero. If any difference is nonzero, one sign occurs
in exactly one coordinate, and the absolute difference there equals the
sum of the absolute differences of the other sign. Thus the cross condition
is a coordinatewise distance bound of $d$. For nonempty families let
$L_i,U_i$ and $L'_i,U'_i$ be their respective coordinate minima and maxima.
The distance bound is equivalent to $U_i-L'_i\le d$ and $U'_i-L_i\le d$ for
every $i$. Adding these inequalities gives $W+V\le6d$, where $W$ and $V$
are the sums of the coordinate widths of $A$ and $B$.

### Counting a slice of the coordinate box

For one family write $w_i=U_i-L_i$, $W=\sum_i w_i$, and
$s=k-\sum_i L_i$. The family lies in the translate by $L$ of the slice
$\sum_i x_i=s$, $0\le x_i\le w_i$. Attaining the maximum in coordinate $i$
forces $w_i\le s$. Attaining the minimum there forces $s\le W-w_i$.
Consequently two upper caps $w_i,w_j$ cannot both be exceeded, since
$s\le w_i+w_j$ by applying the second inequality to the remaining
coordinate. Counting nonnegative triples and subtracting the triples
exceeding each cap gives

$$
\begin{aligned}
N(w,s)&=\binom{s+2}{2}-\sum_i\binom{s-w_i+1}{2}\\
&=H(W)-(s-W/2)^2-\tfrac12\sum_i(w_i-W/3)^2,\qquad
H(x)=\frac{(x+3)^2+3}{12}.
\end{aligned}
$$

All three cap terms have $s\ge w_i$, so their polynomial expansions also
hold when $s=w_i$. At $W=3d$ the last penalty vanishes exactly when all
three widths equal $d$. Over integer $s\le k$, the middle penalty is
minimized precisely at the stated levels. Each level lies in $[d,2d]$,
since $k\ge d$. Thus the slice with widths $(d,d,d)$ attains every upper
and lower endpoint and has $S$ points at either maximizing level.
A nonnegative lower corner with the required sum exists, and any two
members of its full slice differ by at most $d$ in each coordinate.
Taking this slice on both sides therefore gives product $S^2>0$.
If either family is empty the product is zero.

### Comparing the two width sums

At $t=0$ all pairs of families are feasible, so the full universe on both
sides is the unique optimizer. This is the slice with $\ell=0$ and $d=k$.
At $t=k$ any cross pair of members must be identical, so nonempty families
must be equal singletons. These are exactly the slices with $d=0$.
Now take $0<t<k$ and nonempty families.

From $s\le k$ and the slice identity, either family with total width $x$
has cardinality at most

$$
F(x)=H(x)-\bigl(\max(x/2-k,0)\bigr)^2,\qquad 0\le x\le3k.
$$

On $[0,2k]$, $H$ is positive and strictly increasing, and
$(\log H)''=2(3-(x+3)^2)/((x+3)^2+3)^2<0$. On $[2k,3k]$, $F$ is a
strictly concave quadratic with derivative $k+\tfrac12-x/3\ge\tfrac12$.
It stays positive and is strictly log-concave there. The values and
first derivatives agree at $2k$, so $F$ is strictly increasing and
strictly log-concave on the full interval. Therefore

$$
|A||B|\le F(W)F(V)\le F((W+V)/2)^2\le F(3d)^2,
$$

with equality throughout requiring $W=V=3d$. When $3d$ is even or
$3d\ge2k$, the level $m$ realizes the penalty subtracted in $F(3d)$,
so $F(3d)=S$.

For odd $M=3d<2k$, put $L=M+3$. The central slice count is
$S=H(M)-1/4=L^2/12$. Order the widths with $W\le V$. If they do not
both equal $M$, then $W=M-r$ for an integer $r\ge1$, and $V\le M+r$.

- For $r=1$, a width sum indivisible by three gives a penalty
  $\tfrac12\sum_i(w_i-W/3)^2\ge1/3$. Indeed this penalty is one sixth
  of the sum of the squares of the three pairwise width differences,
  and at least two differences are nonzero integers. Applying this
  at $W=M-1$ and at $V=M+1$ gives bounds $(L^2-2L)/12$ and
  $(L^2+2L)/12$, respectively. The latter also bounds the second
  family if $V\le M$, since $H(V)\le H(M)\le(L^2+2L)/12$. The
  product is at most $(L^4-4L^2)/144<S^2$.
- For $r\ge2$, the product is at most $H(M-r)H(M+r)$ by monotonicity
  of $H$. The derivative of its logarithm with respect to $r$ is
  $(\log H)'(M+r)-(\log H)'(M-r)<0$ for $0<r<M$. Thus the product
  is at most $H(M-2)H(M+2)=(L^4-2L^2+49)/144<S^2$, since $L\ge6$.

Equality therefore forces both width sums to equal $3d$. Each family
then has size at most $S$, and product $S^2$ forces both sizes to equal
$S$. By the slice identity, each family fills its entire slice, has
all three widths equal to $d$, and has a maximizing slice level. Now
$U_i=L_i+d$ and $U'_i=L'_i+d$, so the cross endpoint inequalities give
$L_i\le L'_i\le L_i$ for every $i$. The families are the same full slice,
as claimed.

## Comparison with prior results

A three-label $t$-star has $\binom{d+2}{2}$ members. For $t\ge1$ and
$d\ge2$, the level $d+1$ is available because $k\ge d+1$ and $d+1\le2d$.
At widths $(d,d,d)$ it has $d-1$ more points than level $d$, whose size
is the star size. Hence the exact product strictly exceeds the star
square throughout this range.

On three labels at $t=1$ and every $k\ge3$, Meagher–Purdy's Theorem 1.3
gives the one-family maximum $\binom{k+2}{2}-3$ and the unique maximizing
family of all $k$-multisets using at least two labels. This is the slice
with $\ell=0$, $s=k$ and $d=k-1$. At $k=3$ it has seven members, so
taking it on both sides yields $49>36$. Their core-family example at
$(n,k,t)=(7,5,2)$ also refutes the universal star-square bound by taking
the $91$-member family twice, against a star of size $84$.
[Meagher–Purdy, Theorem 1.3](https://arxiv.org/pdf/1111.4493v1#page=2) ·
[§4](https://arxiv.org/pdf/1111.4493v1#page=6)

For $(n,k,t)=(3,2,1)$ the cross-product bound of $9$ follows from
Wang–Hou's sum bound of $6$. Equality requires both sizes to be $3$,
so their sum equality cases give precisely the pairs of identical stars
and the pair in which both families consist of all three pairs of distinct labels.
[Wang–Hou, Theorem 1.6](https://arxiv.org/pdf/2411.02960v1#page=3)

Kovačević's §7 gives the fixed-defect reformulation for one family. His
$A_3$ theorem corresponds to four labels. The construction (7.7)–(7.9)
recovers the box slices above with $m=3$, $K=k$, $D=d$. For a slice
level $s=k-\sum_i\ell_i$ in $[d,2d]$, use $q=s-d$ as the index of
$\mathcal C_q(T)$ and set $p=d-q=2d-s$ and $T_i=\ell_i+s-d$.
Then $|T|=k-d+2q$ and $q\le T_i\le k-p$. Writing $z=a-T$ gives
$\sum_i z_i=p-q$. The condition $|a\wedge T|\ge k-d+q$ is equivalent
to the positive and negative masses of $z$ being at most $p$ and $q$,
respectively. For a triple of this sum, these mass bounds are equivalent
to $-q\le z_i\le p$ for each $i$. Indeed, whenever both signs occur, one
mass is a single coordinate magnitude and the sum fixes the other mass.
When only one sign occurs, the sum alone gives the bounds. Translating
back gives exactly $\ell_i\le a_i\le\ell_i+d$.
[Kovačević, Theorem 1.1 and §7](https://arxiv.org/pdf/2607.21037v1#page=19)

Kovačević–Tan's planar anticodes give the sharp one-family size when
$k\ge\lfloor3d/2\rfloor$. Translating the affine sum-$k$ lattice to $A_2$
and deleting a coordinate gives their metric $d_a$ on $\mathbb Z^2$.
For $r\ge1$, their Theorems 9 and 11 give codes of minimum distance
greater than $d$ and reciprocal density $|S_2(r,r)|$ for $d=2r$ and
$|S_2(r,r-1)|$ for $d=2r-1$. Every translate of a diameter-$d$ anticode can
contain at most one codeword. Averaging over translations bounds the
anticode's size by the reciprocal code density. Lemma 1 gives these
sizes as $3r(r+1)+1$ and $3r^2$, respectively, with $d=0$ also immediate
from the singleton. At $s=\lfloor3d/2\rfloor$, deletion of a coordinate
from $z=a-T$ identifies the full slice with the corresponding $S_2(p,q)$
by the reconstruction in Kovačević's Lemma 7.3. A nonnegative lower
corner of sum $k-s$ realizes this size in the multiset layer.
[Kovačević–Tan, Theorem 4 and Lemma 1](https://arxiv.org/pdf/1612.08837v5#page=5) ·
[Theorem 9](https://arxiv.org/pdf/1612.08837v5#page=7) ·
[Theorem 11](https://arxiv.org/pdf/1612.08837v5#page=8) ·
[Kovačević, Lemma 7.3](https://arxiv.org/pdf/2607.21037v1#page=19)

For ordinary $k$-element sets on $N$ points, Tanaka–Tokushige prove the
sharp cross-$2$ product bound at $N\ge3(k-1)$ for $k\ge2$. The
equal-uniformity case of Bao–Ji gives the sharp cross-$t$ product bound
for ordinary sets when $3\le t\le k$ and $N\ge(t+1)(k-t+1)$.
[Tanaka–Tokushige, Theorem 2](https://arxiv.org/pdf/2503.14844v2) · [Bao–Ji, Theorem 1.9](https://arxiv.org/pdf/2510.11724v1#page=4)

Draft PR #37794 gives the earlier exact two-label result $(d+1)^2$,
with optimizers consisting of the same full interval of $d+1$
first-label counts on both sides. It also gives a seven-label witness
from the published Meagher–Purdy construction.
[Pinned dossier for #37794](https://github.com/the-omega-institute/trureturing/blob/27f29e3872b0fcbb79651253c60f76e85e018cef/Problems/wang-hou-2024-problem-5-4.md)

The result above gives a uniform upper bound for every three-label
cross pair throughout $0\le t\le k$. It also classifies the maximizing
ordered pairs, each of which has the same full slice on both sides.
Literature priority for the cross-product bound and equality classification
is unverified. The maximum for general $n,k,t$ remains open.

## Source verification for the two-label case

The verified source is arXiv:2411.02960v1, submitted 5 November 2024.
Section 1, p. 3 defines the cardinality and intersection of multisets,
and §5, p. 10 presents Problem 5.4. Its first sentence asks for the maximum
product and its second asks for the universal star-square inequality.
The question imposes no large-ground-set restriction.

[Versioned PDF](https://arxiv.org/pdf/2411.02960v1)

The preprint PDF SHA-256 is
`1796868559c7b405220f4be7b5b10743e3b27bcc782f0a388139611553dde307`.
A separate journal version was not verified. The source cites the earlier
Meagher–Purdy and Füredi–Gerbner–Vizer multiset intersection papers as
[16], [17] and [12].

[Problem dossier](../../Problems/wang-hou-2024-problem-5-4.md)
