---
slug: beneteau-et-al-2026-apn-radical-partition
bibkey: beneteau2026walshspectra
doi: 10.48550/arXiv.2510.12008
url: https://arxiv.org/abs/2510.12008v3
triage: theorem
motivation_gids:
  - D5/S3/Arith/APNBreakingRefutation
  - D5/S0/Certificates/Combinatorics/NormalizedPfaffian
---

# A dimension-eight radical partition excluded for quadratic APN maps

## Problem

Bénéteau, Goluboff, Kölsch and Vaghasiya ask in §VI, p. 14 of *On the
Walsh spectra of quadratic APN functions* (arXiv:2510.12008v3). [Source](https://arxiv.org/pdf/2510.12008v3#page=14)

> Open Problem VI.3. Find further examples of vector space partition types that are not associated to any quadratic APN function.

The type $[2^{15},4^{14}]$ exists as a vector-space partition of
$\mathbb F_2^8$. The nonzero parts of fifteen 2-dimensional and fourteen
4-dimensional subspaces partition its nonzero vectors. For every quadratic
APN map $F:\mathbb F_2^8\to\mathbb F_2^8$, the positive-dimensional radicals
of the polar forms of the nonzero components have a different type.
Here quadratic means that the coordinate functions have Boolean degree at
most two. The APN condition says that for every nonzero $a$ and every $z$,
the equation $F(x+a)+F(x)=z$ has at most two solutions.

## Motivation

Use the spread of the 17 one-dimensional $\mathbb F_{16}$-subspaces of
$\mathbb F_{16}^2$. Each nonzero vector is on a unique spread line. Refine
the two coordinate axes and the diagonal into their five one-dimensional
$\mathbb F_4$-subspaces each. The subfield $\mathbb F_4\subset\mathbb F_{16}$
makes those 15 parts binary 2-spaces and the 14 unrefined parts binary
4-spaces. This is the $i=3$ specialization of the construction in the
proof of Theorem II.21. [Source, Theorem II.21](https://arxiv.org/pdf/2510.12008v3#page=7)

For a quadratic APN map, every nonzero input $x$ lies in one component
radical. Indeed, write $X=\mathbb F_2^8$ for the input, $E=(\mathbb F_2^8)^*$
for the output dual, and put
$$
B(x,y)=F(x+y)+F(x)+F(y)+F(0),\qquad B_b=b\circ B,\qquad R_b=\operatorname{rad}(B_b).
$$
The bilinear map $B$ is alternating. For $x\ne0$, the linear map
$B(x,-)$ has kernel $\{0,x\}$ by the APN condition and alternation.
Its image is a hyperplane with a unique nonzero annihilator $b\in E$.
Thus the positive-dimensional $R_b$ for $b\ne0$ partition $X\setminus\{0\}$
by their nonzero vectors. The radical dimensions are even. For a component
$b\circ F$ with radical dimension $r$, the Walsh amplitude (maximum absolute
Walsh coefficient) is $2^{4+r/2}$. In particular, $r=0$ means bent and
$r=2$ means semi-bent. The proposed type would have component ranks
$8,6,4,2$ with multiplicities $(226,15,14,0)$, or amplitudes $16,32,64$
with multiplicities $(226,15,14)$. [Source, Theorems II.3–II.4 and IV.5](https://arxiv.org/pdf/2510.12008v3)

## Gap

Theorem IV.5 leaves $i=3$ among the allowed cases, and Open Problem VI.1
asks about $1\le i\le12$. Langevin lists the exact rank tuple among the
distributions to explain. Beierle et al. reported 3,775,599 additional
inequivalent examples and still listed $1\le i\le12$ as unresolved.
[Langevin, rank distributions](https://langevin.univ-tln.fr/project/quadapn/apn.html) · [Beierle et al., Theorem 5.2 and Table 5.1](https://arxiv.org/pdf/2508.04644v2#page=20)

Theorem III.9 of the source gives at least 21 nonzero non-bent components
in dimension eight. Deryck combines the Pfaffian with the low weights of
Reed–Muller codes and obtains at least 23. Together with the packing
congruence, the published weight list gives at least 29. Deryck's
future-work item (iii) proposes using the support classification.
Carlet–Thornburgh also give the Pfaffian degree calculation and obtain
at least eight semi-bent components in dimension eight. The exclusion
below uses additional information about the indices of radical dimension four.
[Deryck, Theorem 5.2.12, Lemma 5.4.14, Corollary 5.4.17 and Chapter 6](https://maximederyck.be/assets/Cryptography%20meets%20Finite%20Geometry.pdf) · [Bénéteau et al., Theorems III.8–III.9](https://arxiv.org/pdf/2510.12008v3) · [Carlet–Thornburgh, Corollary 5.13 and Remark 6.2](https://arxiv.org/pdf/2608.23888v2)

## Route

### The full word and its weight

Let $N=\{b\in E\setminus\{0\}:\dim R_b>0\}$ and
$Q=\{b\in N:\dim R_b=4\}$. In a fixed input basis let $M_b$ be the
matrix of $B_b$. Its entries are linear in $b$. The Pfaffian is a sum
of products of four entries, one term for each perfect matching. Over
$\mathbb F_2$ the determinant of an alternating matrix equals its
Pfaffian squared, which equals its Pfaffian as a function on binary
matrices. In the determinant expansion, terms with a fixed point vanish.
Terms having a cycle of length at least three cancel by reversing the
cycle of that kind containing the smallest index. The remaining terms
are products of squares indexed by matchings.

Consequently $g(b)=1+\operatorname{Pf}(M_b)$ is a Boolean polynomial of
degree at most four whose support is $N\cup\{0\}$. Its evaluations form
a word of $RM(4,8)$, the code of degree-at-most-four Boolean polynomials
on eight variables. For the proposed type, $|N|=29$ and $|Q|=14$, so
the full word has weight 30 including the zero index.

### The two affine four-flats

By Kasami–Tokura the minimum nonzero weight is 16. For weights strictly
between 16 and 32, the following representatives apply after an invertible
affine coordinate change, using the parameter convention of Gopalan,
Klivans and Zuckerman, Theorem 9.
[Kasami–Tokura](https://doi.org/10.1109/TIT.1970.1054545) · [Gopalan–Klivans–Zuckerman, Theorem 9](https://www.cs.utexas.edu/~diz/Sub%20Websites/Research/List_decoding_reed_muller_codes_over_small_fields.pdf#page=6) · [Ghorbani et al., Lemma 11](https://arxiv.org/pdf/1810.02296v2#page=7)

- The product form
  $y_1\cdots y_{4-t}(y_{5-t}\cdots y_4+y_5\cdots y_{4+t})$ has
  $t=3,4$. Its support is a symmetric difference of two affine
  four-flats with intersection of dimension $4-t$. The weights are
  $32-2^{5-t}$, namely 28 and 30.
- The quadratic form
  $y_1y_2\sum_{j=0}^{t-1}y_{3+2j}y_{4+2j}$ has $1\le t\le3$,
  including the minimum-weight case at $t=1$. On the 64 points with
  $y_1=y_2=1$, each independent pair contributes a sign sum of 2
  and the $6-2t$ free coordinates contribute $2^{6-2t}$. Its weight
  is $(64-2^t\,2^{6-2t})/2=32-2^{5-t}$, giving 16, 24 and 28.

The only nonzero weights below 32 are therefore 16, 24, 28 and 30.
Weight 30 comes from the product form with $t=4$, namely
$y_1y_2y_3y_4+y_5y_6y_7y_8$. In the original component-index space,
the support is the symmetric difference of two
affine four-flats meeting at a single point $c$. Since $0$ is in the
support, exactly one flat contains it. Denote that linear flat by $U$
and the other flat by $A$. Then $c\ne0$ and
$$
N=(U\setminus\{0,c\})\ \dot\cup\ (A\setminus\{c\}).
$$

### The rank restriction

For distinct $b,d\in Q$, disjointness of the radicals gives
$X=R_b\oplus R_d$. In this decomposition $B_b$ is nondegenerate on $R_d$
and vanishes on $R_b$ and on cross terms. The reverse holds for $B_d$.
Thus $B_{b+d}=B_b+B_d$ is nondegenerate. For $b,d\in Q\cap U$ their
nonzero sum must be $c$, the sole nonzero index in $U$ outside $N$.
Fixing one of the two indices determines the other, so $|Q\cap U|\le2$.
The sum of indices here uses the original linear structure of $E$.

Fix $b\in Q$. In a fixed basis of $R_b$, the function
$$
h_b(d)=1+\operatorname{Pf}\!\left(B_d|_{R_b\times R_b}\right)
$$
has Boolean degree at most two in $d$. It equals one at $b$. For any
other $d\in Q$, the restriction of $B_d$ to the complement $R_b$ of
its radical is nondegenerate, so $h_b(d)=0$.

If an affine three-flat $T$ were contained in $Q$, take $b\in T$.
Then $h_b$ would have weight one on $T$. Every polynomial of degree
at most two on an affine three-flat has even weight. In affine coordinates,
each squarefree monomial leaves a free coordinate and sums to zero in
$\mathbb F_2$. Hence no affine three-flat lies in
$Q$. If $A\setminus Q$ contained at most four points, those points
would have affine span of dimension at most three and would fit in
an affine hyperplane of $A$. Its parallel complementary three-flat
in $A$ would then lie in $Q$. Thus $|Q\cap A|\le11$ and the proposed
type would force
$$
14=|Q|\le |Q\cap U|+|Q\cap A|\le2+11=13.
$$

### The two component bounds

Counting the partition gives
$255=\sum_{b\in N}(2^{\dim R_b}-1)$, so $|N|\equiv1\pmod4$.
If $|N|<33$, the full word has weight less than 32 and weight
$2\bmod4$, leaving only weight 30 and $|N|=29$. A radical of
dimension eight would give $|N|=1$. A radical of dimension six
forces the other radicals to have dimension two by disjointness,
and counting gives 64 such radicals, so $|N|=65$. Thus $|N|=29$
would involve only dimensions two and four. Their counts $a,b$
then satisfy $a+b=29$ and $3a+15b=255$, which gives $(a,b)=(15,14)$
and contradicts the exclusion above. Therefore $|N|\ge33$.

The bound on $|N|$ also rules out a radical of dimension eight.
A six-dimensional radical gives 64 semi-bent components. With only
dimensions two and four, $a+5b=85$ and $a+b\ge33$ imply $b\le13$,
hence $a=85-5b\ge20$. Every quadratic APN map in dimension eight
therefore has at least **33 nonzero non-bent components** and at least
**20 semi-bent components**.

## Falsifier

A quadratic APN realization with polar rank tuple $(226,15,14,0)$ would
falsify the exclusion. The proof turns on the weight-30 support
classification and on nondegeneracy of the restriction of $B_d$ to
$R_b$ for distinct $b,d\in Q$. The published normal forms supply the
first fact, and the disjoint radical partition supplies the second.

## Evidence

The construction and contradiction above constitute a written proof.
The amplitude identification uses Theorem II.4 of the source, and the
classification input is Kasami–Tokura as restated in the cited works.
Lean verification of the exclusion and bounds is pending.

## Triage

- **Proved in the written argument.** The geometric type exists and is
  excluded for quadratic APN maps, giving an example for VI.3. The
  bounds also exclude the $i=1,2,3$ cases of Theorem IV.5 and improve
  the dimension-eight lower bound asked about in VI.2.
  [Source, §VI](https://arxiv.org/pdf/2510.12008v3#page=14)
- **Unresolved within the sources checked.** Attaining either new bound
  would require the $i=4$ distribution. The other unresolved cases of
  VI.1 remain outside this argument.

## ASSUMED-UNVERIFIED

The checked literature and repository searches yielded no explicit
duplicate proof of this exclusion. The Kasami–Tokura normal forms were
checked in the cited restatements. Bellini's later study was accessible
through its abstract, so its full text is outside the priority check.
Worldwide priority remains unverified. [Bellini](https://eprint.iacr.org/2026/3106)
