---
slug: brenti-sentinelli-wachs-interval-mobius
bibkey: brentisentinelli2022wachs
doi: null
url: https://arxiv.org/abs/2212.04932v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/PanSkanderaWangBruhatDefs
---

# Möbius values of ordinary Wachs Bruhat intervals

## Problem

Let $n\ge 1$ and $m=\lfloor n/2\rfloor$. The ordinary Wachs permutations
$W(S_n)$ are the permutations of $[n]$ in which the two values $2a-1$
and $2a$ occupy consecutive positions for each $1\le a\le m$. Order
$W(S_n)$ by the restriction of strong Bruhat order on $S_n$. Conjecture
6.1 asks whether $\mu_{W(S_n)}(u,v)\in\{-1,0,1\}$ for every $u\le v$
in this induced poset. The interval consists of the Wachs permutations
between the endpoints in ambient Bruhat order.
[Definition, p. 5](https://arxiv.org/pdf/2212.04932v1#page=5) ·
[Conjecture 6.1, p. 36](https://arxiv.org/pdf/2212.04932v1#page=36) ·
[#37102](https://github.com/the-omega-institute/trureturing/issues/37102)

## Motivation

Brenti and Sentinelli's Proposition 3.15 gives $\mu(e,v)$ for both
parities. It is $(-1)^{|T|}$ when the permutation of value pairs is
the identity and, in odd size, the largest value is last. Here $T$
is the set of reversed pairs. In the other cases it is zero. The
authors report checking arbitrary endpoints through $n=8$.
[Proposition 3.15, p. 18](https://arxiv.org/pdf/2212.04932v1#page=18) ·
[Reported checks, p. 36](https://arxiv.org/pdf/2212.04932v1#page=36)

The frozen motivation module defines strong Bruhat order on one-line
permutations using prefix counts at or above a threshold. The proof
below uses the complementary counts at or below a threshold.
[Bruhat rank definitions](../D5/S3/Combinatorics/PanSkanderaWangBruhatDefs.lean)

## Gap

For arbitrary endpoints, a pair can lose its orientation constraint
even when it has the same value and position at both endpoints. The
prefix rank before the pair and, in odd size, the side of the
singleton determine exactly when a constraint persists. These
comparisons are needed to invert the zeta matrix of the induced poset.

## Route

### Coordinates and formula

Read the $m$ adjacent value pairs from left to right. They are disjoint,
and in odd size they leave only the largest value $n$ uncovered. The
pair in position $k$ consists of $2\sigma(k)-1,2\sigma(k)$, where
$\sigma\in S_m$, and $s_k=1$ when it is reversed and $0$ otherwise.
In odd size the singleton is after $i-1$ pairs for a unique
$1\le i\le m+1$. In even size set $i=m+1$ and insert no singleton.
Conversely, concatenating the oriented pairs and inserting $n$ in the
odd case recovers a unique Wachs permutation for each allowed
$(i,\sigma,s)$. This includes $W(S_1)$ by taking $S_0$ to contain the
empty permutation. [Proposition 3.2, p. 7](https://arxiv.org/pdf/2212.04932v1#page=7) ·
[Proposition 3.4, p. 8](https://arxiv.org/pdf/2212.04932v1#page=8)

Write $x=(i,\sigma)$, $y=(j,\tau)$ for the base coordinates of
$u=(x,s)\le v=(y,t)$. For $1\le k\le m$ define

$$
\lambda_k(x)=\bigl(\sigma(k),\,\#\{h<k:\sigma(h)<\sigma(k)\},\,
                       \mathbf 1_{k<i}\bigr).
$$

Put $M=\{k:\lambda_k(x)\ne\lambda_k(y)\}$ and $d=i-j$.
Writing $\ell$ for inversion length in $S_m$, the exact value is

$$
\mu_{W(S_n)}(u,v)=
\begin{cases}
0 & \text{if }d\ge 2\text{ or some } k\in M\text{ has }(s_k,t_k)\ne(1,0),\\
(-1)^{\,\ell(\tau)-\ell(\sigma)+d+\sum_{k\notin M}(t_k-s_k)}
  & \text{otherwise.}
\end{cases}
$$

Here $d\ge 0$ by comparability and $d=0$ in even size.

### Comparison from ambient prefix ranks

For a permutation $w$, put $R_w(p,b)=\#\{h\le p:w(h)\le b\}$, allowing
zero prefixes and thresholds. The tableau criterion says $u\le v$
exactly when $R_u(p,b)\ge R_v(p,b)$ for every $p,b$. For a fixed prefix
this rank inequality for every threshold is equivalent to comparing
its two increasing lists entrywise. To see why all prefixes may be
used in Theorem 2.4, fix $b$ and split $u$ into increasing runs. Along
each run, the differences $R_u(p,b)-R_v(p,b)$ first weakly increase
while the entries of $u$ are at most $b$, then weakly decrease. The
minimum on that segment of prefixes lies at one of its ends, which
are descent cuts or the initial or final prefix. The ranks agree at
the initial and final prefixes. [Theorem 2.4, p. 4](https://arxiv.org/pdf/2212.04932v1#page=4)

In odd size, comparison at threshold $n-1$ forces $j\le i$. For a
physical prefix of length $p$, let $r_u,r_v$ be the lengths after
deleting the singleton if present. Then $r_u=r_v$ or $r_u=r_v+1$.
For each $1\le k\le m$ choose a prefix with $r_u=2k$. At threshold
$2a<n$, the lower count is $2R_\sigma(k,a)$ and the upper count is at
least $2R_\tau(k,a)-1$, since the upper reduced prefix can omit at
most one letter of its first $k$ pairs. The comparison and integrality
force $R_\sigma(k,a)\ge R_\tau(k,a)$. In even size both prefixes of
length $2k$ give the respective exact doubled counts, including
the largest threshold. Thus $\sigma\le\tau$ in strong Bruhat order.

Conversely assume $j\le i$ and $\sigma\le\tau$. At equal reduced
prefix length $2k$, the counts at $2a$ and $2a-1$ are respectively
$2R_\sigma(k,a)$ and $R_\sigma(k,a-1)+R_\sigma(k,a)$ on the lower
side, and likewise on the upper side. The block Bruhat inequalities
give the required comparisons. If $r_u=r_v+1$, use the even one of
the two lengths for a comparison of reduced prefixes. When $r_u$
is even, truncate the upper side by one letter. When $r_v$ is even,
extend the lower side by one. Each change preserves the inequality.
In odd size this deals with thresholds below $n$. At $n$ both
original prefix counts are $p$.

It remains to treat equal reduced prefixes of length $2k-1$.
In even size the physical cut is $2k-1$. In odd size the cut through
pair $k$ is at $2k-1+\mathbf 1_{i\le k}$ on the lower side and
$2k-1+\mathbf 1_{j\le k}$ on the upper side. They coincide exactly
when $\mathbf 1_{k<i}=\mathbf 1_{k<j}$.

At threshold $2a$ the lower count is
$2R_\sigma(k-1,a)+\mathbf 1_{\sigma(k)\le a}$, with the analogous
upper count. A failure would require equal ranks at $(k-1,a)$ and
only the upper partial letter to count. This contradicts the
block Bruhat inequality at $(k,a)$.

At threshold $2a-1$ the complete pairs contribute the rank gap

$$
\bigl(R_\sigma(k-1,a-1)-R_\tau(k-1,a-1)\bigr)
+\bigl(R_\sigma(k-1,a)-R_\tau(k-1,a)\bigr).
$$

The lower partial letter counts exactly when $\sigma(k)<a$ or
when $\sigma(k)=a$ and $s_k=0$, with the analogous upper rule.
Failure requires both nonnegative rank differences to vanish
and only the upper partial letter to count. If $\tau(k)<a$,
the block inequality at $(k,a-1)$ forces $\sigma(k)<a$ too.
If $\tau(k)=a$, the inequality at $(k,a)$ forces $\sigma(k)\le a$.
Therefore failure requires $\sigma(k)=\tau(k)=a$ and
$(s_k,t_k)=(1,0)$. When both current values are $a$, neither earlier
prefix contains $a$, so the two rank differences vanish exactly
when the numbers of earlier smaller values agree. Conversely, these
conditions give a failure at the cut and threshold just described.

Let $B$ be the product of the reverse chain on $[m+1]$ and the Bruhat
poset on $S_m$ in odd size. In even size use just the $S_m$ poset
with the fixed slot suppressed. The resulting exact comparison is

$$
(x,s)\le(y,t)
\quad\Longleftrightarrow\quad
x\le_B y\ \text{and }s_k\le t_k\text{ whenever }\lambda_k(x)=\lambda_k(y).
$$

### Persistence of equal labels

Suppose $x\le_B z\le_B y$ and $\lambda_k(x)=\lambda_k(y)$. The slot
of $z$ remains on the same side of $k$. If the common block value is
$a$ and the common number of earlier smaller values is $r$, both
endpoint block permutations have ranks

$$
R(k-1,a-1)=R(k-1,a)=R(k,a-1)=r,\qquad R(k,a)=r+1.
$$

Rank monotonicity sandwiches the four ranks of the block permutation
of $z$ at those same values. The successive-prefix increments at
$a-1$ and $a$ are $0$ and $1$, so its $k$-th value is $a$, with
$r$ smaller values before it. Hence $\lambda_k(z)=\lambda_k(x)$.

### Inverting the zeta matrix

The zeta matrix $Z$ has entry $1$ on each comparable pair in lower-to-upper
order and $0$ otherwise. Index rows and columns by base points and
then by orientation vectors. The $(x,y)$ block vanishes unless
$x\le_B y$. For comparable bases it is a tensor product with one factor
per $k$, with rows and columns numbered $0,1$. The factors for equal
and unequal labels are respectively

$$
E=\begin{pmatrix}1&1\\0&1\end{pmatrix},
\qquad J=\begin{pmatrix}1&1\\1&1\end{pmatrix}.
$$

Let $D$ be block diagonal with block $E^{\otimes m}$ and define
$H=ZD^{-1}$. On comparable pairs the factors of $H_{xy}$ are $I$
on equal labels and $P=JE^{-1}=\begin{pmatrix}1&0\\1&0\end{pmatrix}$
on unequal labels. For $x\le_B z\le_B y$, an equal endpoint label
gives two identity factors by persistence. An unequal endpoint
label gives at least one $P$, and $P^2=P$. Tensor multiplication
therefore yields $H_{xz}H_{zy}=H_{xy}$.

Define $K_{xy}=\mu_B(x,y)H_{xy}$ on comparable bases and zero
elsewhere. For $x\le_B y$ the $(x,y)$ blocks of $HK$ and $KH$ are,
respectively,

$$
H_{xy}\sum_{x\le_B z\le_B y}\mu_B(z,y),
\qquad H_{xy}\sum_{x\le_B z\le_B y}\mu_B(x,z).
$$

Each sum is the Kronecker delta, and $H_{xx}=I$. When $x\nleq_B y$
the two blocks vanish since no intermediate base can contribute.
Thus $K=H^{-1}$. The scalar Möbius recurrence gives $\mu Z=I$,
so the Möbius matrix is $Z^{-1}=D^{-1}K$. Each comparable entry is
$\mu_B(x,y)$ times the product of the corresponding entries of the factors

$$
E^{-1}=\begin{pmatrix}1&-1\\0&1\end{pmatrix},
\qquad E^{-1}P=\begin{pmatrix}0&0\\1&0\end{pmatrix}
$$

for equal and unequal labels respectively. The empty tensor
product is the $1\times1$ identity.

Verma's theorem gives $\mu_{S_m}(\sigma,\tau)=
(-1)^{\ell(\tau)-\ell(\sigma)}$ in strong Bruhat order. His exponent
is the sum of the lengths, which has the same parity. For $m=0$
the base permutation poset is a point and its Möbius value is $1$.
On the reverse chain the recurrence gives $1,-1,0$ for $d=0,1,\ge2$,
respectively. On a product the two Möbius convolutions factor, so
the base Möbius function is the product of the two values. The entry
of $E^{-1}$ on an equal label is $(-1)^{t_k-s_k}$ by comparability,
and the entry of $E^{-1}P$ on an unequal label is the indicator of
$(s_k,t_k)=(1,0)$. This proves the formula.
[Verma, *Möbius inversion for the Bruhat ordering on a Weyl group*, p. 395](https://www.numdam.org/item/ASENS_1971_4_4_3_393_0.pdf#page=4)

## Falsifier

Any ordinary Wachs interval whose Möbius value from
$\mu(u,u)=1$ and $\mu(u,v)=-\sum_{u\le w<v}\mu(u,w)$ differs from
the formula would refute it. The following witness concerns the
comparison in the preprint.

### Theorem 3.13 in arXiv:2212.04932v1

In $W(S_9)$ take $u=124365879$ and $v=127856349$. Their increasing
prefix lists are equal at lengths $1,2,8,9$. At the other lengths
each entry for $u$ is at most the corresponding entry for $v$.

| Prefix length | $u$ | $v$ |
| ---: | :--- | :--- |
| 3 | $124$ | $127$ |
| 4 | $1234$ | $1278$ |
| 5 | $12346$ | $12578$ |
| 6 | $123456$ | $125678$ |
| 7 | $1234568$ | $1235678$ |

Thus $u\le v$. Both slots are $5$, the block permutations are
$1234$ and $1432$, and the reversal sets are $\{2,3,4\}$ and
$\varnothing$. At shared block position $3$ the value is $3$ at
both endpoints, with two earlier smaller values in $u$ and one
in $v$. The printed inclusion would forbid the reversed-to-forward
orientation there. The ambient criterion imposes the orientation
inequality only when the prefix ranks also agree. In this example
$M=\{2,3,4\}$ and $\mu(u,v)=-1$. Removing the final $9$ leaves the
same witness against the even comparison in Theorem 3.13 of v1.
[Theorem 3.13, p. 16](https://arxiv.org/pdf/2212.04932v1#page=16)

## Evidence

The first finite check filtered all ambient permutations by
the adjacency definition for $1\le n\le9$. It compared the ambient
sorted-prefix test with the coordinate rule for all 3,873,685 ordered
pairs, then checked the formula against the recurrence on all
712,248 comparable intervals. The second check generated all windows
from the bijection for $n=9,10,11$. It computed the incidence relation
by ambient sorted-prefix comparison and the Möbius function in order of
increasing ambient inversion count, then compared recurrence values
with the formula. It covered 70,363,024 comparable intervals, with
$n=9$ checked by both methods. Counts include diagonals.

| $n$ | Wachs permutations | $\mu=-1$ | $\mu=0$ | $\mu=1$ | Intervals |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 0 | 0 | 1 | 1 |
| 2 | 2 | 1 | 0 | 2 | 3 |
| 3 | 4 | 3 | 3 | 4 | 10 |
| 4 | 8 | 9 | 15 | 10 | 34 |
| 5 | 24 | 35 | 159 | 36 | 230 |
| 6 | 48 | 95 | 675 | 96 | 866 |
| 7 | 192 | 498 | 8,715 | 499 | 9,712 |
| 8 | 384 | 1,362 | 37,011 | 1,363 | 39,736 |
| 9 | 1,920 | 9,258 | 643,139 | 9,259 | 661,656 |
| 10 | 3,840 | 26,089 | 2,844,117 | 26,090 | 2,896,296 |
| 11 | 23,040 | 221,165 | 66,362,741 | 221,166 | 66,805,072 |

The second check included all singleton gaps in odd size. At $n=9$
it covered 198,680 intervals with $d=0$, 171,200 with $d=1$, and
291,776 with $d\ge 2$. At $n=11$ the corresponding counts were
17,377,776, 15,298,400, and 34,128,896. Every interval with
$d\ge 2$ had value zero.

Standalone Lean checks cover threshold and four-rank arithmetic,
abstract orientation convolution under the label-persistence hypothesis,
the diagonal identity, and concrete prefix inequalities on the
comparison witnesses in sizes $6,7,9$. The checks for size $9$ cover
every prefix and threshold from $0$ through $9$. The written proof
supplies the bijection from the adjacency-defined subset, its full
comparison and label persistence, the identification of the matrix
inverse with the original poset's Möbius function, and the use of
Verma's theorem. An end-to-end Lean theorem on $W(S_n)$ remains open.

## Triage

The formula proves Conjecture 6.1 for all positive sizes and all
comparable endpoints, including odd intervals whose singleton moves.
For odd $n\ge3$, if the endpoints have the same singleton slot,
every intermediate element has that slot. Deleting its singleton
gives an order isomorphism to the corresponding even interval by
the comparison formula. For $n=1$ the interval is a point.

For the identity lower endpoint all $s_k=0$. A change of slot or
block permutation changes a label and forces zero. When both stay
fixed the result is $(-1)^{|T|}$, recovering Proposition 3.15.
For $u<v$ the formula also gives the reduced Euler characteristic of
the order complex of $(u,v)$ by the alternating strict-chain formula
for $\mu(u,v)$. [Proposition 3.15, p. 18](https://arxiv.org/pdf/2212.04932v1#page=18)

## ASSUMED-UNVERIFIED

The comparison discrepancy is verified for arXiv:2212.04932v1.
The wording of the journal theorem and the existence of a published
correction remain unverified. Priority for a full solution remains
unverified. [Versioned Library citation](../Library/PermutationPatterns/brentisentinelli2022wachs.md) ·
[Journal DOI](https://doi.org/10.1016/j.ejc.2023.103804)
