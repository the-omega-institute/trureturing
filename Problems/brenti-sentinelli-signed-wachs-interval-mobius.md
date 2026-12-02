---
slug: brenti-sentinelli-signed-wachs-interval-mobius
bibkey: brentisentinelli2022wachs
doi: null
url: https://arxiv.org/abs/2212.04932v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/PanSkanderaWangBruhatDefs
---

# Möbius values of signed Wachs Bruhat intervals

## Problem

Let $n\ge1$ and $m=\lfloor n/2\rfloor$. A signed permutation in $B_n$
is a bijection of $[\pm n]=\{-n,\ldots,-1,1,\ldots,n\}$ satisfying
$w(-a)=-w(a)$, represented by its positive window. Define
$$
W(B_n)=\{w\in B_n:\ |w^{-1}(2a-1)-w^{-1}(2a)|=1\quad(1\le a\le m)\}.
$$
The difference uses the actual integer positions. Equip this subset
with the induced strong Bruhat order of $B_n$. For every comparable
$u\le v$, Conjecture 6.2 asks whether the Möbius function of this
induced poset satisfies $\mu(u,v)\in\{-1,0,1\}$. In particular, the
recurrence sums over signed Wachs permutations between the endpoints.
[Definition, pp. 5–6](https://arxiv.org/pdf/2212.04932v1#page=5) ·
[Conjecture 6.2, p. 36](https://arxiv.org/pdf/2212.04932v1#page=36) ·
[#37116](https://github.com/the-omega-institute/trureturing/issues/37116)

## Motivation

Proposition 4.15 computes lower intervals for even and odd size.
The authors report verifying Conjecture 6.2 through $n=6$, and note
that it implies the ordinary conjecture through the all-positive
interval. The ordinary dossier derives a rank-sensitive orientation
test and inverts the associated zeta matrix. The signed order embedding
in the full symmetric group permits the analogous prefix-rank approach.
[Proposition 4.15, p. 32](https://arxiv.org/pdf/2212.04932v1#page=32) ·
[Conjectures 6.1–6.2, p. 36](https://arxiv.org/pdf/2212.04932v1#page=36) ·
[Ordinary interval dossier](brenti-sentinelli-wachs-interval-mobius.md)

The frozen motivation module uses complementary prefix counts for
ordinary strong Bruhat order. The signed proof uses the order
embedding into that rank comparison.
[Bruhat rank definitions](../D5/S3/Combinatorics/PanSkanderaWangBruhatDefs.lean)

## Gap

For arbitrary endpoints, the signed block index alone does not
determine when its orientation is constrained. The earlier rank at a
mirrored block matters, and in odd size the signed location of the
singleton determines whether its contribution masks a one-letter rank
deficit. These conditions must persist between equal endpoint labels
for the incidence inversion.

## Route

### Coordinates and exact formula

Read the adjacent signed pairs from left to right after deleting the
singleton in odd size. Let $\sigma\in B_m$ be their signed indices and
$s_k\in\{0,1\}$ their orientation bits, with $0$ increasing and $1$
decreasing in numerical order. In even size put $i=0$. In odd size the
positive window contains $\operatorname{sgn}(i)n$ at position
$2|i|-1$, for $i\in\{\pm1,\ldots,\pm(m+1)\}$.

For endpoints $u=(i,\sigma,s)$ and $v=(j,\tau,t)$, set

$$
 c_k(\sigma)=\#\{h>k:\sigma(h)>\sigma(k)\},\qquad
 \eta_k(i)=\mathbf1_{i>k}-\mathbf1_{i<-k},\qquad
 \lambda_k(i,\sigma)=(\sigma(k),c_k(\sigma),\eta_k(i)).
$$

Let $M$ consist of the coordinates with different endpoint labels. In odd size let $d=(i-\mathbf1_{i>0})-(j-\mathbf1_{j>0})$, and in even size let $d=0$. Comparability implies $d\ge0$. The Coxeter length $\ell_{B_m}$ is the sum of the number of inversions, negative entries and pairs of entries with negative sum. For $u\le v$,

$$
 \mu(u,v)=
 \begin{cases}
 0 & d\ge 2\text{ or }(s_k,t_k)\ne(1,0)\text{ for some }k\in M,\\[2mm]
 (-1)^{\ell_{B_m}(\tau)-\ell_{B_m}(\sigma)+d+\sum_{k\notin M}(t_k-s_k)}
 & \text{otherwise}.
 \end{cases}
$$

Take $B_0$ to be the one-element group. The empty sum is zero and the empty tensor product is the scalar identity. In particular, $W(B_1)$ is a two-element chain.

### Signed window and prefix ranks

Brenti–Sentinelli use the signed alphabet $-n<\cdots<-1<1<\cdots<n$ in both positions and values. The embedded word of $w=[w_1,\dots,w_n]$ is

$$
 (-w_n,\dots,-w_1,w_1,\dots,w_n).
$$

The inverse positions of $2a-1,2a$ must be at integer distance one. Negation supplies a matching edge for their negative partners. The positions $-1,1$ are consecutive in the ordered alphabet and have integer distance two, which rules out a matching edge across the center. In even rank each half-path has a perfect matching, obtained by forcing its first edge and repeating. In odd rank exactly one position in each half is unmatched by these pairs. Removing that position leaves two paths of even length, so the position is odd and both matchings are forced. Consequently the positive window, after deleting the singleton in odd rank, is an ordered list of $m$ signed value pairs. Each absolute pair is used once, since using both signs would duplicate values after reflection.

The $k$-th positive pair has index $\sigma(k)\in[\pm m]$ with absolute index $a$ for the pair $\{2a-1,2a\}$ or its negative. Its orientation bit $s_k$ is zero for increasing numerical order and one for decreasing order. Reversing and negating preserves this bit. In odd rank the singleton in the positive window is $\operatorname{sgn}(i)n$ in position $2|i|-1$, so $w^{-1}(n)=\operatorname{sgn}(i)(2|i|-1)$. Every choice of signed permutation, bits, and permitted singleton gives a signed Wachs window. In even rank put $i=0$. [Brenti–Sentinelli, definition in §2 and coordinates in §4](https://arxiv.org/pdf/2212.04932v1)

For an ordered alphabet of $L$ letters, write $R_w(p,b)$ for the count of values of rank at most $b$ in the first $p$ positions. The type-A sorted-prefix criterion, with the order embedding of Proposition 2.6, gives $u\le v$ iff $R_u(p,b)\ge R_v(p,b)$ for every cut and threshold. Signed reflection gives

$$
 R_w(p,b)=p+b-L+R_w(L-p,L-b),
$$

since the last $L-p$ positions contain $R_w(L-p,L-b)$ values of rank greater than $b$. Hence cuts through the center suffice. For odd rank the threshold at $-n$, using the full word, forces the position of $-n$ in $u$ to be at most its position in $v$. This is exactly $i\ge j$. Conversely $i\ge j$ handles that threshold and, by reflection, the threshold just before $+n$. The empty and full thresholds give equality. The remaining thresholds can be checked at the core values $\pm1,\dots,\pm 2m$. These same rank facts apply to the compressed group $B_m$. [Brenti–Sentinelli, Theorem 2.4 and Proposition 2.6](https://arxiv.org/pdf/2212.04932v1) · [Björner–Brenti, Theorem 2.6.3 and Corollary 8.1.9](https://doi.org/10.1007/3-540-27596-7)

### Comparison from ambient prefix ranks

Delete both singleton entries in odd rank. The reduced negative half consists of the blocks $-\sigma(m),\dots,-\sigma(1)$. Write $C_\sigma(q,a)$ for the compressed rank at cut $q$ and threshold $a$, and $C_\sigma(q,<a)$ for the count strictly below $a$ at that cut. At a complete reduced cut $2q$, the threshold at the larger member of pair $a$ gives $2C_\sigma(q,a)$. The smaller member gives $C_\sigma(q,<a)+C_\sigma(q,a)$.

To recover necessity of the compressed comparison in odd rank, let $A_i=m+1-|i|$ be the number of negative-half blocks before the singleton. At physical cut $p$ the reduced length is $p-\delta_i(p)$, where $\delta_i(p)=\mathbf1_{p>2A_i}$. The singleton contributes $b_i(p)=\delta_i(p)\mathbf1_{i>0}$ at every core threshold. For $q\le A_i$ take $p=2q$ at the larger member of pair $a$. The lower rank is $2C_\sigma(q,a)$ and the upper rank is at least $2C_\tau(q,a)-1$. For $q>A_i$ take $p=2q+1$. The lower rank is at most $2C_\sigma(q,a)+1$ and the upper rank is at least $2C_\tau(q,a)$. Integrality gives $C_\sigma(q,a)\ge C_\tau(q,a)$ in both cases, including the center cut. In even rank the direct doubled ranks give the same conclusion. By signed reflection this is $\sigma\le\tau$ in $B_m$.

Suppose the compressed comparison holds. At equal complete reduced cuts the above formulas give the comparison at all core thresholds. Consider an equal reduced cut $2q-1$ and the two letters of pair $a$. At the larger letter there is an even complete-block gap. A positive gap absorbs any deficit from a partial letter, and if the gap is zero the next compressed rank at $(q,a)$ compares the two indicators for the partial letter. At the smaller letter the complete-block gap is the sum of two nonnegative compressed gaps. The only possible failure has both gaps zero and only the upper partial letter counted. If the upper block is strictly below $a$, the next compressed rank at $(q,<a)$ forces the lower block strictly below $a$ as well. If the upper block is $a$, the next compressed rank at $(q,a)$ forces the lower block at most $a$. Thus failure occurs precisely when the block is $a$ at both endpoints, the numbers of earlier compressed indices $<a$ agree, and the lower bit is 1 with the upper bit 0. Its deficit is exactly one. For the mirrored block $q=m+1-k$, the common index condition is $\sigma(k)=\tau(k)$, and the earlier count is $c_k$, by reversal and negation.

For odd rank with $i\ge j$, one has $b_i(p)\ge b_j(p)$ at every cut. If $j>0$, then $i>0$ and $A_i\le A_j$, while if $j<0$, $b_j(p)=0$. If reduced lengths differ at a common physical cut, they differ by one. Use the even of the two lengths at both endpoints as the comparison above. A longer reduced prefix on the lower side can only help. A shorter reduced prefix on that side means $\delta_i=1,\delta_j=0$, which implies $i>0$ since $j\le i<0$ would give $A_j\le A_i$. In that case the bonus gap is one and absorbs the single-letter deficit. At equal reduced lengths, a deficit is possible only at a partial block and only if the bonuses agree.

The physical cut through the first letter of negative-half block $q=m+1-k$ at endpoint $i$ is $2q-1+\mathbf1_{|i|>k}$. At this cut the pair consisting of the insertion indicator and the singleton bonus is

$$
 (0,0)\quad(-k\le i\le k),\qquad (1,1)\quad(i>k),\qquad (1,0)\quad(i<-k).
$$

Thus the two physical cuts and their bonuses agree precisely when $\eta_k(i)=\eta_k(j)$. When $i>k$ and $j<-k$, the cuts agree while the lower rank gains one. This includes equal absolute singleton positions with opposite signs. The complete comparison is therefore

$$
 (i,\sigma,s)\le(j,\tau,t)
 \quad\Longleftrightarrow\quad
 i\ge j,\quad \sigma\le\tau,\quad
 s_k\le t_k\ \text{at every equal endpoint label}.
 \tag{1}
$$

### Inverting the zeta matrix

The base $X$ is the strong Bruhat poset of $B_m$ in even rank. In odd rank it is the product of that poset and the chain $m+1<_{X}m<_{X}\cdots<_{X}1<_{X}-1<_{X}\cdots<_{X}-(m+1)$. Every bit vector is available at every base point. For $x\le z\le y$ in $X$, an equal endpoint label is constant at $z$. Indeed, each $\eta_k$ level set is a chain interval. For a common mirrored index $a$ and preceding count $r$, the four ranks at $(q-1,<a),(q-1,a),(q,<a),(q,a)$ are $r,r,r,r+1$ at both endpoints. Monotonicity forces those values at $z$. The two increments identify $a$ and the preceding count identifies $c_k$.

Use lower endpoints as rows and upper endpoints as columns. By (1) the zeta block $Z_{xy}$ is zero unless $x\le y$. On comparable bases it has tensor factors

$$
 E=\begin{pmatrix}1&1\\0&1\end{pmatrix}\ \text{at equal labels},\qquad
 J=\begin{pmatrix}1&1\\1&1\end{pmatrix}\ \text{at unequal labels}.
$$

Put $D=\operatorname{diag}_x(E^{\otimes m})$ and $H=ZD^{-1}$. Its local factors are $I$ and $P=JE^{-1}=\begin{pmatrix}1&0\\1&0\end{pmatrix}$. For $x\le z\le y$ the tensor factors multiply to those of $H_{xy}$. Equal endpoint labels force two identities and unequal labels force a $P$ in at least one factor, with $P^2=P$. Thus $H_{xz}H_{zy}=H_{xy}$.

For comparable bases put $K_{xy}=\mu_X(x,y)H_{xy}$ and extend by zero. Then the two products $HK$ and $KH$ reduce blockwise to $H_{xy}$ times the scalar Möbius convolution in each order. Since $H_{xx}=I^{\otimes m}$, both convolutions give the identity on diagonal blocks and zero off the diagonal. For $x\nleq y$ they vanish because there is no intermediate base. The signed Wachs Möbius matrix $Z^{-1}=D^{-1}K$ consequently uses the two local factors

$$
 E^{-1}=\begin{pmatrix}1&-1\\0&1\end{pmatrix},\qquad
 E^{-1}P=\begin{pmatrix}0&0\\1&0\end{pmatrix}.
$$

By the scalar Möbius recurrence the inverse of the zeta matrix is the Möbius matrix. The scalar factor multiplies over products by the Möbius convolution. The entries of $E^{-1}$ on comparable bits are $(-1)^{t_k-s_k}$, while the entries of $E^{-1}P$ are the indicator of $(s_k,t_k)=(1,0)$. The reverse chain contributes $1,-1,0$ at distances $0,1,\ge2$ respectively. Verma's theorem gives $(-1)^{\ell_{B_m}(\tau)-\ell_{B_m}(\sigma)}$ on comparable compressed endpoints. This yields the stated formula. [Verma, p. 395](https://www.numdam.org/item/ASENS_1971_4_4_3_393_0.pdf)

### All singleton cases

At a fixed signed singleton position, deleting its pair of reflected entries identifies every interval with its even counterpart. Across $i=1,j=-1$ the two adjacent layers form the product of the even poset and a two-element chain, because $\eta_k(1)=\eta_k(-1)=0$ for every $k\ge1$. The value across that step is the negative of the even value regardless of the signs of the compressed blocks.

Signed core changes can affect the answer with zero singleton movement. For instance, $[2,1,3]\le[-2,-1,3]$ has $i=j=2$ and a core change $1\to -1$. The comparable interval contains just the two endpoints, with Möbius value $-1$. With upper endpoint $[-1,-2,3]$ the interval additionally contains $[-2,-1,3]$ and has value zero. This uses the signed index label and the orientation factor in either case. A sign change of a different core block can also change $c_k$ at a fixed signed block.

In the central crossing $i=1,j=-1$ the signed chain distance is one.
For equal signed slots $d=0$ and for a same-sign move $d=i-j$.
A same-sign move of two or more chain steps has zero value.
For an opposite-sign move with $i>0>j$, $d=i-j-1$. Thus noncentral
sign crossings, including those at equal absolute position with
$|i|=|j|>1$, have zero value regardless of core changes. For adjacent
same-sign slots the changed coordinate is $k=j$ if $i>0$, and
$k=|i|$ if $i<0$. A nonzero value requires $(s_k,t_k)=(1,0)$ at that crossed
coordinate. The remaining factors still apply, including changes of other
signed labels. For $n=1$, $B_0$ is the trivial group and the two
singletons have Möbius diagonal $1$ and off-diagonal interval value $-1$.

## Falsifier

An interval in the literal inverse-adjacency subset whose Möbius value
from the recurrence $\mu(u,u)=1$ and
$\mu(u,v)=-\sum_{u\le w<v}\mu(u,w)$ differs from the displayed formula
would refute the result. The following examples test the comparison
printed in the versioned preprint.

- In $W(B_4)$, consider $[2,1,3,4]\le[1,2,-4,-3]$. The sorted negative-half prefixes are $(-4),(-4,-3),(-4,-3,-1),(-4,-3,-2,-1)$ and $(3),(3,4),(-2,3,4),(-2,-1,3,4)$, respectively. At positive block 1 the common signed index is 1, the $c_1$ counts are 1 and 0, and the bits are 1 and 0. Proposition 4.2 tests only the common signed index and excludes this actual comparison. Here $\mu=0$. Replacing the lower endpoint by $[2,1,4,3]$ retains the discrepancy and gives $\mu=-1$, since both changed labels then have bits $(1,0)$ and $\ell_{B_2}([1,-2])=3$. [ArXiv v1, Proposition 4.2](https://arxiv.org/pdf/2212.04932v1#page=20)
- In $W(B_3)$, $[2,1,3]\le[1,2,-3]$ has $i=2,j=-2$. The two negative-half sorted tableaux have prefixes $(-3),(-3,-1),(-3,-2,-1)$ and $(3),(-2,3),(-2,-1,3)$. The common compressed label is $1$ and the respective $\eta_1$ are $1,-1$, so the rank comparison allows a decrease of the orientation bit. Theorem 4.13 imposes the bit comparison because the absolute singleton positions coincide. The actual value is zero since $d=3$. [ArXiv v1, Theorem 4.13](https://arxiv.org/pdf/2212.04932v1#page=30)

## Evidence

The independent finite replay through $n=5$ enumerated all ambient
signed windows and filtered by literal inverse adjacency. It compared
ambient strong Bruhat reachability by all strictly length-increasing
type-B reflections (including non-Wachs intermediate windows),
negative-half sorted tableaux and the coordinate order. The three
comparisons agreed on 38,164 ordered pairs. Incidence recurrence and
the exact formula agreed on all 10,779 comparable intervals.

A separate reported run through $n=7$ filtered every ambient signed
window, checked the full sorted-prefix criterion against the formula
for the order on 9,622,804 ordered pairs, and checked the Möbius
formula by recurrence on 1,876,347 comparable intervals.
A second reported run through $n=8$ used the block bijection and full
signed prefix ranks directly, finding 11,069,307 comparable intervals
and agreeing with the formula on every strict interval. The diagonal
has value $1$ in both the formula and recurrence. The runs overlap in
ranks $1$ through $7$.

| $n$ | Wachs windows | $\mu=-1$ | $\mu=0$ | $\mu=1$ | Intervals |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 2 | 1 | 0 | 2 | 3 |
| 2 | 4 | 3 | 3 | 4 | 10 |
| 3 | 16 | 20 | 69 | 21 | 110 |
| 4 | 32 | 54 | 339 | 55 | 448 |
| 5 | 192 | 491 | 9,225 | 492 | 10,208 |
| 6 | 384 | 1,467 | 44,361 | 1,468 | 47,296 |
| 7 | 3,072 | 18,404 | 1,781,463 | 18,405 | 1,818,272 |
| 8 | 6,144 | 62,932 | 9,067,095 | 62,933 | 9,192,960 |

The counts include diagonal intervals. The second run also checked
4,128,768 pairs from different singleton layers at $n=7$ against the
adjacent-layer projection: from an upper point take its same core in
the immediately lower signed layer, preserving all bits across the
central step and setting the crossed bit to $1$ across any other
step. The comparison equivalence follows from the label rule above.

Standalone Lean 4.35.0 checks cover local threshold and four-rank
arithmetic, singleton bonus monotonicity, mixed-length prefix
inequalities, the same-absolute-position crossing, the relation
between equal singleton labels and equal insertion timing and bonus,
the central step, local matrix factors and their column sums, and
concrete rank comparisons. The checked component declarations have
axiom dependencies contained in the usual three standard axioms
(propext, Classical.choice, Quot.sound). The proof of the
all-rank original-poset theorem is written mathematics.
End-to-end Lean verification remains open.

## Triage

The formula proves Conjecture 6.2 for every positive rank and every
pair of comparable endpoints. For the identity lower endpoint with
$m>0$, all lower orientation bits are zero, and any change of
compressed permutation or signed singleton slot changes at least
one label. Thus $\mu(e,v)$ vanishes except in the fixed identity core
and, for odd size, the final positive singleton layer. There its
value is $(-1)^{\sum_k t_k}$, recovering Proposition 4.15. When $n=1$,
the two-element chain accounts for the additional central step.
[Proposition 4.15, p. 32](https://arxiv.org/pdf/2212.04932v1#page=32)

The center cut at threshold $-1$ forces every signed window below $[n,\dots,1]$ to be all-positive in its positive window. On such windows the positive-half cuts give the ordinary Bruhat test, and reflection supplies the other cuts. This identifies $W(S_n)$ with $[e,[n,\dots,1]]$ in $W(B_n)$ and gives Conjecture 6.1 as stated in the source. [ArXiv v1, §6](https://arxiv.org/pdf/2212.04932v1#page=36)

The classical input is Daya-Nand Verma, *Möbius inversion for the
Bruhat ordering on a Weyl group*, Annales scientifiques de l'École
Normale Supérieure (4) 4 (1971), 393–398, theorem on p. 395.
Its sign is expressed as the sum of lengths, equivalent in parity
to their difference. This source is used by citation only.
[Verma, p. 395](https://www.numdam.org/item/ASENS_1971_4_4_3_393_0.pdf#page=4) ·
[DOI](https://doi.org/10.24033/asens.1215)

## ASSUMED-UNVERIFIED

The comparison witnesses refer to arXiv:2212.04932v1, whose
versioned record lists CC BY 4.0. The journal bibliography is
*European Journal of Combinatorics* 119 (June 2024), article 103804.
The publisher and institutional routes examined did not provide the
journal full text. Its comparison wording and any published correction
remain unverified. The versioned preprint is the mathematical source
for the conjecture numbering and comparison statements here.
[Versioned arXiv record and license](https://arxiv.org/abs/2212.04932v1) ·
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ·
[Journal DOI](https://doi.org/10.1016/j.ejc.2023.103804) ·
[Crossref record](https://api.crossref.org/works/10.1016/j.ejc.2023.103804)

MathDB #381793matches the signed conjecture and its API returned status `open`, empty solution and comment lists, and zero Lean formalizations. The two arXiv phrase searches returned only the source preprint. Crossref and the available OpenAlex record reported zero citations, and the Semantic Scholar citation endpoint returned an empty list. The bounded search surfaced no later proof or refutation. Priority remains unverified. [MathDB #381793](https://mathdb.com/p/381793) · [MathDB API](https://mathdb.com/api/posts/381793) · [Crossref](https://api.crossref.org/works/10.1016/j.ejc.2023.103804) · [OpenAlex](https://openalex.org/W4387734463)
