---
slug: casabella-danna-garcia-sanchez-ideal-width
bibkey: casabelladannagarciasanchez2023apery
doi: 10.1007/s00009-023-02550-8
url: https://arxiv.org/abs/2302.09647v2
triage: theorem
motivation_gids:
  - D5/S3/Arith/NumericalSemigroups/ChaudharyKhandelwalAperySpectrum.residue_witness
---

# Question 6.3 on the inclusion width of normalized ideals

## Problem

Casabella, D’Anna and García-Sánchez ask in Question 6.3, “Are there better bounds for the width of the Hasse diagram with respect to inclusion? What about a possible upper bound?” The question asks for bounds on the inclusion width. The result below also determines the exact maximum at each fixed multiplicity and genus. [arXiv:2302.09647v2, p. 19](https://arxiv.org/pdf/2302.09647v2#page=19) · [Journal Question 6.3](https://link.springer.com/article/10.1007/s00009-023-02550-8#FPar79)

Let $S$ be a cofinite additive submonoid of $\mathbb N_0$, with multiplicity $m=\min(S\setminus\{0\})$, gap set $G=\mathbb N_0\setminus S$ and genus $g=|G|$. Write $\mathcal I_0(S)$ for the subsets $I\subseteq\mathbb N_0$ with $0\in I$ and $I+S\subseteq I$. These conditions give $I+S=I$ and $S\subseteq I$. Cofiniteness gives $s+I\subseteq S$ for any sufficiently large $s\in S$, so these are exactly the paper’s relative ideals with minimum zero. Let $w(S)$ be the largest size of an antichain in $\mathcal I_0(S)$ under set inclusion. [Definitions, §§2–3](https://arxiv.org/pdf/2302.09647v2#page=2)

For $m\ge2$, let $k_i$ count the gaps of residue $i$ modulo $m$, for $1\le i<m$. Set $F_a(x)=1+x+\cdots+x^a$ for $a\ge0$ and write $[x^j]P(x)$ for coefficient extraction. Then

$$
\binom{m-1}{\lfloor(m-1)/2\rfloor}
\ \le\ w(S)\ \le\
[x^{\lfloor g/2\rfloor}]\prod_{i=1}^{m-1}F_{k_i}(x).
$$

For every $m\ge2$ and $g\ge m-1$, put $d=m-1$ and write $g=qd+r$, $0\le r<d$. The exact maximum is

$$
\max_{\substack{S\text{ numerical semigroup}\\m(S)=m,\ g(S)=g}}w(S)
=[x^{\lfloor g/2\rfloor}]F_q(x)^{d-r}F_{q+1}(x)^r.
$$

It is attained by $S_{m,g}=m\mathbb N_0\cup\{n\in\mathbb N_0:n\ge qm+r+1\}$. The compulsory gaps $1,\ldots,m-1$ give the necessary condition $g\ge m-1$. This construction gives sufficiency. The other feasible pair is $(1,0)$, for which $S=\mathbb N_0$ and $w(S)=1$.

## Motivation

Least representatives in a residue class give a coordinate for the whole tail of that residue. The frozen theorem `CKApery.Params.residue_witness` computes such minima for two specific generated monoids at modulus $kb$. It motivates the residue representation. The argument here uses cofinite monoids at modulus $m(S)$ and proves the needed order comparison directly. [Apéry spectrum theorem](../D5/S3/Arith/NumericalSemigroups/ChaudharyKhandelwalAperySpectrum.lean) · [Issue #37216](https://github.com/the-omega-institute/trureturing/issues/37216)

## Gap

The coordinate box from Theorem 4.4 gives a cardinality bound. To control width, the coordinate map must also reflect inclusion. Arbitrary boxes can impose different upper bounds at the same genus, and a maximizing box must be realized by the ideals of an actual numerical semigroup. [Theorem 4.4 and Corollary 4.5](https://arxiv.org/pdf/2302.09647v2#page=8)

## Route

### Inclusion in residue coordinates

In each nonzero residue $i$ the least member of $S$ is $i+mk_i$. Addition by $m$ fills the rest of that residue, while the residue zero consists entirely of multiples of $m$ in $S$. Thus the gaps in residue $i$ are $i,i+m,\ldots,i+(k_i-1)m$, with $k_i\ge1$ and $\sum_i k_i=g$. Each normalized ideal contains $S$ and meets each gap chain in a terminal segment, by closure under addition by $m$. Let $t_i(I)$ be the length of that segment. The segments are nested by length, so

$$
I\subseteq J\quad\Longleftrightarrow\quad t_i(I)\le t_i(J)\ \text{for every }i.
$$

This order embedding into $\prod_i\{0,\ldots,k_i\}$ carries any antichain of ideals to an antichain of tuples. If $x_i(I)$ is the ideal’s Kunz coordinate, then $t_i(I)=k_i-x_i(I)$. This is the inclusion comparison of Remark 4.1 in terminal-length coordinates. [Remark 4.1 and Theorem 4.4](https://arxiv.org/pdf/2302.09647v2#page=7)

### Width of a product of chains

In $P=\prod_i\{0,\ldots,a_i\}$ with coordinatewise order, the sum of the coordinates is the rank and the largest rank is $N=\sum_i a_i$. Rank $j$ has size $[x^j]\prod_i F_{a_i}(x)$. The product can be partitioned into saturated chains whose endpoint ranks sum to $N$. For two factors with $a\ge b$, use the chains

$$
D_j=\{(u,j):0\le u\le a-j\}\ \cup\
\{(a-j,v):j<v\le b\},\qquad 0\le j\le b.
$$

A point $(u,v)$ is in exactly the chain with $j=\min(v,a-u)$. The endpoint ranks are $j$ and $a+b-j$, and consecutive points have ranks differing by one. The two factors can be interchanged if $a<b$.

Start the induction with the singleton empty product. If the old product has largest rank $N_0$, a chain starting at rank $s$ has $N_0-2s$ steps. Cross that chain with the next factor $\{0,\ldots,a\}$ and use the two-factor partition. The endpoint ranks of each resulting chain sum to $N_0-2s+a$ in the rectangle. In the full product both endpoint ranks increase by $s$, giving sum $N_0+a$. This proves the partition for every finite product. Every chain contains exactly one point of rank $\lfloor N/2\rfloor$. An antichain meets each chain at most once, and the points of that rank form an antichain. The product width is therefore $[x^{\lfloor N/2\rfloor}]\prod_i F_{a_i}(x)$. Taking $a_i=k_i$ proves the individual upper bound. [De Bruijn, van Ebbenhorst Tengbergen and Kruyswijk, Theorems 1–2](https://pure.tue.nl/ws/portalfiles/portal/4373475/597494.pdf)

### Balancing the chain lengths

For integers $a\ge b+2$ with $b\ge0$,

$$
F_{a-1}(x)F_{b+1}(x)-F_a(x)F_b(x)
=x^{b+1}F_{a-1}(x)-x^aF_b(x)
=\sum_{j=b+1}^{a-1}x^j .
$$

Replacing $a,b$ by $a-1,b+1$ increases or preserves each coefficient of the whole product, since the other factors have nonnegative coefficients. The sum of the coordinates remains $g$, so the middle exponent stays fixed. Their sum of squares decreases by $2(a-b-1)>0$. Repeating the transfer therefore ends at a vector with entries differing by at most one, hence with $d-r$ entries $q$ and $r$ entries $q+1$. This proves the upper inequality for the maximum. The balancing argument takes place in the set of all nonnegative integer vectors of sum $g$.

### Attainment by the cutoff semigroup

Set $c_*=qm+r+1$. The defining union for $S_{m,g}$ contains zero and is cofinite. Two multiples of $m$ add to a multiple of $m$, and a sum with a term at least $c_*$ stays in the tail. Since $q\ge1$, its multiplicity is $m$. In a nonzero residue $i$, all $i+\ell m$ with $0\le\ell<q$ are gaps, and $i+qm$ is a gap exactly if $i\le r$. All the terms with $\ell\ge q+1$ are in the tail. The resulting genus is $(d-r)q+r(q+1)=g$. For $r>0$ the largest gap is $qm+r$ and the conductor is $c_*$. For $r=0$ the largest gap is $qm-1$ and the conductor is $qm$.

Choose any terminal segment of each gap chain and adjoin their union to $S_{m,g}$. Adding a multiple of $m$ to a point of a chosen segment stays in the segment or enters $S_{m,g}$. Adding a nonmultiple from $S_{m,g}$ enters the tail, since that summand is already at least $c_*$. The union is therefore a normalized ideal. Every tuple of terminal lengths is attained, so the ideal poset is the whole balanced product. Its middle rank realizes the claimed maximum. The cutoff family is the full-coordinate-box family in Corollary 4.5. [Corollary 4.5](https://arxiv.org/pdf/2302.09647v2#page=8)

### The lower bound

For $A\subseteq\{1,\ldots,m-1\}$ let $I_A=(\{0\}\cup A)+S$. This is a normalized ideal by closure of $S$, and $I_A\cap\{1,\ldots,m-1\}=A$ because every positive element of $S$ is at least $m$. Thus $I_A\subseteq I_B$ exactly if $A\subseteq B$. The subsets of size $\lfloor(m-1)/2\rfloor$ give the claimed antichain. Proposition 3.8 uses these small-gap subsets to count ideals. Their inclusion comparison yields the width bound. At $g=m-1$, the unique semigroup is $\{0\}\cup\{n\ge m\}$ and every subset of its gaps gives a normalized ideal by adjoining $S$. This proves sharpness of the lower bound as a function of multiplicity. [Proposition 3.8](https://arxiv.org/pdf/2302.09647v2#page=6)

## Falsifier

An antichain larger than the middle coefficient in the individual residue box would refute the upper bound. A feasible pair for which the cutoff construction has a missing terminal-length tuple would refute the stated attainment proof. In multiplicity two the sole nonzero residue gives one chain, of width $1$. In multiplicity three the two balanced chains have maximal ranks differing by at most one, and the rectangle partition gives width $\lfloor g/2\rfloor+1$ for the extremizer.

## Evidence

For $g>1$, removing the bottom ideal $S$ and the top ideal $\mathbb N_0$ leaves $g-1$ possible values of $|I\setminus S|$. Ideals with a common value form an antichain, so Remark 4.19’s pigeonhole bound combines with the Boolean lower bound as

$$
w(S)\ge \max\!\left\{
\binom{m-1}{\lfloor(m-1)/2\rfloor},\
\left\lceil\frac{|\mathcal I_0(S)|-2}{g-1}\right\rceil
\right\}.
$$

The binomial term equals $m-1$ for $2\le m\le4$ and is strictly larger for $m\ge5$. Proposition 4.17 gives $m-1$ coatoms, $\mathbb N_0\setminus\{i\}$ for $1\le i<m$. Remark 4.19 labels that family “minimal non-zero ideals.” The ideals minimal above $S$ are counted by the type $|\operatorname{PF}(S)|$. For instance, when $S=\{0\}\cup\{n\ge5\}$, Remark 4.19 gives $4$ and $\lceil14/3\rceil=5$, and the Boolean bound gives the exact width $6$. [Proposition 4.17 and Remark 4.19](https://arxiv.org/pdf/2302.09647v2#page=11)

For a concrete count, order the gaps by $a\le_S b$ if $b-a\in S$, where the difference is taken in the integers. The map $I\mapsto I\setminus S$ identifies the ideals with the upper sets of this gap poset. Closure gives upward closure inside the gaps. Conversely, adding a member of $S$ to a gap in an upper set either stays in that upper set or enters $S$. This characterization supplies the following finite counts. [Gap order, Proposition 3.4](https://arxiv.org/pdf/2302.09647v2#page=5) · [Inclusion covers, Lemma 10](https://arxiv.org/pdf/2311.15265v2#page=4)

| Generators of $S$ | $g$ | Ideals | Pigeonhole lower bound | Boolean lower bound | Width | Individual upper bound | Fixed-$(m,g)$ maximum |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $3,5$ | 4 | 7 | 2 | 2 | 2 | 2 | 3 |
| $5,11,17,18$ | 13 | 167 | 14 | 6 | 25 | 43 | 50 |
| $5,6,7,8,9$ | 4 | 16 | 5 | 6 | 6 | 6 | 6 |
| $5,6,7,8$ | 5 | 17 | 4 | 6 | 6 | 7 | 7 |

For $S=\langle5,11,17,18\rangle$, the gaps are $1,2,3,4,6,7,8,9,12,13,14,19,24$. The five consecutive members $25,\ldots,29$ give the entire tail by addition of $5$. Grouping the 167 ideals by the number of gaps included gives counts $1,2,4,8,12,16,21,25,25,22,16,10,4,1$. An equal-rank antichain and a partition into 25 inclusion chains certify width $25$. The printed quotient $165/11=15$ preceding Question 6.3 uses the wrong denominator. The quotient is $165/12$ and its ceiling is $14$. In this example rank $\lfloor13/2\rfloor$ of the ideal poset has 21 members. The middle-rank formula applies to the containing product. [arXiv v2, p. 19](https://arxiv.org/pdf/2302.09647v2#page=19) · [Journal Question 6.3](https://link.springer.com/article/10.1007/s00009-023-02550-8#FPar79)

The written proof establishes the general symmetric-chain induction, the optimization over all residue vectors, and the width formulas. A separate local Lean check covers normalization, residue inclusion, the cutoff ideal characterization, and two-factor calculations. The checked input is transient. The public research settlement links the written proof. [Research settlement](https://github.com/the-omega-institute/trureturing/issues/37216#issuecomment-7302811042)

## Triage

The individual residue bound and the Boolean construction answer Question 6.3 for inclusion. The exact maximum at fixed $(m,g)$ is the stronger extremal result. Individual semigroups may have widths below that maximum, as the examples show. Question 6.4 concerns factorization lengths under ideal addition. [Question 6.4](https://arxiv.org/pdf/2302.09647v2#page=19) · [Separate issue #36857](https://github.com/the-omega-institute/trureturing/issues/36857) · [Open publication PR #36893](https://github.com/the-omega-institute/trureturing/pull/36893)

## ASSUMED-UNVERIFIED

Publication priority for the fixed-$(m,g)$ formula and the general Boolean width lower bound remains unverified. The inspected follow-ups on inclusion-poset reconstruction and addition-order lattices do not give these formulas. Full-text coverage of the later Zhang manuscript is unresolved. [Library source note](../Library/Semigroups/casabelladannagarciasanchez2023apery.md)
