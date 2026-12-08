---
slug: eagles-et-al-2022-star-p-monotonicity
bibkey: eagles2022hchromatic
doi: 10.37236/10011
url: https://doi.org/10.37236/10011
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Coloring/DichromaticPartitionExpansion
---

# Power-sum monotonicity for star targets

## Problem

> Let $n\ge1$. Suppose $H=S_{n+1}$ is a star. Then, $\omega(X_G^H)$ is $p$-monotone for every graph $G$.

This is Conjecture 79 in the journal and Conjecture 9.6 in arXiv v2.
Both take $n\ge1$. The star has $L=n+1\ge2$ vertices and a single
center shared by all source components. Power-sum monotonicity means
that all coefficients of $\omega(X_G^H)$ are weakly of one common sign
for each pair $(G,H)$.
[Journal, §9.4, p. 38](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v29i1p28/pdf#page=38) ·
[arXiv v2, §9.4, p. 36](https://arxiv.org/pdf/2011.06063v2#page=36)
The Lean statement takes $G$ to be finite, undirected, and simple. The paper's coloring definition allows loops and parallel
edges. A loop in $G$ makes the labeling sum zero because the target is
loopless. Parallel edges repeat the same adjacency constraint on the
coloring, so suppressing their multiplicities preserves the sum.
Thus the finite simple case also gives the conjecture with those
graph conventions.
[Journal, p. 38](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v29i1p28/pdf#page=38) ·
[Preprint, §9.4](https://arxiv.org/pdf/2011.06063v2#page=36) ·
[Preprint, §2](https://arxiv.org/pdf/2011.06063v2#page=4) ·
[Registration](https://github.com/the-omega-institute/trureturing/issues/37466#issuecomment-7308808030)

## Motivation

Grouping colorings by their vertex partitions is also the organizing
step in the dichromatic partition expansion. Here the admissible
blocks are independent sets, the fibers carry vertex weights, and
the target order limits the number of blocks with distinct colors.
[Partition expansion](../D5/S3/Combinatorics/Graph/Coloring/DichromaticPartitionExpansion.lean) ·
[Source note](../Library/Algebra/eagles2022hchromatic.md)

## Gap

For a bipartite source with an edge let $M$ be the sum of the larger
component side sizes. Lin–Pierson cover $L\ge M+1$, including the
seam, and explain the additional power-sum conversion needed below
that range. The proof below establishes the signs throughout
$2\le L\le M$ and in the truncated edgeless range $2\le L<N$.
[Lin–Pierson, §3.1](https://arxiv.org/pdf/2511.08665v1#page=18)

## Route

Let $G$ be a finite undirected simple graph on $N$ vertices, and let $S_L=K_{1,L-1}$ with $L\ge2$. Write $X=X_G^{S_L}$ for the $H$-chromatic symmetric function of Eagles, Foley, Huang, Karangozishvili, and Yu. A symmetric function is $p$-positive if its power-sum coefficients are all nonnegative. It is $p$-monotone if the coefficients are all nonnegative or all nonpositive. [Eagles et al., Definition 1.1 and §9.4](https://arxiv.org/abs/2011.06063v2)

**Theorem.** If $G$ is bipartite and has an edge, let $a_i\le b_i$ be the two side sizes of its $i$-th connected component, with $(a_i,b_i)=(0,1)$ for an isolated vertex. Put $r=\sum_i a_i$ and $M=\sum_i b_i=N-r$. Then
$$
(-1)^{\max(r-1,N-L)}\,\omega(X)
\quad\text{is $p$-positive.}
$$
If $G$ is edgeless, then $(-1)^{\max(0,N-L)}\omega(X)$ is $p$-positive. If $G$ is nonbipartite, then $X=0$. In particular, $\omega(X)$ is $p$-monotone for $L\ge2$, proving journal Conjecture 79 and preprint Conjecture 9.6. [Published paper](https://doi.org/10.37236/10011)

### From the labeled sum to monomial truncation

Work in $\Lambda_{\mathbb Q}$ in countably many variables. Write $m_\lambda$ for the sum of distinct monomials of exponent type $\lambda$, $p_k=\sum_{i\ge1}x_i^k$, and $p_\lambda=\prod_{k\in\lambda}p_k$. In degree zero both empty-index basis elements are $1$. In the expansion of $p_\lambda$, assign a variable index independently to each of its $\ell(\lambda)$ factors. Assignments with collisions give monomials of smaller length, and the coefficient of $m_\lambda$ from assignments with distinct indices is $\prod_{d\ge1}m_d(\lambda)!$, where $m_d(\lambda)$ counts the parts of size $d$. Thus the $p_\lambda$ form a basis over $\mathbb Q$ by triangularity. The standard involution is $\omega(p_\lambda)=(-1)^{N-\ell(\lambda)}p_\lambda$ in degree $N$.

For a bijection $\phi:V(S_L)\to[L]$, proper $(S_L,\phi)$-colorings are precisely $\phi\circ f$ for graph homomorphisms $f:G\to S_L$. The finite polynomial in the definition is therefore
$$
\sum_{f:G\to S_L}\;\sum_{\phi:V(S_L)\overset{\sim}{\longrightarrow}[L]}
      \prod_{v\in V(G)}x_{\phi(f(v))}.
$$
Relabeling variables permutes the summands. Under specialization to $L$ variables, $m_\lambda$ vanishes if $\ell(\lambda)>L$, and the remaining $m_\lambda$ specialize to the ordinary monomial basis in those variables. The extension in Definition 1.1 and Lemma 3.1 retains each of these ordinary coefficients. In particular, specializing and extending a symmetric function applies the linear operator
$$
\mathcal T_L(m_\lambda)=\mathbf1_{\{\ell(\lambda)\le L\}}\,m_\lambda. \tag{1}
$$

A homomorphism to $S_L$ pulls back the two sides of the star to a bipartition of $G$. This proves the nonbipartite case. Suppose now that $G$ is bipartite and has an edge. Fix a distinguished center of $S_L$, choosing either endpoint when $L=2$. In a connected component containing an edge, the center preimage is exactly one of the two sides, since along any path the center/leaf status must alternate. For an isolate either its singleton side or its empty side is chosen. Once these choices have been made, every vertex outside the center preimage maps independently to a leaf. Both choices on a balanced component are counted, since they have distinct center preimages. Define
$$
 B(z)=\sum_a B_a z^a=\prod_i(z^{a_i}+z^{b_i})
      =2^c z^r\prod_{\nu=1}^{s}(1+z^{d_\nu}),
 \qquad N=2r+\sum_{\nu=1}^{s}d_\nu , \tag{2}
$$
where $c$ is the number of balanced components and the $d_\nu$ are the positive values of $b_i-a_i$, indexed by component. Then $B_a$ counts the choices with $a$ vertices in the center preimage. It has support in $r\le a\le M$, with $r\ge1$. Put
$$
 W_{a,b}=\sum_{u\ge1}x_u^a\Big(\sum_{v\ne u}x_v\Big)^b
 \qquad(a\ge1,\ b\ge0).
$$
This is the ordinary weighted proper-coloring sum of a star with center of weight $a$ and $b$ distinguishable leaves of weight $1$. Choosing label $u$ for the target center leaves $(L-1)!$ bijections on its leaves, and the independent choices of leaf colors give the specialization of $W_{a,N-a}$. The equality in symmetric functions is
$$
 X=(L-1)!\sum_{a=r}^{M}B_a\,\mathcal T_L W_{a,N-a}. \tag{3}
$$

### Targets with $L\ge M+1$

The monomials of $W_{a,N-a}$ have length at most $1+N-a\le M+1$. Expanding the binomial gives
$$
 W_{a,N-a}
 =\sum_{h=0}^{N-a}(-1)^h\binom{N-a}{h}\,p_{a+h}p_1^{N-a-h}.
$$
For $1\le j\le N$ the power-sum types $(j,1^{N-j})$ are distinct, with $j=1$ representing the all-ones partition. All other coefficients vanish. The polynomial whose coefficient of $z^j$ is $[p_jp_1^{N-j}]X/(L-1)!$ is
$$
 F(z)=\sum_a B_a z^a(1-z)^{N-a}
     =2^c z^r(1-z)^r\prod_{\nu=1}^{s}
           \big(z^{d_\nu}+(1-z)^{d_\nu}\big).
$$
Since $\omega$ multiplies these terms by $(-1)^{j-1}$, their coefficients in $\omega(X)/(L-1)!$ are recorded by
$$
 -F(-z)=(-1)^{r-1}2^c z^r(1+z)^r\prod_{\nu=1}^{s}
            \big((1+z)^{d_\nu}+(-z)^{d_\nu}\big). \tag{4}
$$
Each factor in parentheses has nonnegative coefficients, with leading coefficient $0$ for odd $d_\nu$ and $2$ for even $d_\nu$. This proves the asserted sign because $N-L\le r-1$. At $L=M+1$ this is equality. The sign in (4) is the large-star sign established by Lin and Pierson. [Lin–Pierson, Proposition 3.1.1 and Lemma 3.1.2](https://arxiv.org/abs/2511.08665v1)

### The stable-partition identity

Let a finite graph have positive integer vertex weights. A partition is stable if each block is an independent set. For any partition $\pi$, let $J_\pi$ sum the monomials obtained by assigning pairwise distinct colors to the blocks of $\pi$, each color raised to the total weight of its block. If $\lambda$ is the decreasing list of block weights, then $J_\pi=\big(\prod_d m_d(\lambda)!\big)m_\lambda$, because blocks of equal weight can be assigned to their prescribed colors in any order. Thus truncation of the proper-coloring sum is the sum of $J_\pi$ over stable partitions with $|\pi|\le L$.

Use the order $\pi\le\rho$ when $\pi$ refines $\rho$. Write $\lambda(\rho)$ for the list of block weights of $\rho$, and $k_D$ for the number of blocks of $\pi$ contained in a block $D$ of $\rho$. Unrestricted block colors on $\pi$ have weight sum $p_{\lambda(\pi)}$. Grouping color assignments by equality of their colors gives $p_{\lambda(\pi)}=\sum_{\rho\ge\pi}J_\rho$. Inverting gives
$$
 J_\pi=\sum_{\rho\ge\pi}\mu(\pi,\rho)p_{\lambda(\rho)},\qquad
 \mu(\pi,\rho)=\prod_{D\in\rho}(-1)^{k_D-1}(k_D-1)!. \tag{5}
$$
Indeed, for fixed $\pi\le\rho$, the sum of the displayed products over intermediate coarsenings $\eta\in[\pi,\rho]$, using $\mu(\pi,\eta)$, factors over blocks of $\rho$. Each factor is the sum of signs of all permutations of the $k_D$ constituent blocks. The cycles of a permutation give the intermediate partition inside $D$, and a cycle on $k$ prescribed elements has $(k-1)!$ orders and sign $(-1)^{k-1}$. For $k_D>1$ a fixed transposition pairs opposite signs, and for $k_D=1$ the sum is one. Hence the products satisfy the Möbius recurrence and (5) follows. Empty products cover the empty partition.

For the weighted star of $W_{a,b}$, a stable partition has the center in its own block and partitions the leaves arbitrarily. Let $\rho$ have $m$ blocks, with $h$ leaves in the center block and ordinary block sizes $q_1,\ldots,q_{m-1}$. Write $S(v,s)$ for the number of partitions of a $v$-element set into $s$ nonempty blocks, including $S(0,0)=1$. Define
$$
 A_h(z)=\sum_{s\ge0}s!S(h,s)z^s,\qquad
 C_q(z)=\sum_{s\ge1}(s-1)!S(q,s)z^{s-1}.
$$
With $K=L-m\ge0$, the sum of the Möbius weights from stable refinements with at most $L$ blocks is
$$
 D_L(h;q_1,\ldots,q_{m-1})
   =[z^{K}]\frac{A_h(-z)\prod_{i=1}^{m-1}C_{q_i}(-z)}{1-z}. \tag{6}
$$
For the center block a refinement into the center and $s$ leaf blocks contributes $(-1)^s s!S(h,s)$ and adds $s$ blocks beyond the original one. For each ordinary block, a refinement into $s$ blocks contributes $(-1)^{s-1}(s-1)!S(q_i,s)$ and adds $s-1$ blocks. Multiplication counts total excess, and $1/(1-z)$ sums all excesses at most $K$. If $m>L$ the contribution is zero. For an edgeless graph all blocks are ordinary and the same argument gives the product of the $C_{q_i}(-z)$ over its $m$ blocks, with no $A_h$ factor.

The number of coarse partitions of each weight type gives a full coefficient formula from (6). For a list $Q$ of positive integers let
$$
 \Delta(Q)=\prod_{q\in Q} q!\,\prod_{e\ge1}m_e(Q)!.
$$
For $\lambda\vdash N$ of length $m\le L$ in the edge-bearing bipartite case,
$$
 [p_\lambda]X
   =(L-1)!\!\sum_{\substack{j\text{ a distinct part of }\lambda\\r\le a\le M,\ a\le j}}
      B_a\,\frac{(N-a)!}{(j-a)!\,\Delta(\lambda\setminus\{j\})}
      D_L(j-a;\lambda\setminus\{j\}). \tag{7}
$$
Here $\lambda\setminus\{j\}$ deletes one occurrence of $j$. Its parts are sizes of the ordinary blocks. The factorial ratio chooses the $j-a$ leaves in the center block and splits the remaining distinguishable leaves into unordered blocks of those sizes. Choosing the center block by its weight uses each distinct weight $j$ once. For each weight, the factorial ratio already counts all resulting partitions. Length $m>L$ gives zero. The coefficient of $\omega(X)$ is obtained by multiplying (7) by $(-1)^{N-m}$.

### Contributions with a nonsingleton ordinary block

Adjoining a new element to a set partition gives $S(q,s)=sS(q-1,s)+S(q-1,s-1)$ for $q\ge1,\ s\ge1$. For $q\ge2$, multiply this recurrence by $(s-1)!z^s$ and sum over $s\ge1$ to get
$$
 zC_q(z)=(1+z)A_{q-1}(z).
$$
Here $A_{q-1}(0)=0$, so $P_q(z)=A_{q-1}(z)/z$ is a polynomial with nonnegative coefficients and $C_q(-z)=(1-z)P_q(-z)$. In (6), select one ordinary block with $q\ge2$ and cancel its factor $1-z$ against the denominator. The remaining expression is a polynomial of the form $P(-z)$ with $P$ coefficientwise nonnegative. Its coefficient of degree $L-m$, multiplied by $(-1)^{L-m}$, is nonnegative. After applying $\omega$ the sign correction is $(-1)^{N-L}$, since $N-m+L-m\equiv N-L\pmod2$.

Every nonhook partition (one with at least two parts larger than $1$) arises solely from contributions of this kind. A hook can also arise this way if its sole nonsingleton block is ordinary and the center is a weight-one singleton. Thus the contributions still requiring a sign argument are exactly those for which all ordinary blocks are singleton.

### An alternating Stirling-sum inequality

Define $T(v,K)=\sum_{s=0}^{K}(-1)^s s!S(v,s)$ and $U(v,K)=(-1)^K T(v,K)$. We claim that whenever $R\ge1$, $0\le K<R$, $0\le\alpha_v\le\binom Rv$ for $0\le v\le R$, and $\alpha_R=1$,
$$
 \sum_{v=0}^R \alpha_v U(v,K)\ge0. \tag{8}
$$
For $v\le K$, the full sum $T(v,K)$ equals $(-1)^v$. Indeed, counting maps from a $v$-element set to an $x$-element set by equality partitions gives the polynomial identity $x^v=\sum_{s=0}^v S(v,s)(x)_s$ for the falling factorial $(x)_s$. Evaluate at $x=-1$, where $(-1)_s=(-1)^s s!$.

For $v\ge1,\ K\ge1$, put $w_s=(-1)^s s!S(v-1,s)$ and $w_{-1}=0$. The recurrence expresses the $s$-th term of $T(v,K)$ as $s w_s-s w_{s-1}$, including the zero term at $s=0$. Summation gives $K w_K-\sum_{s=0}^{K-1}w_s$. Consequently
$$
 U(v,K)=K\,K!\,S(v-1,K)+U(v-1,K-1). \tag{9}
$$
Since $U(v,0)=0$ for $v>0$, this is nonnegative for $v>K$ by induction. For $2\le K<v$, keep $K$ fixed elements of a $(v-1)$-element set in separate blocks. Each remaining element can be assigned independently to any one of these blocks. This gives $S(v-1,K)\ge K^{v-1-K}$ and hence
$$
 U(v,K)\ge K!\,K^{v-K}\ge 2^{K-1}2^{v-K}=2^{v-1}. \tag{10}
$$

When $K=0$ the left side of (8) is $\alpha_0$. When $K=1$ it is $\sum_{v\ge1}\alpha_v-\alpha_0$, which is nonnegative because $\alpha_R=1$ and $\alpha_0\le1$. When $K\ge2$, the term $v=R$ contributes at least $2^{R-1}$ by (10). Negative terms arise only for $v\le K$ with parity opposite to $K$, where $U(v,K)=-1$. Their total magnitude is at most $2^{R-1}$, because toggling a fixed element of an $R$-element set exchanges its even and odd subsets. This proves (8).

### The remaining hook contributions for $2\le L\le M$

For all ordinary blocks singleton, write $j$ for the center block weight and $t=N-j$ for the number of ordinary blocks. We require $t+1\le L$ and set
$$
 K=L-t-1,\qquad R=j-r=M-t .
$$
Then $j\ge N-L+1\ge r+1\ge2$ and $R-K=M-L+1\ge1$. With $C_1=1$, (6) gives $T(j-a,K)$. Summing just these contributions over all center weights, the coefficient of $p_jp_1^t$ divided by $(L-1)!$ is
$$
 H_j=\sum_{r\le a\le\min(j,M)} B_a\binom{N-a}{t}\,T(j-a,K). \tag{11}
$$
The binomial coefficient chooses the $t$ leaves outside the center block.

To apply (8), take a set $\mathcal U$ of $M$ elements with disjoint marked subsets $D_1,\ldots,D_s$ of sizes $d_1,\ldots,d_s$ and $r$ further elements. For the union $S$ of selected marked subsets, (2) counts center weight $a=r+|S|$ with the common factor $2^c$. The binomial factor in (11) counts choices of $E\subseteq\mathcal U\setminus S$ of size $t$, and the first argument of $T$ is $M-t-|S|$. Thus
$$
 2^{-c}H_j
   =\sum_{\substack{E\subseteq\mathcal U\\|E|=t}}
      \ \sum_{\substack{S\subseteq\mathcal U\setminus E\\
                         S\text{ a union of marked subsets}}}
          T\big(M-t-|S|,K\big). \tag{12}
$$
For fixed $E$, write $V=\mathcal U\setminus E$, so $|V|=R$. The sets $V\setminus S$ in the inner sum are distinct subsets of $V$, with the full set occurring once from $S=\varnothing$. If $\alpha_v$ is the number of such sets of size $v$, then $0\le\alpha_v\le\binom Rv$ and $\alpha_R=1$. By (8) the inner sum multiplied by $(-1)^K$ is nonnegative. This gives $(-1)^K H_j\ge0$. Applying $\omega$ adds $(-1)^{j-1}$, and $K+j-1=L-N+2j-2\equiv N-L\pmod2$. The remaining hook contributions therefore obey the same sign correction as the ordinary nonsingleton contributions. The all-singleton partition has $N>L$ blocks in this range and contributes zero. Since $N-L>r-1$, this completes the edge-bearing proof.

### Edgeless graphs

For edgeless $G$ every vertex maps independently to any of the $L$ target vertices for each of the $L!$ labelings. Thus
$$
 X=L!\mathcal T_L(p_1^N).
$$
If $L\ge N$, the result is $L!p_1^N$ and $\omega$ fixes it. For the null graph $N=0$ the sole map for each labeling gives the constant $L!$, with $p_\varnothing=1$.

For any $\lambda\vdash N$ of length $m\le L$, the edgeless version of (6) gives the exact coefficient
$$
 [p_\lambda]X
 =L!\,\frac{N!}{\Delta(\lambda)}
    [z^{L-m}]\frac{\prod_{q\in\lambda}C_q(-z)}{1-z}. \tag{13}
$$
The ratio counts set partitions of size type $\lambda$. Length $m>L$ gives zero. If $L<N$, at least one part in every contributing partition is at least $2$. Its $C_q(-z)$ supplies the cancellation, so the sign correction after $\omega$ is again $(-1)^{N-L}$. For every bipartite $G$, mapping its two sides to the endpoints of one target edge gives a homomorphism. Thus the finite labeling sum and its monomial lift are nonzero, so the sign correction in the theorem is unique. This completes the proof.

### Attribution

Eagles et al. posed the conjecture and established the large-star expansion for connected bipartite sources in journal Proposition 80 and preprint Proposition 9.7, both under $n\ge k_1$ and $n\ge k_2$ for the two side sizes. Their discussion extends the sign conclusion to sufficiently large targets when the two side sizes of each component have the same parity. Lin and Pierson established the large-star sign for edge-bearing bipartite sources without that parity condition. The condition $L-1\ge M$ means that $L-1$ bounds both sides in every bipartition, since the maximum possible side size is achieved by orienting all larger sides together. Lin and Pierson identify the additional change of basis required for smaller stars in §3.1. The small-target proof here uses the stable-partition refinement sum and the Stirling inequality from the Pro53 candidate. [Eagles et al., §9.4](https://arxiv.org/abs/2011.06063v2) · [Lin–Pierson, §3.1](https://arxiv.org/abs/2511.08665v1) · [Registered scope](https://github.com/the-omega-institute/trureturing/issues/37466#issuecomment-7308808030)

## Falsifier

Opposite-sign power-sum coefficients for the same source and target
with $L\ge2$ would refute journal Conjecture 79 and preprint
Conjecture 9.6. A single negative sign-corrected coefficient, or a
nonzero value for a nonbipartite source, would refute the corresponding
clause of the stronger sign formula.
[Registration](https://github.com/the-omega-institute/trureturing/issues/37466#issuecomment-7308808030)

## Evidence

The full written proof was independently reviewed and is available
with its attribution on the verification issue. For example,
$G=K_2\sqcup K_2$ and $L=2$ give four homomorphisms for each of two
target labelings, all yielding the same monomial. Thus
$X=8m_{(2,2)}=4(p_2^2-p_4)$ and
$\omega(X)=4p_2^2+4p_4$. This gives the direct normalization for the
two-edge example on the issue.
[Published proof](https://github.com/the-omega-institute/trureturing/issues/37466#issuecomment-7309542985) ·
[Issue #37466](https://github.com/the-omega-institute/trureturing/issues/37466)

## Triage

The scoped Lean check verifies the source sum, its lift, and the sign
proof. In `EaglesStar/Coloring.lean`, `EaglesStar.chromatic_at_target`
identifies the specialization of the lift with the original sum over
homomorphisms and bijective target labelings. The lift preserves the
ordinary monomial coefficients and assigns zero beyond the target length
cutoff. `EaglesStar.starPowerCoeff_expansion` and
`EaglesStar.starPowerCoeff_unique` recover the unique rational power-sum
coordinates in $N$ variables for a source of order $N$. In `EaglesStar.lean`,
`EaglesStar.edge_star_corrected` proves the stronger correction formula for
edge-bearing bipartite sources. `EaglesStar.eagles_conjecture79` also uses
the edgeless sign formula and nonbipartite vanishing to prove journal
Conjecture 79 and preprint Conjecture 9.6, with a common weak sign for each
source and each target with $L\ge2$.
[Coefficient bridge](../Blueprint/D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/Coloring.md) ·
[Common-sign theorem](../Blueprint/D5/S3/Combinatorics/Graph/Chromatic/EaglesStar.md)

The canonical first-freeze state records the compiled statement of
`EaglesStar.eagles_conjecture79`.
[Frozen state](../Golden/Frozen/state/D5/S3/Combinatorics/Graph/Chromatic/EaglesStar.lean.json)

## ASSUMED-UNVERIFIED

The endpoint's Reg mirror records its sign-correction witness. The
helper registrations listed in the audit require their own typed
realization and binding evidence.
Literature priority beyond the sources cited in the attribution remains
undetermined.
[Registration audit](https://github.com/the-omega-institute/trureturing/issues/37466#39-registration-audit-for-the-conjecture-79-d5-draft)
