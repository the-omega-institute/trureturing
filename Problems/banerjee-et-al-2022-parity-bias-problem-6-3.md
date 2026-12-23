---
slug: banerjee-et-al-2022-parity-bias-problem-6-3
bibkey: banerjee2022parity
doi: 10.1016/j.ejc.2022.103522
url: https://arxiv.org/abs/2111.10590v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Partitions/RestrictedEulerCancellation
---

# Banerjee et al., Problem 6.3

## Problem

An ordinary partition of weight $n$ is a multiset of positive sizes, with multiplicities $M_j$ and $\sum_{j\ge1}jM_j=n$. Banerjee et al. define $\ell_o$ and $\ell_e$ as the numbers of odd and even **parts**, so each copy of a size contributes separately. Let $P_S(n)$ count partitions in which every size in $S$ is absent. The paper's $p_o^S(n)$ and $p_e^S(n)$ count the strict classes $\ell_o>\ell_e$ and $\ell_e>\ell_o$. A tie belongs to neither. We include the empty partition at $n=0$ and put all counts at negative indices equal to zero. [Original partition convention, p. 1](https://arxiv.org/pdf/2111.10590v2#page=1) · [Definitions 1.1–1.2 and forbidden-set classes, p. 2](https://arxiv.org/pdf/2111.10590v2#page=2)

Problem 6.3 asks for both strict inequalities, for each integer $k>2$ and every integer $n>N(k)$,

$$
p_o^{\{k\}}(n)>p_e^{\{k\}}(n),\qquad
p_e^{\{1,k\}}(n)>p_o^{\{1,k\}}(n),
$$

and asks how the threshold behaves asymptotically. We take $N(k)$ to be the least nonnegative integer with the stated property for both signs. [Original Problem 6.3, p. 17](https://arxiv.org/pdf/2111.10590v2#page=17)

## Motivation

The unrestricted odd-majority sign and the reversed sign without ones are Theorems 1.3 and 1.5 of the source. These give the exact signs needed when $8\le n<k$, because size $k$ cannot occur at those weights. The frozen theorem `restricted_mul_one_sub` identifies deletion of an allowed size with Euler factor cancellation for ordinary restricted totals. The signed count below also records the odd-minus-even change caused by each copy. [Base theorems, p. 2](https://arxiv.org/pdf/2111.10590v2#page=2) · [Frozen motivation](../Golden/Frozen/state/D5/S3/Combinatorics/Partitions/RestrictedEulerCancellation.lean.json)

## Gap

To pass from size-by-size eventual positivity to a least-threshold statement as $k$ grows, one must handle weights where the extra forbidden size can occur. The proof gives a cutoff uniform over all $k\ge3$, including moving $k$ on either side of $n$. The bibliographic note specifies the odd-size prior result and the partial coverage for the no-one population. [Source and related results](../Library/Asymptotics/banerjee2022parity.md)

## Route

### Theorem

Set $T_0=\varnothing$, $T_1=\{1\}$, $S_i(k)=T_i\cup\{k\}$, $a_0=1/2$, $a_1=3/2$, and $s_j=(-1)^{j+1}$. Define

$$
c_i(k)=2^{-a_i}\bigl(1-s_k a_i/k\bigr).
$$

Denominators $P_{S_i(k)}(n)$ are positive for every $n\ge4$ and $k\ge3$. Use only twos at even weight and add an allowed odd part of size 3 or 5 at odd weight. Uniformly over all integers $k\ge3$, for each $i\in\{0,1\}$,

$$
\frac{p_o^{S_i(k)}(n)}{P_{S_i(k)}(n)}=c_i(k)+o(1),\qquad
\frac{p_e^{S_i(k)}(n)}{P_{S_i(k)}(n)}=1-c_i(k)+o(1),\qquad
\frac{P_{S_i(k)}(n)-p_o^{S_i(k)}(n)-p_e^{S_i(k)}(n)}
     {P_{S_i(k)}(n)}=o(1).
$$

There is an integer $n_*\ge8$ such that for every $n\ge n_*$ and every $k\ge3$ the normalized odd-minus-even biases in the two populations obey

$$
\frac{p_o^{S_0(k)}(n)-p_e^{S_0(k)}(n)}{P_{S_0(k)}(n)}\ge\frac16,\qquad
\frac{p_o^{S_1(k)}(n)-p_e^{S_1(k)}(n)}{P_{S_1(k)}(n)}\le-\frac1{40}.
$$

In particular both original strict inequalities hold, and $N(k)=7$ for every $k\ge n_*$.

### Counting identities and the conditional law

Write $D=\sum_{j\notin S}s_j M_j$. Let $C_S(n,d)$ count partitions of weight $n$ with $D=d$. Summing the geometric series for each allowed multiplicity gives the formal generating function

$$
\sum_{n,d} C_S(n,d)q^nz^d
 =\prod_{\substack{j\ge1\\j\notin S}}(1-q^jz^{s_j})^{-1}.
$$

For a finite set $I$ of allowed sizes and integers $r_j\ge0$, put $w=\sum_{j\in I} jr_j$. Removing the prescribed copies is a bijection from the partitions with $M_j\ge r_j$ for all $j\in I$ to the allowed partitions of $n-w$. With $M_j=r_j$ for all $j\in I$, the remaining parts additionally avoid $I$. Hence

$$
\#\{M_j\ge r_j,\ j\in I\}=P_S(n-w),\qquad
\#\{M_j=r_j,\ j\in I\}=P_{S\cup I}(n-w).
$$

In particular cancellation of the $k$ factor gives

$$
C_{T\cup\{k\}}(n,d)=C_T(n,d)-C_T(n-k,d-s_k),\qquad
P_{T\cup\{k\}}(n)=P_T(n)-P_T(n-k).
$$

The equalities include the empty partition when $n=k$. At fixed weight the multiplicities can be dependent. For example, at $n=4$ with size 5 forbidden, the survival probabilities for sizes 1 and 2 at one copy are $3/5$ and $2/5$, with intersection $1/5$.

Take $t=\pi/\sqrt{6n}$ for $n>0$. For every allowed $j$ choose independent $Z_j$ with $\Pr(Z_j=m)=(1-e^{-tj})e^{-tjm}$ for $m\ge0$, and let $L=\sum_{j\notin S}jZ_j$. Its expectation is finite for $t>0$, so $L$ is almost surely finite. The product of the factors $1-e^{-tj}$ is positive because $\sum_j e^{-tj}<\infty$. Each multiplicity vector of weight $n$ has probability $e^{-tn}$ times this same product. Conditioning on $L=n$ therefore gives the uniform partition law, with $tD$ represented by $t\sum_{j\notin S}s_jZ_j$ under the conditioning.

### A uniform local estimate for the conditioning

In the following estimates we permit deleting a fixed finite set of small sizes and one arbitrary size $k$. The estimates are uniform over $k$, with constants allowed to depend on the fixed set. In particular they apply after omitting a fixed initial segment to study the remaining coordinates. For $\mu=\mathbb E L$ the geometric mean and variance formulas give

$$
\mu=n+O(t^{-1}),\qquad
t^3\operatorname{Var}(L)\longrightarrow
v=\int_0^\infty \frac{x^2e^{-x}}{(1-e^{-x})^2}\,dx>0.
$$

For the mean, the sum before deletions is $t^{-1}\sum_{j\ge1}(tj)/(e^{tj}-1)$. The decreasing integrand has integral $\pi^2/6$, by expansion in $e^{-x}$ and summation of $\sum_{\ell\ge1}\ell^{-2}$. The error in its Riemann sum multiplied by $t$ is $O(t)$. A deletion changes the mean by at most $t^{-1}$. For the variance the displayed integrand extends continuously at zero and decays exponentially up to a polynomial. Each removed variance is at most $t^{-2}$ by $2\sinh(x/2)\ge x$.

The sum of the third absolute centered moments of $jZ_j$ is $O(t^{-4})$. Indeed for $r=e^{-tj}$, the third raw moment of $Z_j$ is $r(1+4r+r^2)/(1-r)^3$. Centering costs at most an absolute constant in the resulting upper bound. After extracting $t^{-3}$, the bound sums a function dominated by a constant times $x^3e^{-x}/(1-e^{-x})^3$ at $x=tj$. The function is bounded at zero and integrable with exponential decay at infinity. At $\theta=u t^{3/2}$, Taylor expansion of the centered characteristic factors thus has total cubic error $O(t^{1/2})$ on bounded $u$ intervals. Each factor differs from 1 by at most $\theta^2\operatorname{Var}(jZ_j)/2=O(t)$ and the sum of these bounds is $O(1)$. Taking logarithms adds total error $O(t)$. It follows that $\mathbb E e^{iu t^{3/2}(L-\mu)}$ tends to $e^{-vu^2/2}$ uniformly on bounded $u$ intervals and over $k$.

For the rest of the Fourier integral, take the consecutive block of sizes in $[b/t,c/t]$ for fixed $0<b<c$, omitting $k$ if necessary. For small $t$ the other fixed deletions lie below it. For each retained $j$ the modulus squared is

$$
\left|\mathbb E e^{i\theta jZ_j}\right|^2
 =\left(1+\frac{2r(1-\cos j\theta)}{(1-r)^2}\right)^{-1},
 \qquad r=e^{-tj}.
$$

Here $r$ is bounded away from 0 and 1, so the product of moduli is at most $\exp(-c_1\sum_j(1-\cos j\theta))$ with $c_1>0$. For $|\theta|\le\eta t$ with $\eta$ sufficiently small, the sum is bounded below by a positive constant times $t^{-3}\theta^2$ by the quadratic cosine bound. For $\eta t\le|\theta|\le At$ the Riemann sums for $1-\cos(x\theta/t)$, multiplied by $t$, tend uniformly to their integrals over $[b,c]$. The integrals have positive minimum on the compact range of nonzero frequencies $\eta\le|\theta/t|\le A$. For $At\le|\theta|\le\pi$, the consecutive-block exponential sum has modulus at most $1/|\sin(\theta/2)|\le\pi/|\theta|$. Taking $A>4\pi/(c-b)$ makes the full cosine sum smaller in absolute value than half the block length for small $t$. In the last two ranges one deletion costs at most 2 in the sum of $1-\cos j\theta$. The resulting lower bound is a positive constant times $t^{-1}$ in both ranges.

Fourier inversion now gives $\sup_m\Pr(L'=m)=O(t^{3/2})$ for any partial weight sum $L'$ that contains such a block. Additional independent factors have modulus at most 1. For the full sum $L$, rescale the integral near zero by $\theta=t^{3/2}u$. The bound there is Gaussian in $u$. The integral over the complement is $O(e^{-c_2/t})$ with $c_2>0$. For any fixed $B>0$ the phase $e^{-iut^{3/2}(m-\mu)}$ tends to 1 uniformly on bounded $u$ intervals when $|m-\mu|\le B/t$. Dominated convergence and the centered limit then give

$$
\Pr(L=m)=t^{3/2}\left((2\pi v)^{-1/2}+o(1)\right)
\qquad (|m-\mu|\le B/t),
$$

uniformly in $m$ in this range and over the arbitrary removed size. The same proof applies after deleting the head $j\le M$ for any fixed $M$, using that sum's own mean. In particular $\Pr(L=n)$ is bounded below by a positive constant times $t^{3/2}$ uniformly in the original populations.

### Uniform truncation of the signed statistic

Fix $M\ge1$. For a head $j\le M$ of weight $h$, its conditional probability relative to its unconditioned probability is $\Pr(L_{>M}=n-h)/\Pr(L=n)$. The local estimate makes this ratio tend to 1 uniformly for $h\le B/t$, since $|n-\mathbb E L_{>M}|=O_M(t^{-1})$. The block bound makes the ratio bounded uniformly in $h$ for small $t$. Also $t\mathbb E h\le M$, so the contribution of $h>B/t$ to the total variation bound is $O(M/B)$. Let $t\to0$ and then $B\to\infty$. Conditioning changes the fixed head's law by $o(1)$ in total variation, uniformly in $k$. Each allowed $tZ_j$ in the head tends to an exponential $E_j$ of rate $j$ by its survival function, and the unconditioned head has independent coordinates.

For the tail, the unconditioned signed mean has absolute value at most $2/(M+1)$. The alternating full tail in $j$ has mean terms of magnitude $t/(e^{tj}-1)$, decreasing to zero and bounded by $1/j$. Omitting $k>M$ costs at most another $1/(M+1)$. The scaled variance of each term is bounded by $j^{-2}$.

Partition the allowed coordinates into the block $G$ in $[1/t,2/t]$ and its complement. The latter contains the block in $[3/t,4/t]$. For either group $H$ and any nonnegative function $F$ of its coordinates, independence across groups gives

$$
\mathbb E[F\mid L=n]
\le \frac{\sup_m\Pr(L_{H^{c}}=m)}{\Pr(L=n)}\,\mathbb E F
\le C\,\mathbb E F
$$

with $C$ uniform in $k,n,M$ for large $n$. Apply this bound to the square of the scaled, unconditionally centered signed tail in each group. Their unconditioned second moments sum to at most $\sum_{j>M}j^{-2}$. Combining the groups by $(x+y)^2\le2x^2+2y^2$ and restoring the deterministic mean gives

$$
\mathbb E\!\left[\left(t\sum_{\substack{j>M\\j\notin S_i(k)}}s_j Z_j\right)^2
\;\middle|\; L=n\right]=O(M^{-1})
$$

uniformly for large $n$ and all $k\ge3$.

Along a sequence with $n\to\infty$ and $k$ fixed, the head limits are those of the signed exponential series with $S_i(k)$ removed. Along a sequence with $k\to\infty$, they are those with only $T_i$ removed. In either case the ordered limiting series converges in $L^2$ by the alternating series test for the signed means and summability of the independent centered variances $j^{-2}$. For any bounded Lipschitz test function, truncation of either series contributes an error bounded by the Lipschitz constant times the tail's first absolute moment. The uniform second-moment estimate and the limiting $L^2$ convergence let $M\to\infty$ after passing to the head limit. This proves weak convergence of the full scaled statistic in both cases. Each limiting series has a continuous law because it contains an independent exponential summand.

### Limiting probabilities and the least integer threshold

Let $X_a$ be the ordered signed exponential series with only $T_i$ removed, where $a=a_i$. Pair odd rates $2(m+a)$ with even rates $2(m+1)$ for $m\ge0$. Through any pair endpoint the ordered sum differs by at most one boundary term, which tends to zero in $L^2$. If $w=iu/2$, the characteristic function of the first $J$ pairs is

$$
\prod_{m=0}^{J-1}\frac{m+a}{m+a-w}\frac{m+1}{m+1+w}
=\frac{\Gamma(a-w)\Gamma(1+w)}{\Gamma(a)}
\frac{\Gamma(J+a)}{\Gamma(J+a-w)}
\frac{\Gamma(J+1)}{\Gamma(J+1+w)} .
$$

The last two ratios tend jointly to 1 by the Gamma ratio asymptotic, since their powers of $J$ cancel. The first factor is the characteristic function of $\frac12\log(Y/X)$ with independent $X\sim\operatorname{Gamma}(a,1)$ and $Y\sim\operatorname{Exp}(1)$, by the Gamma integral. Conditioning on $X$ gives $\Pr(X_a>x)=(1+e^{2x})^{-a}$. The density $f_a(x)=2ae^{2x}(1+e^{2x})^{-a-1}$ satisfies $f_a(0)=a2^{-a}$. [Gamma ratio formula](https://dlmf.nist.gov/5.11.E12)

For fixed $k$, write $X_a=W+s_kE_k$ with $W$ the deleted series and $E_k$ independent of $W$. When $s_k=1$,

$$
\Pr(X_a>0)-\Pr(W>0)=\mathbb E\!\left[e^{kW}\mathbf 1_{\{W<0\}}\right]
=f_a(0)/k.
$$

The first equality is the exponential survival formula. The second is the convolution density at 0, evaluated by conditioning on $W$. For $s_k=-1$ the same calculation gives $-\mathbb E[e^{-kW}\mathbf 1_{\{W>0\}}]=-f_a(0)/k$. In both cases the convolution density is continuous at 0 by dominated convergence, since the law of $W$ has no atom there. Thus the deleted series assigns mass $c_i(k)$ to the positive half-line. When $k\to\infty$ that mass in the limiting base law is $2^{-a}$. The strict positive and strict negative half-lines and the singleton $\{0\}$ are continuity sets of these laws. If the asserted uniform convergence of any of the three probabilities failed, a sequence of $n\to\infty$ and $k\ge3$ would have error bounded away from zero. Its $k$ values admit a constant subsequence or a subsequence tending to infinity. Both contradict the limits just proved and $c_i(k)\to2^{-a_i}$.

The minimum of $c_0(k)$ is $5/(6\sqrt2)$ at $k=3$, and the maximum of $c_1(k)$ is $11/(16\sqrt2)$ at $k=4$, by the parity of $k$ and monotonicity of $1/k$. The corresponding limiting infimum and supremum of the normalized biases are $5/(3\sqrt2)-1>1/6$ and $11/(8\sqrt2)-1<-1/40$. Squaring reduces these strict comparisons to $98<100$ and $3025<3042$, respectively. Uniform convergence gives the stated margins and both signs for some $n_*\ge8$.

Fix $k\ge n_*$. Both signs hold for $n\ge n_*$. For $8\le n<n_*$ we have $n<k$ and the original Theorems 1.3 and 1.5 apply to the unchanged base populations. At $n=7$, the partitions without 1 are $(7),(5,2),(4,3),(3,2,2)$, with signed differences $1,0,0,-1$. Exclusion of $k\ge8$ leaves the tie in the two majority counts. Thus 7 is the least common threshold under $n>N(k)$. [Original base theorems, p. 2](https://arxiv.org/pdf/2111.10590v2#page=2) · [Later proof of the no-one base sign, Theorem 3.1](https://arxiv.org/pdf/2301.09845v2#page=3)

## Falsifier

The phrase “all positive integers $n$” in Mahanta–Saikia–Sarma's Theorem 1.3 restatement of Kim–Kim fails literally. At $n=2$ the partitions $(2)$ and $(1,1)$ give $(p_o,p_e,\mathrm{ties})=(1,1,0)$ for every $k\ge3$. At $n=4,k=3$ the two odd-majority partitions are $(2,1,1)$ and $(1,1,1,1)$, and the two even-majority partitions are $(4)$ and $(2,2)$. The secondary range is therefore too broad at both weights. The eventual odd-size result agrees with the theorem above. [Secondary restatement, p. 2](https://arxiv.org/pdf/2301.09845v2#page=2) · [Kim–Kim primary bibliographic record](https://pure.seoultech.ac.kr/en/publications/refined-parity-biases-in-integer-partitions/)

For $k=3,4,5$, the $\{1,k\}$ counts tie at $n=9$, so $N(k)\ge9$ for these $k$ and any common cutoff under the strict $n>N$ convention is at least 9. At $(n,k)=(7,7)$ both requested signs hold. If $N(7)=7$, the signs would then hold for every $n>6$, contradicting minimality. The first $k$ from which $N(k)=7$ for all larger $k$ is therefore at least 8.

## Evidence

### Independent uniform coefficient estimate

The exact deletion identities also give a quantitative near-weight estimate independent of the Fourier argument. Put $A=2\pi/\sqrt6$, $\mu(x)=A\sqrt{x-1/24}$, and

$$
F(x)=\frac{e^{\mu(x)}(1-\mu(x)^{-1})}{4\sqrt3(x-1/24)},\qquad
F_\varnothing(x)=F(x),\qquad F_{\{1\}}(x)=F(x)-F(x-1).
$$

Truncating Rademacher's expansion at two terms with Lehmer's remainder gives $p(m)=F(m)+O(e^{A\sqrt m/2})$. The second term and the remainder are of this order, and the negative exponential in the first term is smaller. Since $P_{\{1\}}(m)=p(m)-p(m-1)$, the same absolute error applies to $P_T(m)-F_T(m)$ for either $T$. Differentiating $\log F$ twice gives $(\log F)'=A/(2\sqrt x)+O(x^{-1})$ and $(\log F)''=O(x^{-3/2})$. For the no-one case, integrate $F'$ over $[x-1,x]$ and use $F''/F'=A/(2\sqrt x)+O(x^{-1})$ there. Thus, for $b=1+|T|/2$ and large $x$, $F_T(x)\asymp x^{-b}e^{A\sqrt x}$ and $(\log F_T)'(x)=A/(2\sqrt x)+O(x^{-1})$. [Rademacher and Lehmer bounds, equations (4)–(5)](https://arxiv.org/pdf/1310.7982v2#page=2) · [Lemma 2.3](https://arxiv.org/pdf/1310.7982v2#page=3)

Let $t=A/(2\sqrt n)$, $U=16t^{-1}\log n$ and $\epsilon_n=n^{-1/2}\log^2 n$. For $k\le U$, integration of the logarithmic derivative gives $\log(F_T(n-k)/F_T(n))=-tk+O(k/n+k^2/n^{3/2})$. With $u=tk$ the error is $O(n^{-1/2}(u+u^2))=o(1)$ in that range. Subtracting the ratio from 1 has relative error $O(n^{-1/2})$ because $e^{-u}(u+u^2)/(1-e^{-u})$ is bounded on $u>0$. The absolute Rademacher errors remain exponentially small relative to $F_T(n)(1-e^{-tk})$, since $1-e^{-tk}\ge1-e^{-3t}\gg t$.

When $k>U$ and $n-k\ge n/2$, the smooth prefactors are comparable and $A(\sqrt n-\sqrt{n-k})\ge tk$, so $P_T(n-k)/F_T(n)\le C e^{-tk}$. When $0\le n-k<n/2$, the all-index bound $p(m)\le C e^{A\sqrt m}$ gives $C n^b e^{-tk}\le C' e^{-tk/2}$, since now $tk\ge A\sqrt n/4$. For $k>n$ the subtracted count is zero. These estimates establish, uniformly for $S=T\cup\{k\}$ with $k\ge3$,

$$
P_S(n)=F_T(n)(1-e^{-tk})(1+O(\epsilon_n)).
$$

For $0\le w\le U$, apply this estimate at $n-w$ and $n$. The smooth quotient is $e^{-tw}(1+O(\epsilon_n))$ by the logarithmic derivative, and the quotient of removal factors lies between 1 and $\sqrt{n/(n-w)}$ by monotonicity of $1-e^{-x}$ and of $(1-e^{-x})/x$ in opposite directions. For $w\le n/2$ the same factor quotient is at most $\sqrt2$ and the smooth quotient is at most $C e^{-tw}$. For $n/2<w\le n$, use $p(n-w)$ above and $tF_T(n)$ below up to absolute constants, giving $C n^{b+1/2} e^{-tw}\le C'e^{-tw/2}$. For $w>n$ the numerator vanishes. Consequently

$$
\frac{P_S(n-w)}{P_S(n)}=e^{-tw}(1+O(\epsilon_n))\quad(0\le w\le U),\qquad
0\le \frac{P_S(n-w)}{P_S(n)}\le C e^{-tw/2}\quad(w\ge0).
$$

These quotients apply directly to the joint survival law. They also give exclusion probability $(1-e^{-tk})(1+O(\epsilon_n))$ in the $T$ population and simultaneous exclusion probability $(1-e^{-t})(1-e^{-tk})(1+O(\epsilon_n))$ in the unrestricted population. The latter follows from $F_{\{1\}}(n)/F(n)=t(1+O(n^{-1/2}))$.

For a fixed head in either subsequence case, take $r_j=\lceil x_j/t\rceil$ in the joint survival law for fixed $x_j\ge0$. The first quotient estimate gives joint limiting survival $\exp(-\sum_j jx_j)$, yielding the same independent exponential head. To recover the full limit, write $R(w)=P_S(n-w)/P_S(n)$. In the scaled signed tail second moment, use $\mathbb E(M_j^2)=\sum_{r\ge1}(2r-1)R(jr)$ and $\mathbb E(M_jM_\ell)=\sum_{r,s\ge1}R(jr+\ell s)$ for $j\ne\ell$. Compare with the second moment of the signed tail of the independent $Z_j$, whose terms use $e^{-tw}$ in place of $R(w)$. The absolute error per survival is bounded by $C\epsilon_n e^{-tw}$ for $w\le U$ and $C n^{-4}e^{-tw/4}$ for $w>U$. For fixed $c=1$ or $1/4$, the sum of all the unsigned moment contributions with survival $e^{-ctw}$, after scaling by $t^2$, is $O((1+\log(1/t))^2)$. The geometric mean sum is $O(t^{-1}(1+\log(1/t)))$ by the harmonic bound up to $1/t$ and exponential decay above, and the scaled variance sum is at most $c^{-2}\sum_j j^{-2}$. Thus the two signed tail second moments differ by $O((\epsilon_n+n^{-4})(1+\log(1/t))^2)=o(1)$ uniformly in $k$ and the truncation point. The geometric mean and variance bounds above then give vanishing truncation error in this route as well.

### Exact checks

The integer recurrence starts with $C(0,0)=1$ and all other entries zero. In increasing order of allowed $j$, add $C(n-j,d-s_j)$ to $C(n,d)$ in increasing weight $n\ge j$. This implements the geometric factor, including repeated copies. Form each forbidden-$k$ row by shifted subtraction from the base row. Exact evaluation over $0\le n\le256,\ 3\le k\le257$ for each population gives only three failures with $n\ge8$ in that range, all at $n=9$. Size 257 represents every $k>256$ on the grid. The two smaller grids $0\le n\le18,\ 3\le k\le20$ and $0\le n\le20,\ 3\le k\le21$ were cross-checked by direct nonincreasing-part enumeration. These grids give bounded evidence and the following exact witnesses. [Public proof and finite checks](https://github.com/the-omega-institute/trureturing/issues/37516#issuecomment-7310317835)

| Forbidden sizes | $n$ | Odd majority | Even majority | Ties |
| --- | ---: | ---: | ---: | ---: |
| $\{3\}$ | 2 | 1 | 1 | 0 |
| $\{3\}$ | 4 | 2 | 2 | 0 |
| $\{1,8\}$ | 7 | 1 | 1 | 2 |
| $\{1,3\}$ | 9 | 1 | 1 | 2 |
| $\{1,4\}$ | 9 | 2 | 2 | 2 |
| $\{1,5\}$ | 9 | 2 | 2 | 2 |
| $\{7\}$ | 7 | 8 | 3 | 3 |
| $\{1,7\}$ | 7 | 0 | 1 | 2 |

The following standalone Lean check evaluates each witness, the two base rows at each of weights 7 and 8, and the integer comparisons used for the probability margins. The enumeration selects the largest remaining part and uses the selected part as the cap for the next call. At positive remaining weight it removes at least one unit, so initial fuel $n$ suffices. This kernel check covers its concrete evaluations.

~~~lean
import Init

def partitions : Nat → Nat → Nat → List (List Nat)
  | _, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | fuel + 1, n + 1, bound =>
    ((List.range (min (n + 1) bound)).map (· + 1)).flatMap
      (fun j => (partitions fuel (n + 1 - j) j).map (j :: ·))

def counts (n : Nat) (excluded : List Nat) : Nat × Nat × Nat :=
  let allowed := (partitions n n n).filter (fun p => !(p.any (fun j => excluded.contains j)))
  let odd := allowed.countP (fun p => 2 * p.countP (fun j => j % 2 == 1) > p.length)
  let even := allowed.countP (fun p => 2 * p.countP (fun j => j % 2 == 1) < p.length)
  (odd, even, allowed.length - odd - even)

theorem finiteChecks :
    counts 2 [3] = (1, 1, 0) ∧ counts 4 [3] = (2, 2, 0) ∧
    counts 7 [1, 8] = (1, 1, 2) ∧
    counts 9 [1, 3] = (1, 1, 2) ∧ counts 9 [1, 4] = (2, 2, 2) ∧
    counts 9 [1, 5] = (2, 2, 2) ∧
    counts 7 [7] = (8, 3, 3) ∧ counts 7 [1, 7] = (0, 1, 2) ∧
    counts 7 [] = (9, 3, 3) ∧ counts 7 [1] = (1, 1, 2) ∧
    counts 8 [] = (14, 6, 2) ∧ counts 8 [1] = (2, 5, 0) ∧
    98 < 100 ∧ 3025 < 3042 := by decide

#print axioms finiteChecks
~~~

## Triage

The written theorem resolves both signs and the eventual least threshold, and gives uniform limiting proportions. The public settlement covers the two signs, stabilization at 7 and the fixed-$k$ limiting values. [Public result](https://github.com/the-omega-institute/trureturing/issues/37516#issuecomment-7310317835) · [Forecast settlement](https://github.com/the-omega-institute/trureturing/issues/37516#issuecomment-7310318642)

## ASSUMED-UNVERIFIED

The optimal common cutoff and the first stabilization index have numerical lower bounds above. Numerical upper bounds and their exact values have yet to be extracted. The full analytic argument and the original universal endpoint have written proofs with finite Lean evidence. The local limit, uniform conditioning and tails, Gamma law and infinite-weight threshold argument remain outside the Lean check. The original text of Kim–Kim's Theorem 2 and its exact finite range remain unverified, as does historical priority for the remaining clauses. [Bibliographic scope](../Library/Asymptotics/banerjee2022parity.md)
