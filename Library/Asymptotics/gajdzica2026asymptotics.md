---
bibkey: gajdzica2026asymptotics
authors: Krystian Gajdzica, Robin Visser, Maciej Zakarczemny, Błażej Żmija
year: 2026
title: Asymptotics for the Rectangle and Box Partition Functions
doi: 10.48550/arXiv.2611.37813
url: https://arxiv.org/pdf/2611.37813v1
claim: "Theorem 1.2 gives the fixed-width leading equivalent. Section 6(1) asks for the rate of convergence of the packing ratio, an effective error in the equivalent, and the growing-width range."
strata_touched: []
license: citation-only
triage: anchor
---

# Effective rectangle partition asymptotics

## Verified locator

Krystian Gajdzica, Robin Visser, Maciej Zakarczemny and Błażej Żmija,
*Asymptotics for the Rectangle and Box Partition Functions*,
arXiv:2611.37813v1, DOI 10.48550/arXiv.2611.37813. The type equivalence is in §1.1 and
the relaxed count is in §2.1. Theorem 1.2 gives the fixed-width leading
equivalent. Lemma 2.6 states the four packing conditions, Example 3.5 and
Lemma 3.6 give width-pattern slack, and §4.1 transfers the leading
coefficient estimate to tilings. Section 6(1) poses the quantitative
questions. [Versioned paper](https://arxiv.org/pdf/2611.37813v1)

The derivations below develop the packing rate and coefficient error in
§6(1). The public proof comment posted by GitHub user `loning` gives an
independent quantitative packing argument via paired rods. The preprint
separately credits Tony Newton in §1.2 and reference [17] for a private
derivation of the fixed-width leading equivalent.
[Independent public proof](https://github.com/the-omega-institute/trureturing/issues/37103#issuecomment-7300321500) ·
[Problems dossier](../../Problems/gajdzica-et-al-2026-rectangle-partition-error-terms.md) ·
[Registered target](https://github.com/the-omega-institute/trureturing/issues/37103#issuecomment-7299823797)

## Main estimates

Let $1\le m\le n$ be integers. We count multisets of rectangles with positive integer sides, identifying a rectangle with its axis-parallel quarter-turn. Multiple tilings of a multiset count once. Write $p(m,n)$ for the tilable count and $U_m(N)$ for the relaxed count of multisets of types $(a,c)$ with $1\le a\le m$ and $c\ge a$, of total area $N$. The shorter side determines the type's width in the relaxed model of §2.1.

Put
$$
 N=mn,\quad Z=\zeta(2),\quad H_m=\sum_{a=1}^m a^{-1},\quad A=ZH_m,\quad t=\sqrt{A/N},\quad
 B=m^2/2,\quad C=(m!)^{m-1/2}(2\pi)^{-m/2},\qquad
 \mathcal L_m(N)=\frac{C}{2\sqrt{\pi A}}t^{B+3/2}e^{2A/t}.
$$
When discussing $U_m(N)$ alone, $N$ may be any positive integer and $t=\sqrt{A/N}$. Let $\mathcal D$ be the multiset $\{ac:1\le c<a\le m\}$. Put
$$
 D=-\frac{m(m+1)(3m^2-m-1)}{48},
 \qquad c_1=D-\frac{(2B+1)(2B+3)}{16A},
$$
$$
 c_2=\frac{D^2}{2}+\frac1{24}\sum_{d\in\mathcal D}d^2
      -\frac{D(2B+3)(2B+5)}{16A}
      +\frac{(2B-1)(2B+1)(2B+3)(2B+5)}{512A^2}.
$$

For each fixed $m\ge2$, §2 gives $B_m,b_m,N_m>0$ explicitly and, for every $n\ge N_m$,
$$
 \frac{U_m((m-1)n-1)}{U_m(mn)}
 \ \le\ 1-\frac{p(m,n)}{U_m(mn)}
 \ \le\ B_m e^{-b_m\sqrt n}.
$$
The lower ratio is at least $e^{-2\sqrt{Amn}}$ for all $n\ge m$. Hence the negative logarithm of the defect has order $\sqrt n$. For $m=1$ the defect is zero. The sharp fixed-width logarithmic rate is given below for $m=2$.

For each fixed width and each fixed truncation order, §3 gives a computable relative expansion and remainder for both counts. In particular,
$$
 \frac{p(m,n)}{\mathcal L_m(mn)}=1+c_1t+c_2t^2+O_m(t^3).
$$
Substitution of $N=mn$ gives exactly the leading expression of Theorem 1.2. Section 4 gives the sufficient growing-width regime $m^4=o(\log n)$.

## 1. Exact-area conditioning

Set $N=mn$, $Z=\zeta(2)=\sum_{j\ge1}j^{-2}$, $D_{\rm pack}=A/m$ and $t=\sqrt{A/N}$, the parameter of the paper. Then $t^2n=D_{\rm pack}$, $1\le Z\le2$ and $1/m\le D_{\rm pack}\le2$. For each allowed $(a,c)$ take an independent geometric multiplicity $X_{a,c}$ with
$$
 \mathbb P_t(X_{a,c}=j)=(1-e^{-tac})e^{-tacj}\quad(j\ge0).
$$
Define $T=\sum_{a,c}acX_{a,c}$ and $W_a=\sum_{c\ge a}c X_{a,c}$. The total area has finite expectation, since the tail of $\sum_{a,c} ac/(e^{tac}-1)$ decays exponentially in $c$. Any particular multiset of area $N$ has probability $e^{-tN}/\Phi(e^{-t})$, where $\Phi(e^{-t})=\prod_{a=1}^m\prod_{c\ge a}(1-e^{-tac})^{-1}$. Thus conditioning on $T=N$ is uniform. For $n\ge m$ a sorted type fits individually exactly when $a\le m$ and $c\le n$. Indeed the short side must fit the width, and neither side can exceed the longest side of the host. Conversely orient $a$ along the width and $c$ along the length. The packings below place the shorter side across the width.

Here are explicit probability bounds for conditioning, with a direct proof. Write $\mu_Y=\mathbb E_tY$ for $Y=T$ or $Y=T-X_{1,1}$ and set
$$
 F_*=2^{-24},\quad E=2^{-34m},\quad J_*=\frac{4}{F_* E},\quad C_{\rm mean}=\frac{m(m+1)}{2},\qquad
 t_F=\min\left\{\frac1{64},\, J_*^{-2},\,
 ((C_{\rm mean}+2)J_*+32mJ_*^3)^{-2},\, (E F_*^2/64)^2\right\}.
$$
For $0<t\le t_F$, set $c_-=E/16$, $c_+=4097$. For every integer $v$,
$$
 \mathbb P_t(Y=v)\ \le\ c_+t^{3/2},\qquad
 \mathbb P_t(Y=v)\ \ge\ c_-t^{3/2}\quad\text{if }|v-\mu_Y|\le (C_{\rm mean}+2)/t. \tag{1}
$$
At $t=\sqrt{A/N}\le t_F$ the lower bound applies to $Y=T,v=N$.

For the mean comparison, let $f(x)=x/(e^x-1)$ with $f(0)=1$. It is decreasing because its reciprocal is $\int_0^1 e^{ux}\,du$. Expanding $1/(e^x-1)$ and integrating each nonnegative term gives $\int_0^\infty f(x)\,dx=Z$. The right-endpoint Riemann sum with mesh $at$ is at most the integral and at least the integral minus $at$, because the left-endpoint sum adds $at f(0)$. The contribution of footprint $a$ to $\mathbb E_t T$ is $t^{-1}\sum_{c\ge a} f(atc)$. Omitting the terms $1\le c<a$ costs at most $(a-1)/t$. Consequently
$$
 0\le A/t^2-\mathbb E_t T\le C_{\rm mean}/t. \tag{2}
$$
Also $\mathbb E_t X_{1,1}=1/(e^t-1)\le1/t$.

For the modulus bound in (1), use just the factors for rods $2\le c\le M=\lfloor1/t\rfloor$. The magnitude of the characteristic function of $cX_{1,c}$ is
$$
 \left(1+\frac{4q}{(1-q)^2}\sin^2(c\theta/2)\right)^{-1/2},
 \qquad q=e^{-tc}.
$$
Here $q\ge1/4$ gives $4q/(1-q)^2\ge1$. Applying $\log(1+x)\ge x/2$ to $x=\sin^2(c\theta/2)$ bounds the modulus of the product by $\exp(-\tfrac14\sum_{c=2}^M\sin^2(c\theta/2))$. For $0\le|\theta|\le 8/M$, put $h=\lfloor M/8\rfloor$. Then $h\ge M/16$ and $h\ge8$. For $\lceil h/2\rceil\le c\le h$, use $c|\theta|/2\le1/2$ and $\sin x\ge x/2$ on $[0,1/2]$. The sine-square sum is at least $h^3\theta^2/128$, hence at least $M^3\theta^2/2^{19}$. Since $M\ge1/(2t)$, this gives $\exp(-F_*\theta^2/t^3)$. For $8/M\le|\theta|\le\pi$, the geometric series gives $|\sum_{c=2}^M e^{ic\theta}|\le1/|\sin(\theta/2)|\le\pi/|\theta|\le M/2$. The sine-square sum is then at least $(M-1)/2-M/4\ge M/8$. Together these estimates show
$$
 |\mathbb E_t e^{i\theta Y}|\le
 \begin{cases}
  e^{-F_*\theta^2/t^3} & (|\theta|\le t),\\
  e^{-F_*/t} & (t\le|\theta|\le\pi).
 \end{cases} \tag{3}
$$
The second bound uses $t\le8/M$ and the preceding two estimates on their respective ranges. Fourier inversion follows by integrating each integer Fourier monomial. The first integral in (3), divided by $2\pi$, is at most $t^{3/2}/\sqrt{F_*}$, and $e^{-F_*/t}\le 2t^2/F_*^2\le t^{3/2}$. This proves the upper bound in (1).

For the lower bound, the characteristic function is the exponential of the absolutely convergent series
$$
 \sum_{(a,c)\ {\rm used}}\sum_{j\ge1}
 \frac{e^{-tacj}}{j}\bigl(e^{iacj\theta}-1\bigr).
$$
Here the used types are all types for $T$, and omit $(1,1)$ for $T-X_{1,1}$. Taylor expansion gives $i\mu_Y\theta-\sigma_Y^2\theta^2/2+R(\theta)$ in the exponent, with $\sigma_Y^2\le16A/t^3$ and $|R(\theta)|\le16A|\theta|^3/t^4$. In detail, for $r=2,3$ the coefficient sum before dividing by $r!$ is bounded by
$$
 \sum_{a=1}^m\sum_{j\ge1}j^{r-1}\sum_{c\ge1}(ac)^r e^{-tacj}
 \le 2^{r+1}r! A\,t^{-r-1}.
$$
For the inner sum use $x^r e^{-x/2}\le2^r r!$ at $x=tacj$, followed by $\sum_{c\ge1} e^{-tacj/2}\le2/(taj)$. The bound on the third-order Taylor remainder is the integral remainder for $e^{ix}$.

In Fourier inversion for $Y=v$, set $\theta=y t^{3/2}$. On $|y|\le J_*$ the absolute phase of the displayed exponent after multiplying by $e^{-iv\theta}$ is at most $((C_{\rm mean}+2)J_*+32mJ_*^3)\sqrt{t}\le1$, by $A\le2m$. The real part of the Fourier integrand is nonnegative there. On $|y|\le1$ it is at least $\tfrac12 e^{-8A-1}\ge E/2$. Here $\cos(1)\ge1/2$ and $e^{8A+1}\le 3^{17m}<2^{34m}$. The interval $|y|\le J_*$ lies in $|\theta|\le t$. By (3), the integral of the modulus outside this interval is bounded by
$$
 2t^{3/2}\int_{J_*}^{\infty}e^{-F_*y^2}\,dy+2\pi e^{-F_*/t}
 \ \le\ Et^{3/2}/4+Et^{3/2}/4 .
$$
The first term follows from $\int_{J_*}^\infty e^{-F_*y^2}dy\le1/(2F_*J_*)$. The second uses $e^{-F_*/t}\le2t^2/F_*^2$, $\pi<4$, and the bound on $\sqrt t$ in $t_F$. The integral on $|y|\le1$ contributes at least $Et^{3/2}$ before division by $2\pi$. This proves (1).

## 2. Effective exponential packing at fixed width

Take $m\ge2$. For $2\le a\le m$, let $q_a=\lfloor m/a\rfloor$ and $Q_a$ be a row of $q_a$ slots of width $a$ and $m-aq_a$ slots of width one. Define
$$
 x_a=\frac{m}{H_ma^2}\ (1\le a\le m),\quad
 \omega_a=x_a/q_a,\quad \omega=\sum_{a=2}^m\omega_a,\quad
 \lambda_a=\omega_a/\omega,\quad \lambda_{\min}=\min_{a\ge2}\lambda_a.
$$
The all-unit pattern of Example 3.5 and Lemma 3.6 supplies strict slack. With $h=\lceil m/2\rceil$, for $2\le a\le h$ the remainder $z=m-aq_a\le a-1$ gives
$$
 \frac{z}{a^2q_a}=\frac{z}{a(m-z)}<\frac1{m-a+1}.
$$
For $h<a\le m$, $q_a=1$ and $(m-a)/a^2 <m/(a(a-1))-1/a$. The latter range is nonempty. Summing these bounds yields
$$
 \sum_{a=2}^m\frac{m-aq_a}{a^2q_a}
 < H_{m-1}-H_{m-h}+m(1/h-1/m)-(H_m-H_h)
 =1-1/m
$$
because $H_h-H_{m-h}=(2h-m)/h$. Since $m/(a^2q_a)=1/a+(m-aq_a)/(a^2q_a)$, this gives $0<\omega<1-1/(mH_m)$. Thus the normalized slab weights are positive rationals with sum one. [Original preprint, Example 3.5 and Lemma 3.6](https://arxiv.org/pdf/2611.37813v1)

The normalized slabs have the following positive slack and reserve parameters
$$
 \gamma=\min_{a\ge2}(q_a\lambda_a-x_a),\qquad
 \delta=\min\{\gamma/(8m),\,\lambda_{\min}/4\},\qquad
 k=m(m-1),\qquad
 \alpha=\min\{1/(2m),\,\gamma/(4m^2),\,1/(128k)\}.
$$
Use $L=\lfloor\alpha/t^2\rfloor$. Require $n\ge\max(m,\,16m/\gamma,\,4/\lambda_{\min})$ and $t\le\alpha$, which ensures $L\ge1$. In particular $L\le n/2$. Consider the conditions
$$
 c\le L\text{ for every present type},\qquad
 W_a\le(x_a+\gamma/4)n\text{ for all }a\ge2. \tag{4}
$$

For each $a=2,\ldots,m$, use one slab of longitudinal length $\ell_a=\lfloor\lambda_a n\rfloor$, assigning all leftover length to the slab of $Q_m$. Thus all lengths are integers and sum to $n$. For the pieces of width $a$ use only the $q_a$ tubes of width $a$ in $Q_a$, shortening each available capacity by $\lceil\delta n\rceil$. The available capacities are nonnegative because $\ell_a\ge\lambda_{\min}n-1$ and $n\ge4/\lambda_{\min}$. The total available length for width $a$ is at least
$$
 q_a\lambda_a n - q_a\delta n-2q_a \ \ge\ (x_a+3\gamma/4)n .
$$
Here $q_a\delta\le\gamma/8$ and $2q_a\le\gamma n/8$. Its slack over $W_a$ is at least $\gamma n/2$, whereas the $q_a$ tubes require at most $q_aL\le\gamma n/4$ of slack.

The next-fit rule puts items into the current bin in any order and moves to the next bin if the next item does not fit, retrying that item. For items of length at most $L$, every abandoned bin wastes less than $L$. A failure after the last bin therefore implies that already placed items sum to more than the sum of capacities minus $L$ times the number of bins. This proves the sufficient slack bound, with arbitrary nonnegative integer capacities. Applying it to the shortened tubes places all width-$a$ pieces from the start of their tubes. Split each remaining width-$a$ tube end into $a$ unit-width lanes. Each new lane has length at least $\lceil\delta n\rceil$, and each original unit lane has length $\ell_a\ge \delta n$. There are exactly $m$ unit lanes per slab, hence $k$ in all. They have total capacity $N-\sum_{a\ge2}aW_a=W_1$. Assigning the leftover length to $Q_m$ avoids short lanes from a separate rounding slab.

### Rod reserves and exact filling

Let $u=\lfloor1/t\rfloor$ and $p_0=1/1024$. Put
$$
 \rho=\min\{p_0/(64k),\,\delta/(24mk)\},\qquad
 d=\lceil1/\rho\rceil,\qquad r=\lceil\rho/t\rceil,\qquad
 B_{\rm win}=\lfloor1/(2kt)\rfloor .
$$
Assume $t\le\min\{1/4,\rho/d,1/(16kd)\}$. Then $B_{\rm win}\ge4d$, $B_{\rm win}\ge1/(4kt)$, and $r+d-1\le2\rho/t$. Starting at length $\lceil2/t\rceil$, form $2(k-1)$ disjoint consecutive windows of $B_{\rm win}$ lengths each. All windows lie between $2/t$ and $3/t$, since their total length is at most $1/t$ and $\lceil2/t\rceil-1<2/t$.

For each $i=1,\ldots,k-1$, use two distinct windows. In the first, for each complete block of $2d$ consecutive lengths pair the first $d$ with the last $d$ in order, so each pair differs by $d$. In the second window pair adjacent lengths in order. Each candidate family has at least $B_{\rm win}/4\ge1/(16kt)$ pairs, because $d\lfloor B_{\rm win}/(2d)\rfloor\ge B_{\rm win}/2-d$ and $\lfloor B_{\rm win}/2\rfloor\ge B_{\rm win}/4$. A pair succeeds if each of its two rod lengths occurs at least once. Assume every first window has at least $r$ successes and every second has at least $d-1$. Choose exactly these numbers of successful pairs and reserve one copy of each leg. Distinct lengths make all these copies simultaneously available. Their combined length over the entire box is at most
$$
 (6/t)(k-1)(r+d-1)\le 12k\rho/t^2\le\delta/(2mt^2)\le \delta n/2 .
$$
For each pair belonging to lane $i$, assign the shorter rod to lane $i$ and the longer rod to lane $k$. These assignments fit even if considered together in a single lane, since each lane starts with capacity at least $\delta n$. Deduct their lengths before packing the other rods.

Let $S=\sum_{c\le u}c X_{1,c}$ and assume $S\ge1/(64t^2)$. These short rods do not belong to any reserve pair. After deducting the reserves, the sum of capacities exceeds the total length of the ordinary rods of length greater than $u$ by exactly $S$. Since $kL\le1/(128t^2)$, next-fit places all such ordinary long rods. Call the remaining capacities $b_i$. The ordinary short rods have total length $\sum_i b_i$.

Process lanes $1,\ldots,k-1$ in order with the short rods in any fixed order, stopping in each lane when the next rod would overflow or when the lane is full. At the start of lane $i$, the unplaced length is at least $b_i$, because it equals the sum of all unprocessed capacities plus the earlier unused gaps. Hence empty inventory cannot leave a positive gap in the current lane. If a positive gap $g_i$ remains, the first rejected rod has length at most $u$, so $0\le g_i<u$. Since $rd\ge1/t$, write
$$
 g_i=d\lfloor g_i/d\rfloor+(g_i\bmod d),\qquad
 \lfloor g_i/d\rfloor\le r,\qquad g_i\bmod d\le d-1 .
$$
Reverse the indicated number of large-increment pairs and adjacent pairs for lane $i$. This increases its assigned reserve length by exactly $g_i$, and reduces the reserve lengths assigned to lane $k$ by the same amount. After all switches lane $k$ has space $b_k+\sum_{i<k}g_i$, the total length of the unplaced short rods. Assign them all to it. The final assignment uses each original rod exactly once and fills each lane exactly. Within each lane lay the assigned rods consecutively. This construction permits the long rods to keep their assigned lane while rearranging their longitudinal order. The reserve uses only the paired rods and all exchanges stay within their assigned lane pairs.

### Failure probabilities and effective thresholds

All failures in the sufficient conditions of §2 have the following unconditional bounds. A union bound combines the rows.

| Failure | Bound at $t=\sqrt{A/(mn)}$ |
|---|---|
| A present type has $c>L$ | $(2m/t)e^{-\alpha/t}$ |
| A specified $a\ge2$ exceeds its length bound in (4) | $e^{-s\gamma/(8mt)}$, with $s=\min\{1/2,\gamma/(32m)\}$ |
| Ordinary short rod mass is less than $1/(64t^2)$ | $e^{-1/(128t)}$ |
| A specified window lacks its required number of pairs | $e^{-p_0/(128kt)}$ |

For the first row sum $e^{-tac}$ over $a$ and $c>L$, using $L+1>\alpha/t^2$ and $1-e^{-t}\ge t/2$ for $t\le1$. For the second row,
$$
 \log\mathbb E_t e^{stW_a}
 =\int_0^s t\sum_{c\ge a}\frac{c}{e^{(a-v)tc}-1}\,dv
 \le \frac Zt\left(\frac1{a-s}-\frac1a\right).
$$
For any $0<s<a$, use the decreasing Riemann sum for $f$ from §1 with mesh $(a-v)t$. The integration identity follows by differentiating the geometric-factor logarithms, with uniform convergence for $0\le v\le s<a$. Since $x_a D_{\rm pack}=Z/a^2$, Markov's inequality gives an exponent at most $t^{-1}(Zs^2/[a^2(a-s)]-s\gamma D_{\rm pack}/4)$. By $Z\le2$, $a-s\ge a/2$ and the choice of $s$, the first part is at most $4s^2\le s\gamma/(8m)$. Use $D_{\rm pack}\ge1/m$ for the second part.

For the two reserve bounds, a sum of $J$ independent Bernoulli indicators of success probabilities at least $p$ has probability at most $\exp(-pJ/8)$ to be below $pJ/2$. Indeed apply Markov to $2^{-\sum I}$ and use $1-p/2\le e^{-p/2}$ and $\log 2\le3/4$. For the short rods use the lengths $\lceil1/(2t)\rceil,\ldots,\lfloor1/t\rfloor$. There are $J\ge1/(4t)$ of them, each occurs with probability at least $e^{-1}\ge1/4$, and $J/8$ successes contribute length at least $1/(64t^2)$. For each window, the candidate pairs use disjoint length types. Both legs of each pair occur with probability $e^{-t(c+c')}\ge e^{-6}>p_0$. There are $J\ge1/(16kt)$ pairs, and each required count is at most $r+d-1\le2\rho/t\le p_0/(32kt)\le p_0J/2$.

Set
$$
 \kappa=\min\{\alpha,\,s\gamma/(8m),\,1/128,\,p_0/(128k)\},
 \qquad
 t_0=\min\{t_F,\,\alpha,\,1/4,\,1/(4C_{\rm mean}),\,\rho/d,\,1/(16kd)\}.
$$
One may take $N_m=1+\lceil\max\{m,16m/\gamma,4/\lambda_{\min},2/t_0^2\}\rceil$, which ensures all deterministic bounds and $t\le t_0$ because $D_{\rm pack}\le2$. For $n\ge N_m$ the union of sufficient-condition failures has conditional probability bounded by
$$
 \frac{3m+2k-2}{c_-}\,t^{-5/2} e^{-\kappa/t}. \tag{5}
$$
Indeed $\mathbb P_t(\mathcal E\mid T=N)\le\mathbb P_t(\mathcal E)/(c_-t^{3/2})$ for each failure. Successful conditions imply tileability, so (5) also bounds the defect. The factor $t^{-5/2}$ can be absorbed by $e^{\kappa/(2t)}$ using $e^x\ge x^3/6$ and $t\le1$. This gives
$$
 B_m=\frac{48(3m+2k-2)}{c_-\kappa^3},
 \qquad b_m=\frac{\kappa}{2\sqrt{D_{\rm pack}}}.
$$
For the registered bound $C_m\log(2n)/\sqrt n$, take $C_m=B_m/(b_m\log2)$ using $e^{-b_m\sqrt n}\le1/(b_m\sqrt n)$. For $m=1$ take $C_1=1$, $N_1=1$.

For the lower bound, when $m\ge2$ and $n\ge m$, the multiset with one $1\times(n+1)$ rod and $mn-n-1$ squares is counted by $U_m(mn)$. Its rod exceeds both host sides in its longest dimension, so both permitted orientations fail. Appending this rod to any relaxed multiset of area $N-n-1$ gives an injection into the defect. This proves the stated lower ratio and, by the all-square preimage, the bound $1/U_m(mn)$. For $v>0$, expanding the logarithms of the generating function gives
$$
 \log\Phi(e^{-v})=\sum_{a=1}^m\sum_{c\ge a}\sum_{j\ge1}\frac{e^{-vacj}}j
 \le \sum_{a=1}^m\sum_{j\ge1}\frac1{va j^2}=\frac A v
$$
by $1/(e^{vaj}-1)\le1/(vaj)$. Coefficient positivity yields $U_m(N)\le e^{tN}\Phi(e^{-t})\le e^{2A/t}$, which proves the claimed lower bound. For $m=1$, each multiset counted by $U_1(n)$ is a list of lengths of sum $n$ up to permutation and tiles the host in one lane.

### The exact mean saddle

The nominal parameter $t$ has the mean offset (2). Defining the exact saddle by $\mathbb E_v T=N$ gives a unique solution $v$ with $v\le t$ and $t-v\le (C_{\rm mean}/A)t^2$. Existence and uniqueness follow from continuity and strict decrease of $\mathbb E_vT$, its lower bound $A/v^2-C_{\rm mean}/v$ as $v\downarrow0$, and its limit zero as $v\to\infty$. The quantitative claim follows from $A/v^2-C_{\rm mean}/v\le N=A/t^2$, after multiplying by $v^2t^2$ and dividing by $A(t+v)$. If $t\le A/(4C_{\rm mean})$, then $v\ge3t/4$. For each fixed event $\mathcal E$ defined with the nominal $t$,
$$
 \mathbb P_v(\mathcal E)\le
 e^{64 C_{\rm mean}^2 t/A}\,\mathbb P_t(\mathcal E)^{1/2}. \tag{6}
$$
In fact the density ratio is $e^{(t-v)T}\Phi(e^{-t})/\Phi(e^{-v})$, whose second moment under $\mathbb P_t$ is $\exp(g(2v-t)+g(t)-2g(v))$, where $g(y)=\log\Phi(e^{-y})$. The variance bound in §1 is $g''(y)\le16A/y^3$. Since $2v-t\ge t/2$, the exponent of the second moment is at most $128A(t-v)^2/t^3$. Cauchy–Schwarz proves (6). The conditional law is independent of which parameter is used. The local estimate (1) applies at $v$ whenever $v\le t_F$, in particular when $t\le t_F$.

## 3. Effective coefficient expansion

### Euler product and the eta transformation

Define $P(x)=\prod_{j\ge1}(1-x^j)^{-1}$ and let $\mathcal D$ be the multiset of integers $ac$ for $1\le c<a\le m$. For $|x|<1$,
$$
 F(x)=\sum_{N\ge0}U_m(N)x^N
 =\prod_{a=1}^{m}\prod_{c\ge a}(1-x^{ac})^{-1}
 =\prod_{d\in\mathcal D}(1-x^d)\prod_{a=1}^{m}P(x^a).
$$
The factor with $a=c=1$ records unit squares. Removing $j$ squares gives the exact coefficient ratio $U_m(N-j)/U_m(N)$ for their conditional upper tail. All coefficient indices below zero have coefficient zero.

Let $x=\xi e^{-z}$ with $\xi=e^{2\pi i h/k}$, $k\ge1$, $(h,k)=1$, $\Re z>0$. Let $g_a=(a,k)$, $k_a=k/g_a$, $h_a=ah/g_a$, and choose $d_a h_a\equiv 1\bmod k_a$ (use $d_a=0$ at $k_a=1$). Use the principal square root and the Dedekind sum
$$
 s(b,k)=\sum_{j=1}^{k-1}((j/k))((bj/k)),\qquad
 ((u))=\begin{cases}u-\lfloor u\rfloor-1/2& u\notin\mathbb Z,\\0&u\in\mathbb Z.\end{cases}
$$
The exact transformation is
$$
 P(x^a)=e^{\pi i s(h_a,k_a)}
 \left(\frac{k_a a z}{2\pi}\right)^{1/2}
 \exp\left(\frac{\zeta(2)}{a k_a^2 z}-\frac{a z}{24}\right)
 P\left(\exp\left(-\frac{2\pi i d_a}{k_a}
                 -\frac{4\pi^2}{a k_a^2 z}\right)\right).
$$
Indeed $P(e^{2\pi i\tau})=e^{\pi i\tau/12}/\eta(\tau)$. For a matrix with first column $(h_a,k_a)$, determinant 1 and bottom right entry $d_a$, the inverse sends $\tau=h_a/k_a+i a z/(2\pi)$ to $-d_a/k_a+2\pi i/(a k_a^2z)$. In the eta transformation, the linear terms in the multiplier cancel the constant term in $e^{\pi i(\tau-\gamma^{-1}\tau)/12}$, and $s(d_a,k_a)=s(h_a,k_a)$ by permuting residues. [DLMF 23.18.5](https://dlmf.nist.gov/23.18.E5) · [Multiplier in 23.18.6](https://dlmf.nist.gov/23.18.E6)

Consequently the leading local factor is $C_{h,k}z^{B_k}e^{A_k/z}$, where
$$
 A_k=\zeta(2)\sum_{a=1}^m\frac{(a,k)^2}{a k^2},\qquad
 B_k=m/2+\#\{d\in\mathcal D:k\mid d\},
$$
$$
 C_{h,k}=
 \prod_{a=1}^m e^{\pi i s(h_a,k_a)}\sqrt{k_a a/(2\pi)}
 \prod_{d\in\mathcal D:\, k\mid d}d
 \prod_{d\in\mathcal D:\, k\nmid d}(1-\xi^d).
$$
After removing the transformed Euler products, the remaining analytic factor has constant 1. The factor is the product of $e^{-z\sum_a a/24}$, the normalized vanishing finite factors $(1-e^{-dz})/(dz)$, and the normalized nonvanishing finite factors $(1-\xi^d e^{-dz})/(1-\xi^d)$. The transformed $P$ factors differ from 1 by $O_{m,k}(\exp(-b_{m,k}\Re(1/z)))$ in each closed right-half-plane sector, with $b_{m,k}=\min_{1\le a\le m}4\pi^2/(a k_a^2)$. This follows from $|\log P(w)|\le4|w|$ for $|w|\le1/2$. For every $k\ge2$, the width-1 factor gives $A-A_k\ge(1-k^{-2})\zeta(2)\ge\pi^2/8$.

At $1$, the leading exponent is $B=m/2+|\mathcal D|$. The leading constant is $C$, since $\prod_{d\in\mathcal D}d=(m!)^{m-1}$. The analytic factor is
$$
 Q(z)=e^{-z\sum_a a/24}\prod_{d\in\mathcal D}\frac{1-e^{-dz}}{dz},
 \qquad Q(0)=1,\qquad Q'(0)=-\sum_a a/24-\tfrac12\sum_{d\in\mathcal D}d=D.
$$
Here $\sum_{d\in\mathcal D}d=\frac12\sum_{a=1}^m a^2(a-1)$. The identity $(1-e^{-x})/x=e^{-x/2}\sinh(x/2)/(x/2)$ gives $\log Q(z)=Dz+\tfrac1{24}\sum_d d^2z^2+O_m(z^4)$. The bound for coefficient extraction below is global on the contour and thus includes arcs whose rational denominators grow with $N$.

### Major and complementary arcs

Set $r=e^{-t}$, $0<t\le1$, and write $x=r e^{i\theta}$ with $|\theta|\le\pi$. Expand the logarithm of each original allowed factor. The terms in $\log F(r)-\log|F(r e^{i\theta})|$ are nonnegative. Keep the first logarithmic term for each width-1 type to obtain
$$
 \log\frac{F(r)}{|F(r e^{i\theta})|}
 \ge S(t,\theta):=\sum_{c\ge1}r^c(1-\cos c\theta)
 =\frac{r(1+r)(1-\cos\theta)}{(1-r)((1-r)^2+2r(1-\cos\theta))}
 \ge \delta_{\rm ang}\min(\theta^2/t^3,1/t),\qquad \delta_{\rm ang}=1/24.
$$
For the last bound, use $r\ge1/3$, $1-r\le t$ and $1-\cos\theta\ge2\theta^2/\pi^2$. They give the constant $2/[3(\pi^2+4)]>\delta_{\rm ang}$.

Write $b=2\pi^2/m$, $\Lambda=\sum_a a/24+\sum_{d\in\mathcal D}d$, and $M=(5/4)^B e^{\Lambda/8}$. Assume $t\le\min(2^{-12},b/\log2)$. On $|\theta|\le t^{3/2} t^{-1/8}$, set $\theta=t^{3/2}u$ and $s=\sqrt t$. After division of $F(e^{-z})e^{Nz}$ by $C t^B e^{2A/t}$, $z=t-i\theta$, the integrand is
$$
 G(s,u)\prod_{a=1}^m P\bigl(e^{-4\pi^2/(a z)}\bigr),\quad
 G(s,u)=(1-isu)^B
        \exp\bigl(-A u^2/(1-isu)\bigr)
        Q\bigl(s^2(1-isu)\bigr).
$$
Cauchy's formula integrates $F(e^{-z})e^{Nz}$ against $d\theta/(2\pi)$, with $A/z+Nz-2A/t=-A u^2/(1-isu)$. The substitution contributes $d\theta=t^{3/2}du$, so the normalizing integral is $J_0=\int_{\mathbb R}e^{-Au^2}\,du=\sqrt{\pi/A}$. For fixed real $u$, $G(\cdot,u)$ is holomorphic on the complex disk of radius $\rho_u=1/[4(1+|u|)]$. There $|su|\le1/4$, $\Re(1/(1-isu))\ge 1/3$ and $|s^2(1-isu)|<1/8$. The integral formula $(1-e^{-dz})/(dz)=\int_0^1e^{-dvz}\,dv$ gives $|G|\le M e^{-Au^2/3}$. On the indicated real integration range $s\le\rho_u/2$. If $G(s,u)=\sum_{\ell\ge0}g_\ell(u)s^\ell$, Cauchy's estimate gives $|g_\ell(u)|\le M(4(1+|u|))^\ell e^{-Au^2/3}$ and the remainder through degree $3$ is at most $512 M t^2(1+|u|)^4e^{-Au^2/3}$. The transformed $P$-product differs from 1 by at most $4m e^{2m}e^{-b/t}$, since $t u^2\le1$.

The odd $\ell$ integrate to zero by $G(-s,u)=G(s,-u)$. Direct expansion gives
$$
 g_0(u)=e^{-Au^2},\qquad
 g_2(u)=e^{-Au^2}\left(D-\frac{B(B-1)}2u^2+A(1-B)u^4-\frac{A^2}{2}u^6\right).
$$
The mean values of $u^2,u^4,u^6$ against the normalized Gaussian are $1/(2A),3/(4A^2),15/(8A^3)$. Thus $\int g_2=c_1\int g_0$. The four terms in the following error bound account for the Taylor remainder, the transformed product, the Gaussian tails and the complementary arc, respectively.
$$
 E_m=J_0^{-1}\left\{
 \begin{aligned}
 &512M\int_{\mathbb R}(1+|u|)^4e^{-Au^2/3}\,du\\
 &+8m e^{2m}M b^{-2}\int_{\mathbb R}e^{-Au^2/3}\,du\\
 &+M\int_{\mathbb R}|u|^{16}\bigl(1+16(1+|u|)^2\bigr)e^{-Au^2/3}\,du\\
 &+2\pi e^{2m}14!\delta_{\rm ang}^{-14}
 \end{aligned}\right\}.
$$
The second term uses $e^{-b/t}\le 2t^2/b^2$. The third extends the two even coefficients to $\mathbb R$, using $1_{\{|u|>t^{-1/8}\}}\le t^2|u|^{16}$. The last bounds the complementary arc after the $t^{3/2}$ change of scale, since $F(r)\le C t^B e^{A/t}e^{2m}$, the angular decay there is at least $e^{-\delta_{\rm ang} t^{-1/4}}$, and $e^{-x}\le14!x^{-14}$. The integrals have explicit Gaussian moments. Cauchy's coefficient formula now gives
$$
 \left|\frac{U_m(N)}{\mathcal L_m(N)}-1-c_1t\right|\le E_m t^2 .
$$
Higher-order coefficients can be obtained by integrating $g_{2j}$ and dividing by $J_0$. For a remainder $O_{m,j}(t^{j+1})$, use degree $2j+1$ in the same Cauchy estimate, the tail bound $t^{j+1}|u|^{8(j+1)}$, and $e^{-x}\le (4j+10)!x^{-4j-10}$ on the outer arc. In the modular error use $e^{-b/t}\le(j+1)!(t/b)^{j+1}$.

For an explicit coefficient formula, write $Q(z)=\sum_{r\ge0}Q_r z^r$. The coefficient of $t^j$ in the normalized expansion is $\sum_{r=0}^j Q_r b_{j-r}(B+r)$, where
$$
b_h(\beta)=\frac{(-1)^h}{A^h}
\sum_{\ell=0}^{2h}\binom{\beta-\ell}{2h-\ell}
\frac{(2(h+\ell)-1)!!}{\ell!\,2^{h+\ell}}
\quad\text{and}\quad (-1)!!=1 .
$$
To derive this, substitute $y=isu$ and expand
$(1-y)^\beta\exp[-Au^2y/(1-y)]$ in $y$. Its $y^{2h}$ coefficient is $\sum_{\ell=0}^{2h}(Au^2)^\ell\binom{\beta-\ell}{2h-\ell}/\ell!$. Integrating the resulting $s^{2h}$ coefficient against $e^{-Au^2}$ gives the displayed sum. In particular $b_1(\beta)=-(2\beta+1)(2\beta+3)/(16A)$ and $b_2(\beta)=(2\beta-1)(2\beta+1)(2\beta+3)(2\beta+5)/(512A^2)$, giving $c_2$ above.

For each $j\ge1$, the absolute remainder in $U_m(N)/\mathcal L_m(N)$ after degree $j$ is at most $E_{m,j}t^{j+1}$ for $t\le\min(2^{-12},b/\log 2)$. The constant $E_{m,j}$ is
$$
\frac{1}{J_0}\left\{
\begin{aligned}
 &2\cdot4^{2j+2}M\int_{\mathbb R}(1+|u|)^{2j+2}e^{-Au^2/3}\,du\\
 &+4m e^{2m}M(j+1)!b^{-(j+1)}\int_{\mathbb R}e^{-Au^2/3}\,du\\
 &+M\int_{\mathbb R}|u|^{8(j+1)}
        \sum_{h=0}^j[4(1+|u|)]^{2h} e^{-Au^2/3}\,du\\
 &+2\pi e^{2m}(4j+10)!\delta_{\rm ang}^{-4j-10}.
\end{aligned}\right\}
$$
This recovers $E_m$ at $j=1$.

### Conditioning by the coefficient estimate

For each type, take independent geometric multiplicities $X_{a,c}$ on $\{0,1,\ldots\}$ with $\mathbb P_t(X_{a,c}\ge j)=e^{-tacj}$. Their total area $T=\sum_{a,c}acX_{a,c}$ has finite expectation. At each area $N$, conditioning on $T=N$ gives the uniform relaxed multiset measure and
$\mathbb P_t(T=N)=F(r)^{-1}r^N U_m(N)$.
In addition to the coefficient conditions above, assume
$$
 t\le\min\{1/[4(|c_1|+1)],\,1/[2\sqrt{E_m+1}]\}.
$$
At the nominal parameter the coefficient bound and the upper bound on $F(r)$ give
$\mathbb P_t(T=N)\ge t^{3/2}/(4e^{2m}\sqrt{\pi A})$.

For any integer $w\ge0$ with $tw\le\delta_{\rm ang}/4$, let $V_w=\sum_{c>w}cX_{1,c}$. Its characteristic function is bounded in modulus by $\exp[-(\delta_{\rm ang}/2)\min(\theta^2/t^3,1/t)]$. Indeed the discarded terms in $S$ contribute at most $w^3\theta^2/2$ for $|\theta|\le t$, and at most $2w$ for $|\theta|\ge t$. Fourier inversion shows, uniformly in integers $v$,
$$
 \mathbb P_t(V_w=v)\le L_*t^{3/2},\qquad
 L_*=(2\pi)^{-1}\sqrt{2\pi/\delta_{\rm ang}}+8\delta_{\rm ang}^{-2}.
$$
Here the second term bounds the $|\theta|\ge t$ integral using $e^{-\delta_{\rm ang}/(2t)}\le 8t^2/\delta_{\rm ang}^2$. By independence, every event $E$ measurable in the multiplicities outside $V_w$ satisfies
$$
 \mathbb P_t(E\mid T=N)\le K_m\mathbb P_t(E),
 \qquad K_m=4e^{2m}\sqrt{\pi A}\,L_* .
$$
This upper bound on the atoms of $V_w$ uses only $t\le1$ and $tw\le\delta_{\rm ang}/4$. The full $T$ has the same local upper bound by convolution with $V_0$. Deleting a piece of area $ac$ shows
$\mathbb P_t(X_{a,c}\ge1\mid T=N)=e^{-tac}\mathbb P_t(T=N-ac)/\mathbb P_t(T=N)\le K_m e^{-tac}$.
For unit squares the exact identity is $\mathbb P_t(X_{1,1}\ge j\mid T=N)=U_m(N-j)/U_m(N)$. The conditional failure probability for $j$ squares is at most $K_m(1-e^{-tj})\le K_m tj$ by taking $w=1$, which is allowed since $t\le2^{-12}<\delta_{\rm ang}/4$. This local transfer avoids a factor $t^{-3/2}$ on events involving only short rods or only widths $\ge2$.

### Transfer to the tilable count and the classical check

For fixed $m\ge2$, let $A,B,C$ have the meanings above, and let $B_m,b_m,N_m$ be from §2, with $D_{\rm pack}=A/m$. Put $\beta_m=b_m\sqrt{D_{\rm pack}}=\kappa/2$. For each integer $j\ge1$ take $n\ge N_m$ and
$$
 t\le t_{\rm co}:=\min\left\{2^{-12},\, b/\log 2,\,
                    1/[4(|c_1|+1)],\,1/[2\sqrt{E_m+1}]\right\}.
$$
The latter two bounds put $U_m(N)/\mathcal L_m(N)$ in $[1/2,3/2]$. Thus $p(m,n)/\mathcal L_m(N)$ has the same coefficient through each order $j$ as $U_m(N)/\mathcal L_m(N)$, with absolute normalized remainder at most
$$
 \left(E_{m,j}+\frac32 B_m (j+1)!\,\beta_m^{-(j+1)}\right)t^{j+1}.
$$
Here $e^{-\beta_m/t}\le(j+1)!(t/\beta_m)^{j+1}$. At $m=1$ omit the packing term and use $n\ge1$ together with the coefficient threshold. A sufficient integer cutoff is the larger of the applicable packing cutoff and an integer at least $A/(m t_{\rm co}^2)$. All real constants used in these cutoffs have certified rational bounds. One may take an integer strictly above any computed rational upper bound, so the construction requires no equality test between computable reals.

For $m=1$, $A=\pi^2/6$, $B=1/2$, $D=-1/24$, and $\mathcal L_1(n)=e^{2\sqrt{An}}/(4\sqrt3\,n)$. In this case
$$
 c_1t=-\left(\frac{\sqrt A}{24}+\frac1{2\sqrt A}\right)n^{-1/2},
 \qquad c_2=\frac1{1152}+\frac1{16A}.
$$
Expanding the $k=1$ Rademacher term about $n$ gives the same values. Its exponentially increasing component is
$$
 \frac{e^{2\sqrt{A(n-1/24)}}}{4\sqrt3\,(n-1/24)}
 \left(1-\frac{1}{2\sqrt{A(n-1/24)}}\right).
$$
The shift and the derivative factor both contribute to the $n^{-1/2}$ coefficient. [Rademacher formula, DLMF 27.14.9](https://dlmf.nist.gov/27.14.E9)

For fixed $m\ge2$, the lower bound from deletion of a $1\times(n+1)$ rod has equivalent
$$
 \left(\frac m{m-1}\right)^{B/2+3/4}
 \exp\!\left[-2\sqrt A(\sqrt m-\sqrt{m-1})\sqrt n\right].
$$
This follows by dividing the two leading coefficient formulas. The fixed shift by $-1$ in the smaller area changes the exponent by $O_m(n^{-1/2})$.

## 4. A sufficient growing-width regime

Along integer widths $1\le m=m(n)\le n$, $m^4=o(\log n)$ suffices for $U_m(mn)/\mathcal L_m(mn)\to1$ and $p(m,n)/U_m(mn)\to1$. For bounded widths this follows from §§2–3. For growing widths use the logarithmic square reserve at the end of the Appendix, with $H=0$, $R=m^2$, $\gamma=4$, and width slack $\Delta>1/(mH_m)$. This route uses the coefficient-based conditioning constant $K_m$ of §3.

Indeed, $A=\zeta(2)H_m=O(\log(2m))$ and $A\ge\zeta(2)$. The finite sum $\Lambda$ in §3 is $O(m^4)$, so $M\le \exp(O(m^4))$. The fixed Gaussian moments in $E_m$ are bounded above uniformly using $A\ge\zeta(2)$, while $J_0^{-1}=O(\sqrt{\log(2m)})$ and $b^{-1}=O(m)$. Thus $E_m\le\exp(O(m^4))$, $|c_1|=O(m^4)$, and $K_m\le\exp(O(m))$. In the Appendix, $\varepsilon A/m\gg m^{-3}$ by $\varepsilon=\Delta/[4(m-1)]$. Since $2\le a\le m$, this gives $s_a\gg m^{-3}$ and $\kappa_a\gg m^{-6}$, with absolute implied constants.

Under the stated range, $m=n^{o(1)}$ and $t=n^{-1/2+o(1)}$. The two coefficient restrictions involving $c_1,E_m$ follow from $|c_1|t+E_mt^2=o(1)$. The remaining coefficient thresholds and the two slab restrictions hold eventually since their right sides are bounded below by inverse powers of $m$. Here $w=O(m^2\log(1/t))$ for the logarithmic reserve. The resulting conditional error
$$
 K_m\left[(2m+e^R)t^3+\sum_{a=2}^m e^{-\kappa_a/t}+Rtw\right]
$$
tends to zero. In its three terms, use $K_m e^R=n^{o(1)}$, $\min_a\kappa_a/t\ge n^{1/2-o(1)}$, and $K_mRw=n^{o(1)}$, respectively. These bounds also apply to sequences that alternate between bounded and growing widths, with width one treated by exact equality. This establishes the leading equivalent of Theorem 1.2 throughout the sufficient regime.

At $m=n$, Stirling's formula gives $\log\mathcal L_n(n^2)=(1/2+o(1))n^2\log n$, while Corollary 1.5 gives $\log p(n,n)\sim(\pi/\sqrt3)n\sqrt{\log n}$. The optimal growing-width range remains open in this note. [Original preprint, Corollary 1.5](https://arxiv.org/pdf/2611.37813v1)

## 5. The sharp logarithmic rate at width two

Let $u(i)$ count ordinary partitions of $i$ with parts at least 2, and let $\mathsf p$ be the ordinary partition function. The full-width pieces in a width-two tiling occupy total longitudinal length $i$. They can be placed in one slab, leaving two rows of length $j=n-i$. A partition of $2j$ with a subsum $j$ tiles those rows. For $j\ge2$, a rod of length $j+1$ cannot turn across the width and cannot lie within the horizontal space left by the full-width pieces, even when the latter are placed in separate intervals. Write $R(2j,j)$ for the ordinary no-subsum count, with $R(0,0)=0$ since the empty subpartition has sum zero. Thus
$$
 \sum_{i=0}^{n-2}u(i)\mathsf p(n-i-1)
 \ \le U_2(2n)-p(2,n)
 \ \le \sum_{i=0}^n u(i)R(2(n-i),n-i).
$$
The lower sum uses the injection obtained by adjoining a rod of length $j+1$ to any partition of $j-1$. The upper sum uses the Erdős–Nicolas–Sárközy estimate $R(2j,j)=\mathsf p(j)^{1+o(1)}$, as quoted in §3 of Gajdzica–Visser–Zakarczemny, which points to p. 206 of their reference [14]. The upper bound in that estimate suffices here. [Rectangle Partitions Generalizing Integer Partitions, arXiv v2 §3](https://arxiv.org/pdf/2509.20495v2) · [Erdős, Nicolas and Sárközy, *On the Number of Partitions of n Without a Given Subsum, II*](https://doi.org/10.1007/978-1-4612-3464-7_14)

The Hardy–Ramanujan equivalent and its first correction give $u(i)=\mathsf p(i)-\mathsf p(i-1)\sim \pi i^{-3/2}e^{2\sqrt{Zi}}/(12\sqrt2)$. For any $\epsilon>0$, increasing the constants to cover the finite initial segment bounds $R(2j,j)$ by a constant times $\exp((2\sqrt Z+\epsilon)\sqrt j)$. Using $\sqrt i+\sqrt{n-i}\le\sqrt{2n}$ and $n+1$ summands gives logarithmic upper exponent $2\sqrt{2Z n}+o(\sqrt n)$ after letting $\epsilon\downarrow0$. The term $i=\lfloor n/2\rfloor$ supplies the matching lower exponent. Since $A=\tfrac32 Z$ at width two, the leading equivalent for $U_2(2n)$ gives
$$
 \lim_{n\to\infty}\frac{\log(1-p(2,n)/U_2(2n))}{\sqrt n}
 =-2\sqrt Z\,(\sqrt3-\sqrt2).
$$
This argument gives a logarithmic limit. Section 2 supplies the effective rate constants independently of the no-subsum theorem. For $m\ge3$ the two bounds in §2 leave the sharp exponential constant and its limiting behavior undetermined.

## 6. Earlier results and scope

G. H. Hardy and S. Ramanujan give the width-one leading equivalent, and Hans Rademacher gives the exact series from which its corrections follow. For width two the leading equivalent is Gajdzica–Visser–Zakarczemny, Theorem 1.5 in arXiv v1 and in the published paper, and Theorem 1.6 in arXiv v2. Its §3 supplies the decomposition and quotes the no-subsum result used above. [Hardy–Ramanujan and Rademacher formulas](https://dlmf.nist.gov/27.14) · [ArXiv v1](https://arxiv.org/pdf/2509.20495v1) · [ArXiv v2](https://arxiv.org/pdf/2509.20495v2) · [Published article](https://doi.org/10.1007/s00026-026-00826-w)

Krystian Gajdzica and Maciej Zakarczemny obtained logarithmic equivalents for width three and the square in their Theorems 1.7 and 1.9, and a fixed-width logarithmic formula with $O(\log n)$ additive error in their later Theorem 1.1. The latter already uses width-specific slabs and unit-square filling. The original preprint thanks Tony Newton for an independent derivation of the fixed-width equivalent by Ingham's theorem and probabilistic packing. The preprint identifies the argument as private communication. Its quantitative scope is unverified. [*A Note on the Partition Function of a Rectangle*, arXiv:2608.08762v1](https://arxiv.org/pdf/2608.08762v1) · [*The Asymptotic Behavior of the Rectangle Partition Function p(m,n)*, arXiv:2608.22955v1](https://arxiv.org/pdf/2608.22955v1) · [Original preprint §1.2 and reference 17](https://arxiv.org/pdf/2611.37813v1)

Negative-weight eta-product coefficient methods also predate the rectangle problem. Ethan Sussman's Theorem 1.1 has an extra cusp condition. For $\prod_{a=1}^m\eta(a\tau)^{-1}$, it requires $g(1)=1/m-H_m/24\ge0$, which already fails for $m\ge9$. Section 3 uses the eta transformation and the width-one damping directly. [Sussman, Rademacher Series for $\eta$-Quotients](https://arxiv.org/abs/1710.03415)

## Appendix. Alternative reserve bounds and their thresholds

Take $2\le m\le n$ and $N=mn$. For the paper's Lemma 2.6 with $L_0=\lceil6\log(1/t)/t\rceil$, $w=\lfloor t^{-1/3}\rfloor$, and reserve count $Rw$, the failure bounds below hold under $\mathbb P_t$. A present length above $L_0$ has probability at most $2mt^5$. For $\varepsilon>0$, the chance of any width load $W_a>(x_a+\varepsilon)n$ is at most $m\exp[-s_\varepsilon\varepsilon/(2mt)]$, where $s_\varepsilon=\min(1/2,\varepsilon/(8m))$. This follows from the moment bound in §2, including $a=1$. For $Y=\sum_{c=2}^w cX_{1,c}$, the chance that $Y\le R L_0$ is at most $e^Rt^{-6R}e^{-(w-1)/5}$ when $tw\le1$. This uses $\mathbb E_t e^{-tcX_{1,c}}=(1+e^{-tc})^{-1}\le e^{-1/5}$ at $tc\le1$. Divide these three bounds by $c_-t^{3/2}$ at $t\le t_F$.

If $Rw\le1/t$, then the conditional probability of $X_{1,1}<Rw$ is between $(c_-/c_+)(1-e^{-tRw})$ and $(c_+/c_-)(1-e^{-tRw})$. Indeed, after fixing $X_{1,1}=i<Rw$, the remaining area is $N-i$ and is within $(C_{\rm mean}+2)/t$ of the mean of $T-X_{1,1}$. Thus both sides of (1) apply to the numerator and denominator. For the original $w$, $t\le R^{-3/2}$ ensures $Rw\le1/t$ and this failure has order $t^{2/3}$ for fixed $R$. To make the medium-rod bound explicitly polynomial, $t\le1/64$ gives $w-1\ge t^{-1/3}/2$, so $e^{-(w-1)/5}\le j!\,10^j t^{j/3}$ for each positive integer $j$.

Alternatively, with $R=m^2$, use $w=1+\lceil5(6R+4)\log(1/t)\rceil$, as well as the width slack and the $n$ thresholds in §2 with $\varepsilon=\gamma/4$. Then $Rw\le1/t$ if $\sqrt t\le 1/[R(2+5(6R+4))]$. The geometric bound $L_0\le n\min\{1/2,\gamma/(4m)\}$ follows if $7\sqrt t\le D_{\rm pack}\min\{1/2,\gamma/(4m)\}$. Use the width slabs of §2 or retain the separate rounding slab of the original proof. After packing the wide pieces, next-fit first places the rods above $w$ using the mass of the medium rods as unused space, and then places the rods of lengths $2,\ldots,w$ using the $Rw$ squares as unused space. The squares fill the remaining cells. The medium-rod failure is at most $(e^R/c_-)t^{5/2}$ conditionally, and the square failure is at most $(c_+/c_-)Rtw$. This gives the registered logarithmic bound. With the paired-reserve construction, the conditional probability of zero squares is at least $(c_-/(2c_+))t$ at $t\le t_F$. Thus a successful paired-reserve multiset with zero squares exists when $n\ge N_m$ and $\sqrt n>4B_m c_+/(b_m^2 c_-\sqrt{D_{\rm pack}})$, using $e^{-b_m\sqrt n}\le2/(b_m^2n)$.

### Two-length reserve with an effective polynomial bound

Write $\Delta=1-\omega>1/(mH_m)$ using the width-pattern sum of §2, and put $\varepsilon=\Delta/[4(m-1)]$, $R=m^2$, and
$$
 L=\lceil\gamma\log(1/t)/t\rceil,\qquad w=w_0+\lceil D_0\log(1/t)\rceil.
$$
For any integer $q\ge1$, set the local parameters $\gamma=q+2$, $J=2q$, $d_{\max}=2J$, $H=d_{\max}^2$, $w_0=d_{\max}+1$ and $D_0=4(\gamma R+q+1)$. Use $t\le t_{\rm co}$, $n\ge m$, $t\le e^{-1}$, and
$$
 \sqrt t\le \min\!\left\{
 \frac{\delta_{\rm ang}}{4(w_0+1+D_0)},\
 \frac{\Delta A}{4m(m-1)(\gamma+H+2)}
 \right\},\qquad
 t^2\le\frac{\Delta A}{2mH}.
$$
These ensure $tw\le\delta_{\rm ang}/4$, $(m-1)(L+H+1)\le\Delta n/4$, and $\Delta n/2\ge H$, using $t\log(1/t)\le\sqrt t$. A width-$a$ slab of length $\lceil W_a/q_a\rceil+L+H$, on $W_a\le(x_a+\varepsilon)n$, gives at least $W_a+q_aL$ usable length in its wide tubes while preserving $H$ at their ends. The slab lengths sum to at most $(1-\Delta)n+(m-1)\varepsilon n+(m-1)(L+H+1)\le(1-\Delta/2)n$. Splitting wide tube ends into unit lanes gives $m$ lanes per slab, plus $m$ lanes in the remaining host rectangle. Each of these $R=m^2$ lanes has length at least $H$. Temporarily reserve $H$ in each lane. Next-fit places rods above $w$ if rods of lengths $w_0+1,\ldots,w$ have combined length above $R(L+H)$. The conditional failure probabilities for long lengths, load at width $a$, and insufficient medium rod mass are respectively bounded by
$$
 2mK_m t^{q+1},\quad K_m e^{-\kappa_a/t},\quad K_m e^{R(1+H)}t^{q+1},
 \quad s_a=\min(a/2,\varepsilon Aa^3/(4mZ)),\quad
 \kappa_a=s_a\varepsilon A/(2m).
$$
The first bound sums conditional deletion tails, the second uses the moment bound, and the third uses the Laplace bound with $\log(1+e^{-tc})>1/4$ and the local transfer of §3.

Consider the $J$ disjoint consecutive pairs of lengths $(d,d+1)$ for $d=2,4,\ldots,2J$. A pair is eligible if it has at least $R(d-1)$ longer rods and at least $\lceil R(w+H)/d\rceil+Rd$ shorter rods. Set an eligible pair aside, and next-fit all remaining rods, which now have length at most $w$. A failure would leave less than $Rw$ available despite the area of the set-aside pair being at least $R(w+H)$. Restore the reserve. In each residual lane of length $\ell_i\ge H$, set $y_i=\ell_i\bmod d$. Since $H\ge(d+1)(d-1)$, $\ell_i=(d+1)y_i+dr_i$ with $r_i\ge0$. If $X,Z'$ are the actual shorter and longer counts in the pair, then $z=(Z'-\sum_i y_i)/d$ is a nonnegative integer and $\sum_i r_i=X+(d+1)z$. The capacity for extra groups of $d$ longer rods is $\sum_i\lfloor r_i/(d+1)\rfloor\ge z$, as $X\ge Rd$. Allocate those $z$ groups and fill with the shorter rods.

For a given pair the geometric law bounds ineligibility by $t[R(w+H)+d+Rd^2+R(d^2-1)]$. With $D_1=R(w_0+1+H+D_0)+d_{\max}+2Rd_{\max}^2$, this is at most $D_1\sqrt t$. The $J$ pair failures are independent before conditioning, and their joint event uses only rod lengths at most $w$. The local transfer of §3 then gives $K_mD_1^{2q}t^q$ for all pairs failing. Thus the deficit is at most $P_{m,q}t^q$, where
$$
 P_{m,q}=K_m\left(2m+e^{R(1+H)}+D_1^{2q}+
                      \sum_{a=2}^m q!\kappa_a^{-q}\right),\qquad P_{1,q}=0.
$$
At order $j$ this gives the alternative bound $(E_{m,j}+3P_{m,j+1}/2)t^{j+1}$ for the normalized coefficient remainder, with both sets of thresholds imposed. In the logarithmic variant take $H=0$, $\gamma=4$, $w_0=1$, $D_0=4(\gamma R+3)$. The same two bounds on $\sqrt t$ apply with no constraint involving $1/H$. After placing the long rods, next-fit places rods of lengths $2,\ldots,w$ with at least $Rw$ squares in reserve. These squares fill the remaining cells. The short-rod conditioning bound gives failure probability at most $K_mRtw$ for the square reserve. This gives
$$
 1-p(m,n)/U_m(mn)
 \le K_m\left[(2m+e^R)t^3+\sum_{a=2}^m e^{-\kappa_a/t}+Rtw\right].
$$

## Lean scope

Lean checked the integer exchange counts and the two lane-length sums for
lists of oriented rod pairs (`exact_pair_switch_count`,
`orientPairs_sums`, `realize_reserve_gap`). It also checked
the arithmetic decomposition $\ell=(d+1)y+dr$, $y=\ell\bmod d<d$,
under the adjacent-length filler hypotheses (`adjacent_rod_filler`).
These are standalone arithmetic checks. The geometry, conditional
probability estimates, eta transformation, and coefficient and
asymptotic theorems are written proofs.
