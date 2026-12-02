---
bibkey: srivastav2025sievevaughanactualtypeiicoefficients
authors: trureturing research synthesis
year: 2026
title: "The actual type-II coefficients have an infinite negative-part cost"
doi: null
url: https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/ArithSums/srivastav2025sievevaughan.md#the-actual-type-ii-coefficients-have-an-infinite-negative-part-cost
claim: "Repository applications beginning with the actual type-II coefficients have an infinite negative-part cost. Each result uses the hypotheses stated in its section."
strata_touched: []
license: Apache-2.0
triage: anchor
---

# Research notes

The [source note](../ArithSums/srivastav2025sievevaughan.md) carries the bibliography and statement of scope. The [earlier version](https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/ArithSums/srivastav2025sievevaughan.md#the-actual-type-ii-coefficients-have-an-infinite-negative-part-cost) records these sections in their original setting.

## The actual type-II coefficients have an infinite negative-part cost

Fix the original actual $N$, its clock $A$, price
$\epsilon=1/(A\log A)$, and the weights and cutoffs above. The
following is an application of the published recovery (SV1), not
a new recovery theorem or a Lean-certified result. It tests a
coefficientwise payment scheme; the original joint target (SV4)
is unchanged.

To distinguish the type-II factor from the existing divisor
response $b_A(n)$, put

$$
b_A^{\rm II}=(\mathbf1*\theta)(\mathbf1*\lambda)
=\delta_1-\mathbf1*h.
$$

The second equality is the divisor-product identity used in the
proof of Lemma 2.1: $(\mathbf1*\mu)(n)=\delta_1(n)$,
$\lambda(1)=1$, and
$(\mathbf1*\theta')(\mathbf1*\lambda)=\mathbf1*h$.
Reuse that identity directly. For every ordinary prime $p$, let
$a_p=v_p(N)$ and define the original increment and its complement by

$$
\begin{aligned}
\beta_j(p)&=\log\frac{1-p^{-(j+1)}}{1-p^{-j}},\qquad j\ge1,\\
W_N(p^k)&=w_{N,p,k}
=\log p-\epsilon^{-1}\beta_{a_p+k}(p),\\
\Gamma_N(p^k)&=\epsilon^{-1}\beta_{a_p+k}(p),\qquad k\ge1.
\end{aligned}
$$

Both arithmetic functions vanish away from prime powers. They
retain every actual multiplicity, and $W_N+\Gamma_N=\Lambda$.
The original CA price gives $0\le W_N(p^k)\le\log p$.
Consequently the complete type-II term splits exactly as

$$
b_A^{\rm II}*\Lambda_{>V}
=T_N^w+T_N^g,\qquad
T_N^w=b_A^{\rm II}*(W_N)_{>V},\quad
T_N^g=b_A^{\rm II}*(\Gamma_N)_{>V}.
\tag{SV67}
$$

### Actual rough multiples retain the original gains

Call $n$ $V$-rough when every prime factor of $n$ exceeds $V$.
Since $R<U_1<V$, for such $n>1$ the only divisors in the
supports of $\lambda$ and $\theta'$ are one. Their values at
one are both one. Hence

$$
b_A^{\rm II}(1)=0,\qquad
b_A^{\rm II}(n)=-1\quad(n>1\text{ is }V\text{-rough}).
$$

If additionally $(n,N)=1$ and $n$ has at least two distinct
prime factors, every prime-power divisor is proper. All the
convolution factors $b_A^{\rm II}(n/p^k)$ are therefore $-1$,
and $a_p=0$ on these primes. The complete layer telescoping gives

$$
T_N^w(n)=-\sum_{p^k\mid n}w_{N,p,k}
=-\log n+\epsilon^{-1}\log Z(n).
\tag{SV68}
$$

The same source's all-integer right-tail comparison applies to
the actual competitor $Nn$. Multiplicativity, using $(n,N)=1$,
gives

$$
0\le\log Z(n)
\le\log\frac{\log(A+\log n)}{\log A}
=o_N(\log n).
$$

Thus (SV68) is $-\log n+o_N(\log n)$ on these integers. The
comparison is applicable but is not necessary for this asymptotic:
the ordinary bound $Z(n)\le\sum_{d\le n}1/d\le1+\log n$
already suffices at fixed $N$. No favorable actual source phase
or additional prime-distribution hypothesis has been selected.

### The full kernel detects divergence on one arithmetic progression

Set

$$
M_N=\operatorname{lcm}\left(\operatorname{rad}(N),
\prod_{p\le V}p\right).
$$

Choose two distinct primes $p_0,q_0>\max\{V,P^+(N)\}$ and put
$n_j=p_0q_0(1+jM_N)$ for $j\ge0$. Euclid's theorem supplies
these two primes; no enumeration or progression-prime theorem
is needed. Each $n_j$ is $V$-rough, coprime to $N$, and has at
least the two distinct prime factors $p_0,q_0$. Also
$n_j>A$, since $p_0q_0>V^2=A$. Every $Nn_j$ is an actual
integer covered by the original source comparison.

For any fixed real $a<1$ and $b$, (SV68) gives eventually

$$
[-T_N^w(n_j)-a\log n_j-b]_+
\ge\frac{1-a}{2}\log n_j.
$$

Retain the complete original kernel, including its logarithmic
correction:

$$
k(t)=\frac{1+\log t}{t^2\log^2t}
=-\frac{d}{dt}\frac1{t\log t},\qquad
\int_n^\infty k(t)\,dt=\frac1{n\log n}\quad(n>1).
$$

Tonelli's theorem for the nonnegative integrand now gives

$$
\begin{aligned}
\int_A^\infty\sum_{n\le t}
[-T_N^w(n)-a\log n-b]_+\,k(t)\,dt
&\ge\frac{1-a}{2}\sum_{j\ge j_0}\frac1{n_j}\\
&=\infty.
\end{aligned}
\tag{SV69}
$$

The last series is a fixed positive multiple of
$\sum_j(1+jM_N)^{-1}$. Fixing the original $N$ precedes
taking the infinite integration endpoint; a large fixed modulus
cannot make this harmonic series converge.

In particular, no representation
$T_N^w(n)+a\log n+b=Q_N(n)+E_N(n)$ with $Q_N(n)\ge0$
can satisfy
$\int_A^\infty\sum_{n\le t}|E_N(n)|k(t)\,dt<\infty$
when $a<1$: at each negative coefficient,
$|E_N(n)|\ge[-T_N^w(n)-a\log n-b]_+$.
This excludes such coefficientwise nonnegative combinations of
source comparison defects plus an absolutely integrable error.
It asserts nothing for $a\ge1$ or for a joint signed estimate.

## Natural centering retains the coefficientwise obstruction

The divergence in (SV69) also applies after subtracting the actual
type-II logarithmic drift and its full constant mean. Keep the same
fixed $N$ and all the prime powers in (SV67), and put

$$
\begin{aligned}
J_A^{\rm II}&=\sum_{\ell\le V}\frac{h(\ell)\log\ell}{\ell},
&M_V&=\sum_{d\le V}\frac{\Lambda(d)}d,\\
D_N^g&=\sum_{p^k>V}\frac{\Gamma_N(p^k)}{p^k},
&c_N^{\rm II}&=1+J_A^{\rm II}+S_A(M_V+D_N^g).
\end{aligned}
\tag{SV70}
$$

These names distinguish the constants from the existing harmonic
atom $J_A(m)$ and sampled correction $C_N(x)$.
Since $0\le\beta_{a_p+k}(p)\le\beta_k(p)\le p^{-k}$,
$D_N^g$ is absolutely convergent. More explicitly, for fixed $N$,

$$
\sum_{p^k\le x}\Gamma_N(p^k)=O_N(\log x),\qquad
x\sum_{p^k>x}\frac{\Gamma_N(p^k)}{p^k}=O_N(1).
$$

The ordinary harmonic and square-reciprocal tails supply these
bounds; different prime powers have different integer values.
There is no cutoff of the infinite gain sum in (SV70).

### Sum the complete recovery before centering

Reuse the published PNT consequence $\psi(x)=x+o(x)$, with all
prime powers included. A directly recorded supplier is
[Johnston--Yang, arXiv:2204.01980v2, Theorem 1.1, equation (1.3)](../Weil/johnstonyang2022pnt.md).
Only this asymptotic consequence is used here; its explicit error
is not promoted to the original fixed-power Robin allowance.

The finite support of $h$ and Stirling's formula give

$$
\sum_{n\le x}(h*\log)(n)
=S_Ax\log x-(S_A+J_A^{\rm II})x+O_A(\log x).
$$

The existing full-support floor correction is
$H_A(y)=S_Ay+O_A(1)$. Therefore the fixed low convolution and
the gain term have the respective sums

$$
\begin{aligned}
\sum_{n\le x}(\mathbf1*h*\Lambda_{\le V})(n)
&=S_AM_Vx+O_A(1),\\
\sum_{n\le x}T_N^g(n)&=-S_AD_N^g x+O_N(\log x).
\end{aligned}
$$

For the second line, sum the exact factor
$\sum_{m\le y}b_A^{\rm II}(m)=1-H_A(y)$ for $y\ge1$.
The preceding harmonic and reciprocal-tail estimates pay both
the finite convolution error and the omitted part of $D_N^g$.

Now solve (SV1), with (SV67), for the sum of $T_N^w$.
The finite $\Lambda_{\le V}$ term is retained and contributes
$O_A(1)$ as $x\to\infty$. This gives

$$
\sum_{n\le x}T_N^w(n)
=-S_Ax\log x+(c_N^{\rm II}+S_A)x+o_N(x).
$$

Consequently the actual centered coefficients

$$
\widetilde T_N^w(n)=T_N^w(n)+S_A\log n-c_N^{\rm II}
$$

satisfy $\sum_{n\le x}\widetilde T_N^w(n)=o_N(x)$.
This is a fixed-$N$ asymptotic, with no claimed uniform rate as
$N$ grows and no claim about its own signed improper integral.

The accepted finite mean envelope after (SV64) already gives
$|S_A|\to0$ along the original large sources. In particular,
$S_A<1/2$ eventually. Use this existing consequence without
reproving that envelope or claiming a fixed-power improvement.
Taking $a=S_A$ and $b=-c_N^{\rm II}$ in (SV69) yields, for
every sufficiently large original fixed source,

$$
\boxed{
\sum_{n\le x}\widetilde T_N^w(n)=o_N(x),\qquad
\int_A^\infty\sum_{n\le t}
[-\widetilde T_N^w(n)]_+\,k(t)\,dt=\infty.
}
\tag{SV71}
$$

Thus subtraction of the logarithmic drift, constant mean and
Euler-gain contribution does not make coefficientwise negative
mass integrable under the original kernel.

### The complete recovery still cancels on the same integers

On each actual $n_j$ in (SV69), $h$ has no divisor in its
support other than one, so $(h*\log)(n_j)=\log n_j$.
No prime power at most $V$ divides $n_j$. Thus the other low
terms vanish, while all the high gains satisfy

$$
T_N^w(n_j)=-\log n_j+\epsilon^{-1}\log Z(n_j),\qquad
T_N^g(n_j)=-\epsilon^{-1}\log Z(n_j).
$$

The original complete recovery therefore gives exactly

$$
\mathcal C(n_j)=\log n_j+T_N^w(n_j)+T_N^g(n_j)
=0=\Lambda(n_j).
\tag{SV72}
$$

Prime powers also retain their full compensation: for $p>V$
and $j\ge1$,
$(b_A^{\rm II}*\Lambda_{>V})(p^j)=-(j-1)\log p$ and
$(h*\log)(p^j)=j\log p$, leaving $\Lambda(p^j)=\log p$.

The three operations
$\sum_{n\le t}[-T_N^w(n)]_+$,
$[-\sum_{n\le t}T_N^w(n)]_+$ and
$[-\sum_{n\le t}\mathcal C(n)+t]_+$ are different.
Equations (SV69)--(SV71) concern only the first and its stated
centering. They supply no lower bound for the original sampled
$H_A$ or $E_A$ losses, and do not assert divergence of either
of the latter two operations. This rules out the specified
coefficientwise payment scheme, while preserving joint arithmetic
compensation as the route required by (SV4). The full original
signed bound remains unproved; no historical originality
or Lean certification is claimed for this application.

## A moving source has a finite-horizon coefficientwise cost obstruction

Keep the original conditional full-window source, all maximizing ties and
$\Theta,\eta,d,\kappa,a$ from
[FH1--FH4](../Estimation/trureturing2026pricegapconvexity.md#a-common-future-horizon-pays-the-complete-remote-remainder).
Write $M_X=X^{1/2-\eta}\log X$, $L_X=t_m-t_0$,
$\ell=(d/8)M_X\sqrt X$, $B(t)=\mathcal B_X(t)$, and use exactly
that application's nonnegative eventual weight $\mathsf W_X$ and common
finite horizon $\mathsf U_X$. This is an application of (SV1),
(SV67)--(SV68) and the
[existing reciprocal-prime Mertens estimate](../Scale/lichtman2020mertens.md),
not a new recovery or prime-distribution theorem. It addresses one
coefficientwise payment scheme, not the joint lower bound (FH4).

### The actual terminal core supplies a legal pressure price

Choose any original terminal active core $u^\star$ and put

$$
B^\star=\log u^\star,\qquad A^\star=B^\star+t_m,\qquad
y=4A^\star,\qquad \epsilon=\frac1{A^\star\log A^\star},\qquad
\mathsf S_X=\int_{t_0}^{t_m}\sqrt{B(t)}\log B(t)\,dt.
$$

PG1 gives $u^\star=N_{A^\star}^{\rm str}$, so $\epsilon$ is a
pressure price of this actual integer. It need not equal the price at
$\log u^\star=B^\star$. All-choice ordering gives $B(t)\le B^\star$;
the original $\rho\to0$ gives $A^\star\le2B^\star$ eventually.
Thus FH1's common ceiling satisfies $\log y\le\mathsf Y_X+\log8$,
while $\log\mathsf U_X/\mathsf Y_X\to\infty$. In particular,

$$
\frac{\mathsf U_X}{y^6}\longrightarrow\infty.
\tag{SV73}
$$

These statements hold uniformly over the original terminal choices,
including $\Theta=1$. They do not select a favorable tie or window.

Use the logarithmic Barban--Vehov weights above with parameter
$A^\star$, hence $R<U_1<V=\sqrt{A^\star}$. Only their normalization,
support and the general identity (SV1) are used. Denote their type-II
factor by $b_\star^{\rm II}$, and form $T_\star^w,T_\star^g$ as in
(SV67), using the actual $u^\star$ and the price $\epsilon$ above.
The sieve weight $\lambda$ in that identity is distinct from
$\lambda(v)=1/(v\log v)$ below. This specifies a source-based cutoff
family; cutoffs chosen from the much larger horizon are not covered.

### Two finite prime blocks already exceed the window budget

Take ordinary primes

$$
y<p\le y^2,\qquad y^2<q\le y^4.
$$

They exceed $V$ and do not divide $u^\star$: indeed the first-layer
ratio $\log(1+1/r)/\log r$ is less than $\lambda(r)$, so a prime
$r>A^\star$ cannot occur in $N_{A^\star}^{\rm str}$.
The rough-divisor calculation of (SV68) therefore gives

$$
T_\star^w(pq)=-W_{u^\star}(p)-W_{u^\star}(q).
$$

For either $r=p$ or $r=q$, its actual gain satisfies

$$
\epsilon^{-1}\log(1+1/r)
\le\frac{A^\star\log A^\star}{r}
\le\tfrac14\log A^\star\le\tfrac14\log r.
$$

Hence $[-T_\star^w(pq)]_+\ge(3/4)\log(pq)$.
Every such $n=pq$ lies in $(y^3,y^6]$, above every $B(t)$ and,
by (SV73), below $\mathsf U_X$ eventually. The exact FH3 weight is
therefore

$$
\mathsf W_X(n)=\mathsf S_X
\bigl(\lambda(n)-\lambda(\mathsf U_X)\bigr)
\ge\frac{\mathsf S_X}{2n\log n}.
$$

The last inequality is uniform on this block by (SV73). Distinct pairs
from the disjoint prime blocks have distinct products. Nonnegativity
of the full FH weight and the existing Mertens estimate consequently give

$$
\begin{aligned}
\mathcal N_X
&:=\sum_{2\le n\le\mathsf U_X}
 [-T_\star^w(n)]_+\mathsf W_X(n)\\
&\ge\frac38\mathsf S_X
 \left(\sum_{y<p\le y^2}\frac1p\right)
 \left(\sum_{y^2<q\le y^4}\frac1q\right)
\ge c_0\mathsf S_X,\qquad c_0=\frac{(\log2)^2}{16}>0.
\end{aligned}
\tag{SV74}
$$

Both prime sums equal $\log2+O(1/\log y)$. The original floor
$t\ge\ell$ and $\rho<1$ imply $B(t)\ge\ell$ eventually, so

$$
\frac{\mathcal N_X}{M_XL_X}
\ge c_0\frac{\sqrt\ell\log\ell}{M_X}
\asymp_{d,\eta}X^{\eta/2}\sqrt{\log X}
\longrightarrow\infty.
\tag{SV75}
$$

Thus this source-based coefficientwise type-II negative-part payment
cannot cost $O(M_XL_X)$ on the actual finite FH horizon. The estimate
keeps the moving source and a common finite endpoint; the fixed-source
infinite progression argument (SV69) alone does not supply it.
No centered variant or general obstruction to adaptive bilinear methods
is asserted.

The same actual semiprimes retain the complete cancellation (SV72):
$(h*\log)(pq)=\log(pq)$, the low recovery terms vanish, and
$T_\star^w(pq)+T_\star^g(pq)=-\log(pq)$, leaving
$\Lambda(pq)=0$. The cost in (SV74) is a separate negative-part cost,
not a lower bound for the joint signed error or a Robin counterexample.
The remaining task is joint arithmetic compensation at the original
strict window budget. That estimate and (FH4) remain unproved; this finite-source application claims neither literature
originality nor Lean/kernel verification.
