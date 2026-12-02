---
bibkey: suzuki2026screwlinearlygrowingsigncount
authors: trureturing research synthesis
year: 2026
title: "A linearly growing sign count has a paid actual positive margin"
doi: null
url: https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Weil/suzuki2026screw.md#a-linearly-growing-sign-count-has-a-paid-actual-positive-margin
claim: "Repository applications beginning with a linearly growing sign count has a paid actual positive margin. Each result uses the hypotheses stated in its section."
strata_touched: []
license: Apache-2.0
triage: anchor
---

# Research notes

The [source note](suzuki2026screw.md) carries the bibliography and statement of scope. The [earlier version](https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Weil/suzuki2026screw.md#a-linearly-growing-sign-count-has-a-paid-actual-positive-margin) records these sections in their original setting.

## A linearly growing sign count has a paid actual positive margin

Reuse the complete actual complex remainder (W46), rather than deriving
another fixed-order limit. The following source-specific paper
application pays that remainder relative to the positive hyperbolic
kernel on profiles whose sign count may grow linearly with the
center. Polynomial division, Cauchy coefficients and the scalar Hardy
moment identity are classical tools. No standalone generic identity,
literature priority or Lean verification is asserted.

### Put the actual remainder in the exact hyperbolic coordinate

Keep $M_A=\mathcal P_A/A=D_A L_0D_A$ and the constants $r,C,A_0$ of
(W46). Shrink that offset neighborhood once as in (W56), then choose one
$0<R<1/2$ so small that the principal map
$u=\operatorname{arctanh}z$ sends a neighborhood of $|z|\le R$
inside $|u|<r$. Put $h=R/4$, $q=2/R$, and

$$
\begin{aligned}
\mathcal K_A(z,w)
 &=\cosh(u)\cosh(v)M_A(u,v),\\
H(z,w)&=\frac1{1-zw},\qquad
\mathcal E_A=\mathcal K_A-H,
\qquad v=\operatorname{arctanh}w.
\end{aligned}
$$

The identity $\cosh(u)\cosh(v)\operatorname{sech}(u-v)
=1/(1-\tanh u\tanh v)$ is exact. Thus (W46) gives a holomorphic
remainder bounded by $C_1/A$ on $|z|,|w|\le R$, with
$C_1=C/(1-R^2)$. All constants are independent of sign count.
For a real finite signed Borel measure $\nu$ on $[-h,h]$, write

$$
a_k=\int z^k\,d\nu(z),\qquad
Q_H(\nu)=\sum_{k\ge0}a_k^2.
$$

Uniform convergence of the geometric series identifies this with the
$H$ form. Cauchy coefficients and Cauchy--Schwarz give

$$
|Q_{\mathcal E_A}(\nu)|
\le\frac{C_1}{A}\left(\sum_{k\ge0}R^{-k}|a_k|\right)^2
\le\frac{4C_1}{3A}\sum_{k\ge0}q^{2k}a_k^2.
$$

This still has a different moment radius from $Q_H$. The sign condition
below supplies the missing comparison; it is not an unrestricted
comparison of the two positive kernels.

### Pay the moment-radius change using the actual sign separators

Suppose $p(z)=\prod_{j=1}^m(z-s_j)=\sum_{j=0}^mp_jz^j$ is monic,
all $s_j\in[-h,h]$, repetitions allowed, and $\epsilon p\nu\ge0$
for some $\epsilon\in\{-1,1\}$. Include $m=0$, with $p=1$.
Set $U^2=\sum_{k=0}^ma_k^2\le Q_H(\nu)$ and define, for
$|\zeta|\le q$,

$$
F(\zeta)=\int\frac{d\nu(z)}{1-\zeta z},\qquad
N(\zeta)=\int\frac{p(z)}{1-\zeta z}\,d\nu(z),\qquad
P(\zeta)=\prod_{j=1}^m(1-s_j\zeta).
$$

Here $qh=1/2$. The sign condition gives the equality
$\int|p|d|\nu|=|\int p\,d\nu|$, even when atoms lie at repeated
separator roots. Since $\sum_j|p_j|\le(1+h)^m$, it follows that

$$
|N(\zeta)|\le2(1+h)^mU\qquad(|\zeta|\le q).
$$

Finite polynomial division gives the exact identity

$$
P(\zeta)F(\zeta)=\zeta^mN(\zeta)
 +\sum_{j=1}^mp_j\sum_{k=0}^{j-1}a_k\zeta^{m-j+k}.
$$

For $|\zeta|=q$, the double sum is bounded by
$q^m(1+h)^mU/(q-1)$, while $|P(\zeta)|\ge(1-qh)^m=2^{-m}$.
Since $q>2$, including $m=0$ with an empty double sum gives

$$
\sup_{|\zeta|=q}|F(\zeta)|
 \le3[2q(1+h)]^mU.
$$

The uniformly convergent moment series for $F$ and the scalar Parseval
identity therefore yield

$$
\sum_{k\ge0}q^{2k}a_k^2
\le9[2q(1+h)]^{2m}Q_H(\nu).
$$

In particular, with constants specified independently of $m$ by

$$
\Lambda=[2q(1+h)]^2=(1+4/R)^2>1,\qquad
K=\max(1,12C_1),
$$

the complete actual relative estimate is

$$
\boxed{|Q_{\mathcal K_A-H}(\nu)|
 \le\frac{K\Lambda^m}{A}Q_H(\nu).}
\tag{W55}
$$

It holds for every $m\ge0$, every $A\ge A_0$, and every real finite
measure with the displayed polynomial-sign condition. The constants
have no hidden dependence on total sample count, density, separator
gaps, coefficient sizes or $m$. They depend on the one chosen complex
neighborhood in (W46).

### The complete first-core remainder has an exponential complex rate

The first correction in (W27) is
$$
C(u,v)=\frac{u+v}{2}S(u,v)-T(u-v),\qquad
T(t)=\frac{t}{2\sinh t},\quad T(0)=\tfrac12.
$$
On a smaller fixed complex polydisc, the same actual integrals used in
(W46) give the stronger rate
$$
\boxed{M_A=S+\frac CA+\mathcal Z_A,\qquad
 \sup|\mathcal Z_A|\le C_2e^{-2A}.}
\tag{W56}
$$
Here and below the constants are independent of $m$.

For the direct integral, reuse (W46)'s already established bound
$\mathcal P_A^{\rm direct}=xS+O(A\varepsilon)$, where
$\varepsilon=e^{-2A}$, $x=A+(u+v)/2$, $d=(u-v)/2$.
For the reflected integral retain its exact whole-half-line formula
$$
\mathcal P_A^{\rm ref}=2\pi e^{u+v}\int_0^\infty e^{G_A(s)}ds,
\qquad
G_A(s)=\mathscr H(x,d^2+\varepsilon s)-\mathscr H(x,d^2).
$$
The global estimate $\Re G_A(s)\le-cs$ is exactly the complete
reflected estimate in (W46); it includes the exterior with
$\Re(x-\sqrt{d^2+\varepsilon s})<0$.

Put $h_0(z)=\cosh(2\sqrt z)$, entire in $z$, and
$$
G_0(s)=-2\pi e^{u+v}h_0'(d^2)s .
$$
Since $h_0'(0)=2$, shrink the complex offsets once until
$\Re[2\pi e^{u+v}h_0'(d^2)]\ge c_0>0$.
On $0\le s\le\varepsilon^{-1/2}$, every square root and every
segment used in $\mathscr H_z$ stays bounded relative to $x$, so all
arguments are in the right tail. Use (W47)'s logarithmic remainder
$v$, including $|v''|\le C e^{-2A}$, on this bounded-offset region.
The linear term in $g$ cancels in the symmetric difference. Taylor's
remainder for the entire $h_0$ gives
$$
|G_A(s)-G_0(s)|\le C\varepsilon(s+s^2).
$$
In detail its leading part is
$-2\pi e^{u+v}\varepsilon^{-1}
 [h_0(d^2+\varepsilon s)-h_0(d^2)]$;
the logarithmic remainder difference is $O(\varepsilon^2s)$.
The two negative-real-part bounds and the exponential interpolation
identity used in (W46) therefore give
$$
|e^{G_A(s)}-e^{G_0(s)}|
 \le C\varepsilon(s+s^2)e^{-c_1s}
 \quad(0\le s\le\varepsilon^{-1/2}).
$$
On the remaining half-line both integrals are bounded by
$Ce^{-c_1\varepsilon^{-1/2}}=O(\varepsilon)$.
Thus no reflected exterior is removed, and
$$
\mathcal P_A^{\rm ref}
 =\frac1{h_0'(d^2)}+O(\varepsilon)
 =\frac d{\sinh(2d)}+O(\varepsilon).
$$
All removable values are included. Together with the direct bound,
this proves (W56) as a uniform complex estimate. No bound uniform in
all derivative orders is inferred without paying its Cauchy factors.

### The first correction costs only a logarithm of the sign count

Return to the measure and separators above. The radius comparison
already proved before (W55) says
$$
\sum_{k\ge0}q^{2k}a_k^2\le9\Lambda^mQ_H(\nu).
$$
Put $b_k=\int z^k\operatorname{arctanh}z\,d\nu(z)$.
Absolute convergence on the support gives
$$
b_k=\sum_{j\ge0}\frac{a_{k+2j+1}}{2j+1}.
$$
For the right shift $B(a)_k=a_{k+1}$, the same radius comparison gives
$$
\|B^\ell a\|_2\le
 \min(1,3\Lambda^{m/2}q^{-\ell})\|a\|_2 .
$$
Choose
$J=\lceil (m+1)[1+\log\Lambda/(4\log q)]\rceil$.
For $j<J$ use the first bound; its odd harmonic sum is
$O(\log(m+2))$. For $j\ge J$ use the second bound;
$\Lambda^{m/2}q^{-2J}\le q^{-2}$, and the remaining sum is uniformly
geometric. Consequently one fixed $C_3$ gives
$$
\|b\|_2\le C_3\log(m+2)\|a\|_2.
$$
The $(u+v)S/2$ part of the transported correction has form
$\sum_k a_kb_k$, so its absolute value is bounded by
$C_3\log(m+2)Q_H(\nu)$.

For the remaining term reuse the classical positive stationary kernel
$S(t)=\operatorname{sech}t$ and its Cauchy Gram representation, already
used in (W28)--(W29). The elementary convolution formula is
$T=(S*S)/4$; it follows by integrating
$\tanh x-\tanh(x-t)=\sinh t/[\cosh x\cosh(x-t)]$, including $t=0$.
For every finite real measure $\eta$, stationarity and
Cauchy--Schwarz in this Gram space give
$$
\left|\iint S(u-v-x)\,d\eta(u)d\eta(v)\right|\le Q_S(\eta).
$$
Indeed simultaneous translation is a unitary operator in this
stationary Gram space. Integrating against $S(x)/4$, and using
$\int_{\mathbb R}S(x)dx\le4$, yields
$$
|Q_T(\eta)|\le Q_S(\eta).
$$
For the transported correction take
$d\eta(u)=\cosh(u)\,d\nu(\tanh u)$; its $S$ form is exactly
$Q_H(\nu)$. Thus the complete correction, on this sign-restricted
family, satisfies
$$
|Q_{\widetilde C}(\nu)|
 \le[C_3\log(m+2)+1]Q_H(\nu),
$$
where $\widetilde C(z,w)=\cosh(u)\cosh(v)C(u,v)$.
This does not contradict (W29)'s failure of an unrestricted bound.

### Spend both actual allowances at a linearly growing sign count

After the same positive change of variables, (W56) has a remainder
bounded by $C_4e^{-2A}$ on $|z|,|w|\le R$.
Apply the already established Cauchy-coefficient and radius comparison
to this remainder. With $K_2=\max(1,12C_4)$, the full actual estimate is
$$
\boxed{
|Q_{\mathcal K_A-H}(\nu)|
\le
\left[
 \frac{C_3\log(m+2)+1}{A}
 +K_2e^{-2A}\Lambda^m
\right]Q_H(\nu).}
\tag{W57}
$$
It retains both parts of the first correction and the complete actual
error; neither allowance is replaced by a separately favorable sign.

For all sufficiently large $A$, choose
$$
m_{\rm lin}(A)=\left\lfloor\frac A{\log\Lambda}\right\rfloor.
$$
Uniformly for $0\le m\le m_{\rm lin}(A)$, the last allowance is at most
$K_2e^{-A}$, and the first tends to zero like $O(\log A/A)$.
One start $A_1$, independent of $m$, therefore gives
$$
\boxed{Q_{\mathcal K_A}(\nu)\ge\tfrac12Q_H(\nu)>0
 \quad(A\ge A_1,\ 0\le m\le m_{\rm lin}(A),\ \nu\ne0).}
\tag{W58}
$$
Strictness uses ordinary uniqueness of finite compactly supported
measures from all polynomial moments. The explicit contract is
$\epsilon p\nu\ge0$ for a displayed monic separator polynomial of
degree at most $m_{\rm lin}(A)$. Roots may repeat; no lower separator
gap or upper sample-density bound is imposed.

To state the estimate for the original physical kernel, let
$u=\operatorname{arctanh}z$ and $d_A(u)=\cosh(u)D_A(u)>0$.
For a finite real physical measure $\mu$ supported in
$[A-\operatorname{arctanh}h,A+\operatorname{arctanh}h]$, transport
$d\mu(A+u)/d_A(u)$ by $z=\tanh u$ to obtain $\nu$.
The congruence is exact:
$Q_{L_0}(\mu)=Q_{\mathcal K_A}(\nu)$.
Hence (W58) applies whenever the transported measure satisfies the
explicit polynomial-sign contract. In particular this includes
nonzero real finite sampled measures and real smooth densities with
at most $m_{\rm lin}(A)$ sign changes, with arbitrary sample count
and density.

For arbitrary complex finite samples at
$n\le m_{\rm lin}(A)+1$ distinct physical sites in the same physical
interval, each real and imaginary coefficient measure has at most
$n-1$ sign changes. Apply the real estimates separately; reality and
symmetry make their quadratic forms add. This pays the full complex
sampled form as well, without an internal node-gap restriction.
The transported Hardy moment form is the metric, not an unweighted
coefficient norm.

The linearly growing sign count strengthens the logarithmic consequence
of (W55) alone. Its additional inputs are the actual complete exponential
first-core remainder (W56) and the paid sign-restricted correction,
not a diagonal selection of fixed-order thresholds.
The interval width is one fixed small value. At any fixed $A$, the
allowed count remains finite. No unrestricted all-order positivity
on one fixed window, unrestricted complex-measure result, unconditional
premise for (W40), strict all-integer Robin inequality or RH proof is
supplied. These are repository-derived paper estimates, without a
literature-priority or Lean-verification claim.


## Arbitrarily many finite-sign profiles have a joint positive margin

Reuse the complete actual derivative decay (W52) and the single-window
margin (W58). Their additional joint consumer permits arbitrary real
finite signed measures in each cluster, with a fixed bound on local
sign complexity and no bound on local sample count or density. Every
cross term of the original $L_0$ is retained. The classical Hermite
interpolation formula and block row-sum estimate are reused inside this
source application, without a standalone generic theorem, literature
priority or Lean-verification claim.

### Use the exact local transport for every profile

Fix the one small $h$ and $\Lambda$ from (W55)--(W58), put
$w=\operatorname{arctanh}h$, and fix an integer $m\ge0$.
Let $\mu_j$, $1\le j\le N$, be real finite signed Borel measures
supported on the ordered physical windows
$I_j=[A_j-w,A_j+w]$. Transport each by exactly (W58):
$\nu_j$ is the pushforward of $d\mu_j(A_j+u)/d_{A_j}(u)$ under
$z=\tanh u$, with $d_A(u)=\cosh(u)D_A(u)>0$.
Require separately for every $j$ that

$$
\epsilon_jp_j\nu_j\ge0,\qquad
p_j(z)=\prod_{k=1}^{r_j}(z-s_{j,k}),\qquad
0\le r_j\le m,\quad s_{j,k}\in[-h,h],\quad
\epsilon_j\in\{-1,1\}.
$$

Repeated roots and atoms at roots are allowed. Put

$$
a_{j,k}=\int z^k\,d\nu_j(z),\qquad
B_j=\sum_{k=0}^m a_{j,k}^2,\qquad
Q_j=Q_H(\nu_j)=\sum_{k\ge0}a_{j,k}^2.
$$

These are finite since $h<1$ and $\nu_j$ is finite. For
$A_j\ge A_1$ and $A_j\ge m\log\Lambda$, (W58) gives
$Q_{L_0}(\mu_j)\ge Q_j/2$.

### Hermite interpolation controls integration without a density bound

Here is the interpolation step used for the actual cross terms.
For one of these measures, omit $j$ and let $f\in C^m([-h,h])$.
For $r\ge1$, interpolate $f$ at the displayed roots, including
their multiplicities. The Newton polynomial $P$ of degree at most
$r-1$ has coefficient $\ell^1$ norm at most

$$
\|P\|_{\ell^1}
\le\sum_{k=0}^{r-1}\frac{(1+h)^k}{k!}\|f\|_{C^m}
\le e^{1+h}\|f\|_{C^m}.
$$

The same classical divided-difference integral formula already used in
(W34)/(W54) writes $f=P+pg$, with a continuous remainder satisfying
$\|g\|_\infty\le\|f^{(r)}\|_\infty/r!$.
The sign contract gives
$\int|p|\,d|\nu|=|\int p\,d\nu|$ exactly, while the coefficient
norm of $p$ is at most $(1+h)^r$. Cauchy--Schwarz on the first
$m+1$ moments therefore gives inside this application

$$
\left|\int f\,d\nu\right|
\le C_h\|f\|_{C^m}\sqrt{B},\qquad C_h=2e^{1+h}.
$$

For $r=0$ the measure is one-signed and
$\|\nu\|_{\rm TV}=|a_0|$, which gives the same bound directly.
This argument does not divide by root separations. Signed atoms at
roots enter through $P$ and the retained low moments.

### Pay the complete cross form in the same moment metric

Put $J(a)=L_0(a,a)$, as in (W52), and define

$$
c_A(z)=\cosh(u)\sqrt{M_A(u,u)},\qquad
u=\operatorname{arctanh}z.
$$

The normalization in (W46) gives
$c_A(z)=\sqrt{J(A+u)}d_A(u)$ exactly. On the fixed local complex
neighborhood, (W46) gives $M_A(u,u)=1+O(A^{-1})$ uniformly.
Its positive square root thus has uniformly bounded derivatives of
every fixed order on the smaller real interval; this also follows
directly by Cauchy estimates. These are bounds on the normalized
factor, without separately bounding the large physical weights.

For $i\ne j$, the exact transported cross kernel is

$$
T_{ij}(z,v)=c_{A_i}(z)c_{A_j}(v)
 R(A_i+\operatorname{arctanh}z,
   A_j+\operatorname{arctanh}v).
$$

For all physical positions beyond (W52)'s start at order $2m$, and
hull gaps at least $8$, its mixed derivatives through order $m$ in
each variable are bounded by
$C_m(1+d_{ij})e^{-d_{ij}}$, where $d_{ij}=|A_i-A_j|$.
The chain rule uses (W52) only through total order $2m$ and the
uniform local normalizer bounds above. The bounded offsets cost a
fixed factor depending on $h$, not on either center or their ratio.

Apply the preceding interpolation estimate in each variable. Finite
total variation justifies differentiation under the other integral.
After absorbing $C_h^2$, this pays the complete actual cross form:

$$
\boxed{\begin{aligned}
\left|\iint L_0(a,b)\,d\mu_i(a)d\mu_j(b)\right|
&\le K_m(1+d_{ij})e^{-d_{ij}}\sqrt{B_iB_j}\\
&\le K_m(1+d_{ij})e^{-d_{ij}}\sqrt{Q_iQ_j}.
\end{aligned}}
\tag{W59}
$$

All constants are independent of local measure mass, sample count,
density, coefficient sizes, root multiplicities and root separations.
The complete direct and reflected infinite integrals enter through the
already paid actual derivative supplier (W52); no reference kernel or
deleted reflected exterior replaces $L_0$ here.

### One separation pays arbitrarily many interacting profiles

Choose $D_m\ge8$ so large that, with $q=e^{-D_m}$,

$$
2K_m\left[\frac q{1-q}+\frac{D_mq}{(1-q)^2}\right]\le\frac14.
$$

Choose one $A_m^*$ covering (W58), $m\log\Lambda$, the local
normalizer bounds and $A_m^*-w\ge A_{2m}$, where $A_{2m}$ is
the physical start in (W52) at order $2m$.
Require $A_j\ge A_m^*$ and consecutive hull gaps at least $D_m$.
The $n$th next center is then at distance at least $nD_m$.
Reuse (W54)'s same scalar row-sum estimate on (W59), spending the
local $Q_j/2$ budget only once. It gives

$$
\boxed{Q_{L_0}\!\left(\sum_{j=1}^N\mu_j\right)
\ge\frac14\sum_{j=1}^N Q_H(\nu_j)>0}
\tag{W60}
$$

unless every $\mu_j$ is zero. Strictness uses exactly the compact
moment uniqueness already used in (W58). The same $A_m^*,D_m$ work
for every finite $N$ and every allowed local profile.

This includes real smooth finite-sign profiles and arbitrarily dense
real samples on arbitrarily many separated windows. Each window has
bounded sign complexity, while the total sign complexity need not be
bounded. The earlier complex-sample conclusion (W54), with its bound
on local node count, remains a separate statement. No unrestricted
complex-measure positivity, raw coefficient gap, uniformity in $m$,
fixed-window all-order positivity, original strict Robin upper or RH
proof follows. The positive metric is the exact transported Hardy
moment form; the fixed small width and intervening gaps remain part
of the hypotheses.


## Any prescribed positive gap between bounded theta clusters

Keep the complete actual $L_0$, its diagonal $J$ and the normalized
kernel $R$ of (W52)--(W54). Fix $W>0$, an integer $m\ge1$ and now
**any prescribed $\delta>0$**. There are $A_*,\sigma>0$, depending
only on $(W,m,\delta)$, for which the conclusion below holds for every
finite ordered family of clusters above $A_*$, each with at most $m$
distinct nodes, hull width at most $W$ and consecutive hull gaps at
least $\delta$. No positive lower bound on internal node gaps or upper bound on total
cluster count is required. The improvement over (W54) is the prescribed gap in place of
its sufficiently large $D_{W,m}$.

This is a `repo-derived` paper application of (W33), (W34) and (W52),
using a classical Hardy model-space theorem for the reference kernel.
It asserts neither literature priority nor Lean verification.

### Verify the classical reference theorem's angle hypothesis

The external input is Vasyunin's theorem as stated in
[Treil, arXiv:math/9601211v1](https://arxiv.org/pdf/math/9601211v1),
Theorem 8.4, printed p.19. Uniformly minimal scalar Hardy model spaces
$E_j=H^2\ominus B_jH^2$ form a Riesz basis in their closed span.
Uniform minimality has the precise meaning in equation (1.3), printed
p.4:

$$
\inf_j\inf_{f\in E_j,\ \|f\|=1}
 \operatorname{dist}\!\left(f,
 \overline{\operatorname{span}}\{E_k:k\ne j\}\right)>0.
$$

Equation (8.1), printed p.18, then bounds
$\|\sum_jf_j\|^2$ below by a positive constant times
$\sum_j\|f_j\|^2$. A Cayley map transports this theorem unitarily
from the disk to the right half-plane. The following argument checks
its actual hypothesis directly; no complementary-product corona
criterion or scalar separated-node theorem replaces it.

For a physical node $a$, put $x=e^{2a}>0$. In the half-plane Hardy
norm with boundary measure $dt/(2\pi)$ the normalized kernel is
$k_x(z)=\sqrt{2x}/(z+x)$, and

$$
\langle k_x,k_y\rangle=\frac{2\sqrt{xy}}{x+y}
 =\operatorname{sech}(a-b)=:S(a,b).
$$

Let $B_j$ have the $n_j\le m$ zeros $x_{j,l}=e^{2a_{j,l}}$ and put
$E_j=K_{B_j}=\operatorname{span}\{k_{x_{j,l}}\}_l$. Normalize
Blaschke factors unimodularly when taking infinite products. Define

$$
\eta=\prod_{n\ge1}\tanh(n\delta)^{2m}>0.
$$

The product is positive since $1-\tanh(n\delta)$ is summable. At
any node of cluster $j$, every node in the $n$th other cluster on
either side has physical distance at least $n\delta$. Thus, with
$B_{\ne j}=\prod_{k\ne j}B_k$,

$$
|B_{\ne j}(x_{j,l})|\ge\eta.
$$

These products also exist for a countable ordered family above a fixed
start: cluster starts increase by at least $\delta$, so
$\sum_x x/(1+x^2)<\infty$. This is the half-plane Blaschke condition.

The adjoint Hardy multiplier
$A_j=M_{B_{\ne j}}^*|_{E_j}$ is a contraction preserving $E_j$,
because $M_h^*k_x=\overline{h(x)}k_x$. The distinct kernels form
an eigenbasis, giving

$$
|\det A_j|=\prod_l|B_{\ne j}(x_{j,l})|
 \ge\eta^{n_j}\ge\eta^m.
$$

All its singular values are at most one, so its smallest singular
value is at least $\eta^m$. This does not estimate the conditioning
of that eigenbasis. The same adjoint multiplier annihilates every
other $E_k$. For $f\in E_j$ and $g$ in their closed span,

$$
\|f-g\|\ge\|M_{B_{\ne j}}^*(f-g)\|
 =\|A_jf\|\ge\eta^m\|f\|.
$$

This verifies uniform minimality with lower bound $\eta^m$, without
dividing by an internal node gap. Apply the cited model-space theorem.

### The reference budget is uniform over finite cluster families

Use exactly the Newton maps $T_j$ of (W54). The exact Cauchy
determinant quotients in (W34), applied to $S$ itself, give local
prefix determinants at least $e^{-2m^2W}$. Fixed-order derivatives
of $S$ and the same divided-difference integral formula bound all
entries of $H_j^S=T_jS_jT_j^*$ uniformly. The determinant/norm
argument of (W53) therefore gives
$H_j^S\succeq s_{W,m}I$ for one $s_{W,m}>0$.

There is consequently one $\sigma_S(W,m,\delta)>0$ such that every
finite admissible reference family satisfies
$\widehat S\succeq\sigma_S I$, where hats denote the full block
Newton congruence. To justify uniformity using even the qualitative
model-space theorem, suppose these finite lower bounds had infimum
zero. Concatenate translated bad finite families, with gaps at least
$\delta$, into one countable family above a fixed start. Both $S$
and the physical Newton maps are invariant under common translation.
The resulting family satisfies the Blaschke condition and the same
uniform-minimality bound just proved, so its model spaces have one
Riesz lower bound $b>0$.

For $f_j=\sum_l(T_j^*y_j)_lk_{x_{j,l}}$ this bound gives

$$
y^*\widehat S y=\left\|\sum_jf_j\right\|^2
 \ge b\sum_j\|f_j\|^2
 =b\sum_jy_j^*H_j^S y_j
 \ge bs_{W,m}\sum_j\|y_j\|^2.
$$

It applies to every bad block inside that one family, a contradiction.
Thus a uniform $\sigma_S$ exists without requiring a formula for the
model-space theorem's constants. This is the classical reference
supplier for the actual estimate, rather than a replacement of $L_0$.

### Pay nearby and distant actual blocks in the same metric

Put $r=2m-2$. For hull distance $d\ge H\ge8$, (W52), the
fixed-order derivatives of $S$ and the divided-difference formula give

$$
\| (\widehat R-\widehat S)_{ij}\|_{\rm op}
 \le mC_r(1+d)e^{-d}.
$$

In a fixed block row enumerate only the hulls with distance greater
than $H$, separately on each side. Their distances are at least
$H+k\delta$, $k\ge0$. Since $(1+d)e^{-d}$ decreases, the entire
distant-block row sum is at most

$$
2mC_re^{-H}\left[\frac{1+H}{1-q}
 +\frac{\delta q}{(1-q)^2}\right],\qquad q=e^{-\delta}.
$$

Choose $H$ so this is at most $\sigma_S/4$. Each remaining pair of
hulls lies in one physical interval of length $H+2W$. By (W33), above
one height its actual-minus-reference error in total $C^r$ norm is at
most $\varepsilon$. Newton interpolation bounds each such block by
$m\varepsilon$ in operator norm. There are at most
$3+2H/\delta$ nearby blocks per row, including the diagonal. Choose
$\varepsilon$ with
$m(3+2H/\delta)\varepsilon\le\sigma_S/4$, and choose $A_*$ to
cover the corresponding (W33) start, (W52)'s order-$r$ start and
positivity of $J$.

The same Hermitian block row-sum estimate as in (W54) gives

$$
\|\widehat R-\widehat S\|_{\rm op}\le\sigma_S/2,
\qquad \widehat R\succeq\sigma_S I/2.
$$

For the original arbitrary complex coefficients $c_j$, use (W54)'s
exact $y_j=T_j^{-*}\operatorname{diag}(\sqrt{J(a_{j,l})})c_j$.
The full physical form therefore satisfies

$$
\boxed{Q_{L_0}(c)\ge\frac{\sigma_S}{2}
 \sum_j\left\|T_j^{-*}
 \operatorname{diag}(\sqrt{J(a_{j,l})})c_j\right\|_2^2.}
\tag{W61}
$$

All interactions are included. The nearby/distant split uses the
complete normalized kernel; its direct and reflected infinite
integrals remain those already controlled in (W33) and (W52).
The constants are independent of total cluster count, coefficient
sizes and internal node gaps. Repeated physical nodes are first merged,
as in (W54).

The local node cap $m$, positive hull gap $\delta$ and bounded width
$W$ remain hypotheses. Neither uniformity as $\delta\downarrow0$ or
$m\to\infty$, nor a raw coefficient-norm lower bound, is asserted.
The arbitrary-density real-profile class of (W60) still has its own
sufficiently large gap. Fixed-window all-order positivity remains unproved by this method.

## Geometric windows allow linearly growing local sign counts

The local degree need not have one fixed upper bound across all windows
if their centers grow geometrically. Keep the complete actual $L_0$ and
the exact physical-to-Hardy transport in (W58)--(W60). Choose once
their fixed small complex neighborhoods with the strip clearance in
(W46)--(W47); the resulting $h,\Lambda$ and
$w=\operatorname{arctanh}h$ are fixed independently of all degrees.
For any fixed $q_{\rm geo}>1$, put

$$
\tau=\frac{q_{\rm geo}-1}{q_{\rm geo}+1},\qquad
\kappa=\frac{\tau}{\log\Lambda}>0.
$$

One start $A_*$ works for every finite family of real signed profiles
on $[A_j-w,A_j+w]$ with $A_1\ge A_*$,
$A_{j+1}\ge q_{\rm geo}A_j$ and local separator degree at most
$\lfloor\kappa A_j\rfloor$. The conclusion below pays all their
interactions. This complements (W60), whose same local degree cap is
fixed across the family, and (W61), whose prescribed fixed gap retains
a local node cap. It is a `repo-derived` paper application without a
literature-priority or Lean-verification claim.

### A fixed complex neighborhood controls the full separated kernel

There are fixed $r,A_0,D_0,C>0$ such that the actual normalized
continuation satisfies

$$
\boxed{\sup_{|u|,|v|\le r}|R(A+u,B+v)|
 \le C(1+|A-B|)e^{-|A-B|}
\quad(A,B\ge A_0,\ |A-B|\ge D_0).}
\tag{W62}
$$

Here $A,B$ are real, the offsets are complex, and diagonal square roots
continue their positive-real values. This is not obtained by assuming
uniformity over the derivative orders in (W52).

To prove it, take $B\ge A+D_0$, $a=A+u$, $b=B+v$ and use (W52)'s
exact forward expression

$$
\begin{aligned}
\mathcal U(a,b)&=\frac{L_0(a,b)}{\Phi(a)\Phi(b)}\\
 &=\frac14\int_0^\infty
 [(a+b+2t)e^{F_+}-(b-a+2t)e^{F_-}]\,dt,\\
F_+&=g(a+t)-g(a)+g(b+t)-g(b),\\
F_-&=g(a-t)-g(a)+g(b+t)-g(b).
\end{aligned}
$$

The even holomorphic logarithm $g$ and its right-tail derivative in
(W47) give $\Re g'(s+iy)\le-ce^{2s}$ for $s\ge T$, uniformly
on a smaller closed strip. Oddness of $g'$ gives
$-\Re g'(s+iy)\le0$ for $s\le-T$ after increasing $T$; the
remaining compact strip is bounded. Consequently, for high $A$,

$$
-\Re g'(s+iy)\le C_1e^{2A}
\qquad(s\le A+r,\ |y|\le r).
$$

Horizontal integration bounds
$\Re[g(a-t)-g(a)]\le C_1e^{2A}t$ and
$\Re[g(b+t)-g(b)]\le-c_1e^{2B}t$ for every $t\ge0$.
Choose $D_0$ with $C_1e^{-2D_0}\le c_1/2$.
Then $\Re F_-\le-(c_1/2)e^{2B}t$ on the entire half-line,
including $\Re(a-t)<0$. The two right-tail increments in $F_+$
give the same or stronger bound. Hence these complex forward integrals
are locally uniformly convergent and

$$
|\mathcal U(a,b)|\le C_2(A+B+1)e^{-2B}.
$$

Iterated identity theorems identify the formula with the already owned
continuation, because it agrees on positive real positions. No reflected
exterior or theta term has been deleted.

For normalization, write $z=A+u$ and reuse the exact diagonal identity

$$
d_*(z)=\frac{e^{2z}J(z)}{z\Phi(z)^2}
 =\frac{A}{8\pi z}M_A(u,u).
$$

By (W46), $M_A(u,u)=1+O(A^{-1})$ on the fixed disc, so $d_*$
is close to $1/(8\pi)$ there. Its positive-real square-root branch
is holomorphic and consistent on overlapping high discs. Therefore

$$
\mathcal N(z)=\frac{\Phi(z)}{\sqrt{J(z)}}
 =\frac{e^z}{\sqrt z\sqrt{d_*(z)}},\qquad
|\mathcal N(A+u)|\le C_3e^A/\sqrt A.
$$

Since $R(a,b)=\mathcal N(a)\mathcal N(b)\mathcal U(a,b)$,
its modulus is at most
$C(A+B+1)e^{A-B}/\sqrt{AB}$.
For $A\ge1$, $(A+B+1)/\sqrt{AB}\le3+B-A$.
Symmetry covers $A\ge B+D_0$ and proves (W62).

### Pay different local degrees in the original Hardy metric

Write $\varrho$ for the fixed complex Hardy-disc radius denoted $R$
in (W55), with $h=\varrho/4$ and $q_0=2/\varrho$.
Its $\operatorname{arctanh}$ image lies in (W62)'s offset disc.
For each finite real physical measure $\mu_j$, let $\nu_j$ be its
exact positive transport from (W58). Require

$$
\epsilon_jp_j\nu_j\ge0,\qquad
p_j(z)=\prod_{l=1}^{r_j}(z-s_{j,l}),\qquad
s_{j,l}\in[-h,h],\quad \epsilon_j\in\{-1,1\}.
$$

Include $r_j=0$; repeated roots and atoms at roots are allowed.
Put $a_{j,k}=\int z^k\,d\nu_j(z)$ and
$Q_j=Q_H(\nu_j)=\sum_{k\ge0}a_{j,k}^2$.
The exact normalizer from (W59),

$$
c_A(z)=\cosh(u)\sqrt{M_A(u,u)}
 =\sqrt{J(A+u)}d_A(u),\qquad u=\operatorname{arctanh}z,
$$

is holomorphic and uniformly bounded on this fixed disc by (W46).
Thus (W62) bounds the complete transported cross kernel

$$
c_{A_i}(z)c_{A_j}(v)
R(A_i+\operatorname{arctanh}z,A_j+\operatorname{arctanh}v)
$$

on the bidisc by $C_4(1+d_{ij})e^{-d_{ij}}$,
$d_{ij}=|A_i-A_j|\ge D_0$. Its Cauchy coefficients are bounded
by this number times $\varrho^{-k-l}$.
The sign-polynomial radius comparison already proved before (W55)
and Cauchy--Schwarz give

$$
\sum_{k\ge0}\varrho^{-k}|a_{j,k}|
 \le\sqrt{4/3}\left(\sum_{k\ge0}q_0^{2k}a_{j,k}^2\right)^{1/2}
 \le2\sqrt3\,\Lambda^{r_j/2}\sqrt{Q_j}.
$$

The cross series is absolutely convergent on the supports, so finite
total variation justifies its integration. With $K=12C_4$, independent
of all degrees and centers, the full physical bilinear form satisfies

$$
\boxed{|B_{L_0}(\mu_i,\mu_j)|
 \le K(1+d_{ij})e^{-d_{ij}}
 \Lambda^{(r_i+r_j)/2}\sqrt{Q_iQ_j}.}
\tag{W63}
$$

No root separation, local density, derivative factorial or total-
variation substitute enters this constant. The metric is the same
$Q_j$ that pays the actual local positive form.

### Geometric spacing absorbs linearly growing sign counts

For $i<j$, the center condition gives
$d_{ij}\ge\tau(A_i+A_j)$. If
$r_j\le\lfloor\kappa A_j\rfloor$, then
$\Lambda^{(r_i+r_j)/2}\le e^{d_{ij}/2}$.
Thus (W63) costs at most
$K(1+d_{ij})e^{-d_{ij}/2}\sqrt{Q_iQ_j}$.

Choose $A_*\ge\max(A_0,A_1)$, covering the starts in (W62) and
(W58), and so large that, with $D=(q_{\rm geo}-1)A_*$ and $q_D=e^{-D/2}$,

$$
D\ge\max(D_0,1,2w+1),\qquad
2K\left[\frac{q_D}{1-q_D}
 +\frac{Dq_D}{(1-q_D)^2}\right]\le\frac14.
$$

Every successive center gap is at least $D$, so the $n$th next center
on either side has distance at least $nD$.
The function $(1+d)e^{-d/2}$ decreases for $d\ge1$; hence the
display bounds the entire cross row sum independently of the number
of windows. Also $\kappa\le1/\log\Lambda$, so (W58) supplies
each local credit $Q_{L_0}(\mu_j)\ge Q_j/2$.
The same symmetric row estimate as in (W60) pays all interactions and
leaves

$$
\boxed{Q_{L_0}\!\left(\sum_{j=1}^N\mu_j\right)
 \ge\frac14\sum_{j=1}^NQ_H(\nu_j)>0}
\tag{W64}
$$

unless all profiles vanish. Strictness uses the same compact moment
uniqueness as (W58). This one $A_*$ and the one slope $\kappa$ work
for every finite $N$, arbitrary local sample counts and densities, and
the displayed different local degrees. They do not depend on the
maximum degree in the family. In particular, the permitted local sign
counts can be unbounded along the geometric windows.

Taking $q_{\rm geo}=\varphi^3$ gives $\tau=\varphi^{-1}$ and
$\kappa=1/(\varphi\log\Lambda)$. This specifies an allowed
spacing of physical windows; it supplies no identification with all
prime configurations or Robin integers. The growing complexity is
paid by growing gaps. Arbitrary-density small-gap positivity,
unrestricted complex-measure positivity and all-order positivity on
one fixed window remain unproved, as do the original strict Robin
upper and RH. This is not a diagonal choice of fixed-degree thresholds:
the additional actual input is (W62), whose fixed complex neighborhood
pays the explicit degree factors in (W63).

## A compact core has a paid coupling to growing remote profiles

The arbitrary compact core in (W51) can be coupled to the entire remote
profiles of (W64), whose local sign counts need not have a common fixed
cap. Reuse the complete actual $\Phi,L_0,J$, the exact transport in
(W58), and the fixed discs, $h,w,\Lambda$ in (W62)--(W64), with their
closed-strip clearance chosen once. The additional actual input is a
holomorphic compact-to-remote bound retaining both cancellations in
(W50). This is a `repo-derived` paper application without a
literature-priority or Lean-verification claim.

### Keep the compact cancellations on a fixed complex remote disc

Fix $U>0$. There are $A_U,C_U>0$ such that, with the same fixed small
remote offset radius $r$ and the positive-real diagonal square-root
continuation from (W62),

$$
\boxed{\sup_{\substack{0<a\le U\\|v|\le r}}
\left|\frac{L_0(a,A+v)}{\sqrt{J(a)}\sqrt{J(A+v)}}\right|
\le C_U\frac{e^{-A}}{\sqrt A}\qquad(A\ge A_U).}
\tag{W65}
$$

Only the remote variable is complex. At $a=0$ the original kernel
vanishes; no normalized value is assigned there.

To obtain the bound, put $b=A+v$ and use (W50)'s complete forward
integral with bracket

$$
B(a,b,t)=(a+b+2t)\Phi(t+a)-(b-a+2t)\Phi(t-a).
$$

Its first cancellation is $B(0,b,t)=0$. The same grouping of
$\partial_aB$ used in (W50) bounds its terms without $b$ uniformly by
compactness and the complete derivative tails. Its second cancellation
is $\Phi'(a)+\Phi'(-a)=0$, which bounds the coefficient of $b$ by
$C_Ut$. Thus $|B(a,b,t)|\le C_Ua(1+|b|t)$ for every $t\ge0$.
The already used right-strip bound for $g=\log\Phi$ gives

$$
\left|\frac{\Phi(b+t)}{\Phi(b)}\right|
\le e^{-ce^{2A}t}.
$$

These bounds give locally uniform convergence of the entire forward
integral in $b$. The identity theorem identifies its continuation with
the actual kernel, and direct integration yields

$$
\left|\frac{L_0(a,b)}{\Phi(b)}\right|
\le C_Ua(e^{-2A}+Ae^{-4A})\le C_Uae^{-2A}.
$$

No reflected part with $t-a<0$ or remote tail was removed. Divide by
$\sqrt{J(a)}\ge\sqrt{m_U}a$ from (W49), and use
$|\Phi(b)/\sqrt{J(b)}|\le Ce^A/\sqrt A$ from (W62), to prove (W65).

### Use the same Hardy metric for each complete remote profile

Let $\mu$ be any finite complex Borel measure on $[0,U]$, and retain
$\mathcal M(\mu)=\int\sqrt{J(a)}\,d|\mu|(a)$ from (W51).
For a real physical profile $\lambda$ on $[A-w,A+w]$, let $\nu$ be
its exact transport from (W58). Require an explicit monic separator
$p$ of degree $r_A$, roots in $[-h,h]$, with $\epsilon p\nu\ge0$;
repeated roots and atoms at roots remain allowed. Put $Q=Q_H(\nu)$.

For $u=\operatorname{arctanh}z$, the existing normalizer
$c_A(z)=\sqrt{J(A+u)}d_A(u)$ is holomorphic and uniformly bounded
on the fixed Hardy disc $|z|\le\varrho$. Consequently

$$
F_A(a,z)=\frac{d_A(u)L_0(a,A+u)}{\sqrt{J(a)}}
$$

is holomorphic there and bounded by $C_Ue^{-A}/\sqrt A$, uniformly
for $0<a\le U$. Its Cauchy coefficients, the already proved scalar
moment bound in (W63), and integration against the compact measure give

$$
\boxed{|B_{L_0}(\mu,\lambda)|
\le C_U\mathcal M(\mu)\frac{e^{-A}}{\sqrt A}
       \Lambda^{r_A/2}\sqrt Q.}
\tag{W66}
$$

This uses the same $Q$ that pays the local positive form; no local total
variation replaces it. For a complex remote profile, impose the explicit
separator condition separately on its transported real and imaginary
parts, each of degree at most $r_A$. Take $Q$ to be the sum of their two
Hardy forms. Splitting the bilinear form and absorbing $\sqrt2$ gives
(W66) with the same independence from degree, roots and density.

### Spend the whole remote credit once

Fix $q_{\rm geo}>1$ and retain
$\tau=(q_{\rm geo}-1)/(q_{\rm geo}+1)$ and
$\kappa=\tau/\log\Lambda$. Take any finite family of such real or
complex remote profiles $\lambda_j$, with

$$
A_1\ge T\ge T_0(U,q_{\rm geo}),\qquad
A_{j+1}\ge q_{\rm geo}A_j,\qquad
r_j\le\lfloor\kappa A_j\rfloor.
$$

The start includes that of (W64), $A_U$, $U+w+1$, and
$(q_{\rm geo}-1)T\ge1$. Write $E=\sum_jQ_j$ and keep the exact
nonnegative cross allowance

$$
\Gamma=\sum_j A_j^{-1}e^{-2A_j}\Lambda^{r_j}.
$$

Estimate (W66) and Cauchy--Schwarz give
$|B_{L_0}(\mu,\sum_j\lambda_j)|
\le C_U\mathcal M(\mu)\sqrt{E\Gamma}$.
The actual degree bounds and the center spacing imply

$$
\Gamma\le
\frac{e^{-(2-\tau)T}}
 {T[1-e^{-(2-\tau)(q_{\rm geo}-1)T}]}.
$$

Indeed $A_j\ge T+(j-1)(q_{\rm geo}-1)T$, and
$\Lambda^{r_j}\le e^{\tau A_j}$. The denominator is bounded away
from zero under the stated start. Reuse (W64), separately for real and
imaginary parts when required, to obtain
$Q_{L_0}(\sum_j\lambda_j)\ge E/4$. Young's inequality spends half
of this same credit on the full cross term and leaves

$$
\boxed{Q_{L_0}\!\left(\mu+\sum_j\lambda_j\right)
\ge Q_{L_0}(\mu)+\frac18\sum_jQ_j
  -C_U\frac{e^{-(2-\tau)T}}T\mathcal M(\mu)^2.}
\tag{W67}
$$

One start works for every finite family size, local sample density and
permitted degree; those degrees may grow without a common fixed cap.
The compact measure has no sign-count restriction. Its atom at zero
contributes nothing. This extends (W51)'s remote point block to the
entire growing-degree profiles and retains all their mutual interactions.

The compact size $U$ and $q_{\rm geo}$ are fixed; no uniformity as
$U\to\infty$ or $q_{\rm geo}\downarrow1$ is asserted. The estimate
assigns no sign to $Q_{L_0}(\mu)$ and supplies no comparison of
$\mathcal M(\mu)^2$ with a nearly null compact form. It gives neither
unrestricted remote-complexity control nor all-order positivity on a
fixed window. The strict original joint Robin upper remains unproved.

## One sign change on the complete high half-line

Keep the actual complete $L_0$, its positive diagonal $J$ and the
normalized kernel $R$. There are constants $A_*,c_*>0$ such that

$$
\boxed{\partial_a\partial_b\log R(a,b)
 \ge c_*e^{-2|a-b|}\qquad(a,b\ge A_*).}
\tag{W68}
$$

The start is independent of the distance between the positions. It
therefore pays the complete form of an arbitrarily dense real profile
with at most one global sign change on any compact subset of
$[A_*,\infty)$, without a width restriction. This complements
(W30)--(W36), whose starts may depend on width and sign degree, and
(W60)--(W61), which retain their separation or local node conditions.
The new input is the actual distant-position mixed logarithmic
derivative below. The existing local comparison and Schur-anchor
identity are reused; no new general positivity criterion,
literature-priority assertion or Lean verification is claimed.

### Differentiate an exact endpoint moment

Reuse global concavity of $g=\log\Phi$ from (W19), and the fixed-order
theta bounds preceding (W33). For $p=-g'$ they give

$$
\begin{aligned}
p(x)&=2\pi e^{2x}-\tfrac92+O(e^{-2x}),\\
p'(x)&=4\pi e^{2x}+O(e^{-2x}),\\
p''(x)&=8\pi e^{2x}+O(e^{-2x})
\qquad(x\longrightarrow\infty).
\end{aligned}
$$

The same owned bounds give $|g^{(k)}(x)|\le Ce^{2|x|}$ for
$1\le k\le3$. Beyond one start, $p\ge1$, $p'/p\to2$, and
$p(a)/p(b)$ is between fixed positive multiples of $e^{2a-2b}$ for
$b\ge a$. All constants $C$ below are independent of the two
positions, their ratio and their distance beyond that start.

Put $q=p(b)$ and retain the complete endpoint moments

$$
E_b(t)=\frac{\Phi(b+t)}{\Phi(b)},\qquad
I_k(b)=\int_0^\infty t^kE_b(t)\,dt,\qquad
\eta(b)=\frac{I_1(b)}{I_0(b)}.
$$

Global concavity gives $E_b(t)\le e^{-qt}$. After $t=z/q$, write

$$
G_b(z)=-\int_0^z\frac{p(b+v/q)}q\,dv,\qquad
M_k(b)=\int_0^\infty z^ke^{G_b(z)}\,dz,
\qquad I_k=q^{-k-1}M_k.
$$

The tail derivative bounds give, for every $z\ge0$,

$$
G_b(z)\le-z,\qquad
|G_b(z)+z|+|\partial_bG_b(z)|
 \le\frac{Cz^2}{q}e^{2z/q}.
$$

For the derivative, set $\kappa=q'/q$. Its exact integrand is

$$
\partial_b\frac{p(b+v/q)}q
 =\frac{p'(b+v/q)-\kappa p(b+v/q)}q
 -\kappa\frac vq\frac{p'(b+v/q)}q.
$$

The first numerator vanishes at $v=0$ and its derivative in $v/q$
is $O(qe^{2v/q})$; the second term has the same
$O((v/q)e^{2v/q})$ bound. Integration proves the displayed estimate,
including the dependence of the scale $q$ on $b$. The bound for
$G_b+z$ follows from the integral remainder for $p(b+u)-q$.
For $q\ge4$, the exponential difference bound and differentiation
under these integrable majorants yield
$M_k=k!+O(q^{-1})$, $M_k'=O(q^{-1})$ for $k=0,1$. Consequently

$$
\boxed{\eta=q^{-1}(1+O(q^{-1})),\qquad
 \eta'=-q'/q^2+O(q^{-2}),\qquad
 I_0'/I_0=O(1),\qquad (b\eta)'\le-b/q}
\tag{W69}
$$

at one larger start. The last sign uses $q'/q\to2$ and $b\to\infty$;
it is uniform over all larger $b$.

### The full distant remainder is smaller than its mixed curvature

Suppose $b\ge a+D$, and set $P=p(a)$,
$\rho=P/q$, $X=(b/a)\rho$. Reuse (W52)'s exact full formula:

$$
\begin{aligned}
\mathcal U(a,b)&=\frac{L_0(a,b)}{\Phi(a)\Phi(b)}
 =\frac14\int_0^\infty E_b(t)H(a,b,t)\,dt,\\
H&=(a+b+2t)f_+-(b-a+2t)f_-,\qquad
 f_\pm=\frac{\Phi(a\pm t)}{\Phi(a)}.
\end{aligned}
$$

The reflected factor retains the original even theta function also
when $t>a$. Global concavity gives $f_\pm\le e^{Pt}$ on this whole
half-line, and the owned whole-line derivatives give
$|g^{(k)}(a\pm t)|\le CPe^{2t}$ for $k\le3$.
Let $r_\pm=f_\pm-1\mp g'(a)t$. The exact integral Taylor remainder
and its first $a$ derivative satisfy

$$
|r_\pm|+|\partial_ar_\pm|
 \le CP^2t^2(1+Pt)e^{(P+6)t}.
$$

Indeed $\partial_t^2f_\pm=(g''(a\pm t)+g'(a\pm t)^2)f_\pm$,
while its $a$ derivative uses $g'''$ and
$\partial_af_\pm=[g'(a\pm t)-g'(a)]f_\pm$;
the last difference is bounded by $CPte^{2t}$. These bounds apply
to every point of the integral remainder, including negative
reflected arguments.

Keep the exact affine coefficients:

$$
\begin{aligned}
H&=2a+2bg'(a)t+H_2,\\
H_2&=4g'(a)t^2+(a+b+2t)r_+-(b-a+2t)r_-,\\
Z&=\frac{2\mathcal U(a,b)}{aI_0(b)}=1+T+F,\\
T&=\frac{g'(a)}a\,b\eta(b),\qquad
F=\frac1{2aI_0(b)}\int_0^\infty E_b(t)H_2(a,b,t)\,dt.
\end{aligned}
$$

The bound for $r_\pm$ controls $H_2$, its $a$ derivative and its
explicit $b,ab$ derivatives with the additional factor
$a+b+1+t$. Differentiating the normalized density
$E_b(t)/I_0(b)$ multiplies it by

$$
g'(b+t)-g'(b)-I_0'/I_0,
\qquad
\left|g'(b+t)-g'(b)-I_0'/I_0\right|
 \le C(1+qt e^{2t}).
$$

Choose $D$ and the start so that $q\ge2(P+8)$. Every differentiated
remainder is then dominated by a polynomial times $e^{-qt/2}$.
Division by $I_0$ costs $O(q)$, the $t^2$ integral costs $O(q^{-3})$,
and a factor $Pt$ or $qt$ costs $P/q$ or a fixed constant.
The affine $t$ term costs one further $q^{-1}$; differentiating
$1/a$ costs at most one. Since $a\ge1$ and $b\ge a$, this proves

$$
\boxed{\max_{i,j\in\{0,1\}}|\partial_a^i\partial_b^jF|
 \le C\frac ba\rho^2=CX\rho,\qquad
 T_{ab}\ge X,\qquad
 \max_{i,j\in\{0,1\}}|\partial_a^i\partial_b^jT|\le CX.}
\tag{W70}
$$

For $T_{ab}$ use (W69) and
$\partial_a(g'(a)/a)=-(p'(a)-p(a)/a)/a\le-P/a$
at the same larger start. Thus the main mixed derivative has a
positive lower bound before either remainder is estimated.

Both $\rho$ and $X$ tend uniformly to zero as $D\to\infty$, since
$X\le C(1+b-a)e^{-2(b-a)}$. Fix one $D$ so large that (W70)
gives $|Z-1|\le1/2$, $Z_{ab}\ge3X/4$ and
$|Z_aZ_b|\le X/16$. Then

$$
\partial_a\partial_b\log Z
 =Z_{ab}/Z-Z_aZ_b/Z^2\ge X/4.
$$

The normalizations from $R$ to $\mathcal U$ to $Z$ are exact positive
separable factors, so they leave this mixed logarithmic derivative
unchanged. Also $X\ge ce^{-2(b-a)}$. This proves (W68) throughout
the distant region; symmetry covers the opposite ordering.
For $|a-b|\le D$, reuse (W30) with this one fixed width $D$.
The maximum of its start and the preceding start, with a smaller
$c_*>0$, proves (W68) on the entire high half-line.

### One anchor pays every cross term of a one-change measure

Fix $s\ge A_*$. Define the nonnegative functions

$$
\begin{aligned}
\Xi_s(a,b)&=
 \int_{\min(a,s)}^{\max(a,s)}
 \int_{\min(b,s)}^{\max(b,s)}e^{-2|u-v|}\,dv\,du,\\
\Gamma_s(a,b)&=R(a,s)R(s,b)
 \bigl(1-e^{-c_*\Xi_s(a,b)}\bigr).
\end{aligned}
$$

Since $R(s,s)=1$, integration of (W68) gives

$$
\Psi_s(a,b):=\log R(a,b)-\log R(a,s)-\log R(s,b)
 =\int_s^a\int_s^b\partial_u\partial_v\log R(u,v)\,dv\,du.
$$

Its sign is that of $(a-s)(b-s)$ and
$|\Psi_s|\ge c_*\Xi_s$. For the already-owned rank-one Schur residual
$B_s=R(a,b)-R(a,s)R(s,b)$ this implies
$\operatorname{sgn}((a-s)(b-s))B_s\ge\Gamma_s$ off the anchor:
use $e^x-1\ge1-e^{-x}$ for $x\ge0$ and the exact exponential
identity for $x\le0$. Both sides vanish at the anchor.

Let $\mu\ne0$ be a real finite measure of compact support in
$[A_*,\infty)$, and suppose
$\epsilon(a-s)\mu\ge0$ for some $\epsilon\in\{-1,1\}$.
Set $d\nu=\sqrt J\,d\mu$ and $z_s=\int R(s,a)\,d\nu(a)$.
Reuse (W36)'s exact Schur decomposition to obtain

$$
\boxed{Q_{L_0}(\mu)\ge z_s^2+
 \iint\Gamma_s(a,b)\,d|\nu|(a)d|\nu|(b)>0.}
\tag{W71}
$$

The sign contract pays the complete residual double integral.
If there is mass off $s$, $\Gamma_s$ is strictly positive on its
product with itself. Otherwise the nonzero measure is an atom at
$s$ and $z_s\ne0$. The atom at $s$ has unrestricted sign and has
not been dropped. Compactness makes all integrals finite; no upper
endpoint appears in $A_*$ or $c_*$. One-signed measures were already
covered by (W14).

This pays arbitrary density and arbitrarily wide compact support for
one global sign change. It does not cover fixed degrees $r\ge2$ on
this whole half-line, arbitrary complex measures, the linear span of
the sign cones or unrestricted all-order positivity on one fixed
physical interval. No compact-core sign, strict all-integer Robin
upper or RH proof follows. The result is a repository-derived paper
estimate, not a Lean/kernel-certified theorem.


## Fixed finite sign degree on the complete high half-line

Keep the same complete actual kernel $L_0$, its positive diagonal $J$
and $R=L_0/\sqrt{J(a)J(b)}$. For every prescribed integer $m\ge3$
there is one $A_m$ such that all ordered row/column minors of $R$
through size $m$, including their Hermite-confluent versions, are
strictly positive for nodes in $[A_m,\infty)$. The start depends on
$m$ but not on support width, sample density or the upper endpoint.
The new input is a relative estimate for the actual distant mixed
jets. Fixed-width (W33), the classical Chebyshev criterion and the
existing Schur consumer are reused. This is a paper derivation, with
no literature-priority or Lean/kernel-verification claim.

### Complete endpoint moments retain their fixed jets

Fix $n\ge2$, put $g=\log\Phi$, $P=p(a)=-g'(a)$, $q=p(b)$,
$\rho=P/q$ and $r=b/a$ for $b\ge a+D$. All constants below may
depend on $n$, not on either position or their distance. The fixed-order
theta bounds preceding (W33) give, for every fixed derivative order,

$$
p(x)=2\pi e^{2x}-\tfrac92+O(e^{-2x}),\qquad
p^{(j)}(x)=2^{j+1}\pi e^{2x}+O_j(e^{-2x})\quad(j\ge1).
$$

They also give the owned whole-line bounds on derivatives of $g$.
Use (W69)'s complete moments $I_k$, now through $k=n$, and put
$\mu_k=I_k/I_0$. For $0\le k\le n$ and $0\le j\le n-1$,

$$
\boxed{\partial_b^j\mu_k(b)
 =k!(-2k)^j q^{-k}+O_n(q^{-k-1})\quad(k\ge1),\qquad
\mu_0=1.}
\tag{W72}
$$

Here and below $0^0=1$, while a positive derivative of the constant
$\mu_0$ is zero. To justify every differentiated moment, retain the
exact change $t=z/q$ from (W69). Set
$R_b(v)=p(b+v/q)/q$ and $G_b(z)=-\int_0^zR_b(v)dv$.
The identity

$$
R_b(v)-1=\int_0^v\frac{p'(b+s/q)}{q^2}\,ds
$$

and the fixed-order bounds give

$$
|\partial_b^j(G_b(z)+z)|
 \le\frac{C_nz^2}{q}(1+z/q)^{n-1}e^{2z/q}
\quad(0\le j\le n-1),\qquad G_b(z)\le-z.
$$

For $j\ge1$ the left side is just $|\partial_b^jG_b|$.
The chain rule gives integrable majorants consisting of a fixed
polynomial times $e^{-z/2}$ once $q$ exceeds one fixed constant.
The exponential difference bound and differentiation under these
majorants yield
$M_k:=\int_0^\infty z^ke^{G_b(z)}dz=k!+O_n(q^{-1})$ and
$M_k^{(j)}=O_n(q^{-1})$ for $1\le j\le n-1$.
Since $I_k=q^{-k-1}M_k$, $q'/q=2+O(q^{-1})$, and all positive
fixed derivatives of $q'/q$ are $O_n(q^{-1})$, the quotient rule
proves (W72). In particular all fixed positive derivatives of
$\log I_0$ are bounded.

### An exact finite-rank expansion with a relative remainder

Let

$$
c_k(a)=\frac{\Phi^{(k)}(a)}{k!\Phi(a)},\qquad
\epsilon_k=\begin{cases}0&k\text{ even},\\1&k\text{ odd},\end{cases}
$$

and define

$$
U_0=1,\qquad
U_k=\begin{cases}
c_k+2c_{k-1}/a,&k\ge2\text{ even},\\
c_k/a,&k\text{ odd},
\end{cases}
\qquad V_k(b)=b^{\epsilon_k}\mu_k(b).
$$

Retain (W70)'s exact positive separable normalization

$$
Z(a,b)=\frac{2L_0(a,b)}{a\Phi(a)\Phi(b)I_0(b)}.
$$

Taylor's formula inside its full forward-variable integral gives

$$
\boxed{Z(a,b)=\sum_{k=0}^{n-1}U_k(a)V_k(b)+F_n(a,b),\qquad
\max_{0\le i,j<n}|\partial_a^i\partial_b^jF_n|
 \le C_n r\rho^n.}
\tag{W73}
$$

The parity and the $2c_{k-1}/a$ term follow before any estimate:
if $f_\pm=\Phi(a\pm t)/\Phi(a)$, then

$$
\frac{(a+b+2t)f_+-(b-a+2t)f_-}{2a}
 =\sum_{k\text{ even}}c_kt^k
  +\frac ba\sum_{k\text{ odd}}c_kt^k
  +\frac2a\sum_{k\text{ odd}}c_kt^{k+1}.
$$

This line denotes the Taylor coefficients, not an interchange of an
infinite Taylor series with the improper integral. Truncate at degree
$n-1$. The omitted last term from $2t(f_+-f_-)$ is included in $F_n$.

For completeness, the integral Taylor remainder of order $n$ obeys

$$
\max_{0\le i<n}|\partial_a^i
 [f_\pm-\sum_{k<n}(\pm1)^kc_kt^k]|
 \le C_nP^nt^n(1+Pt)^{n-1}e^{(P+C_n)t}.
$$

Here $c_k$ already contains the sign of $\Phi^{(k)}$; the plus
expansion uses $c_kt^k$ and the minus expansion uses $(-1)^kc_kt^k$.
The remainder estimate follows from differentiating the integral
Taylor remainder, the owned whole-line derivative bounds, global
concavity $f_\pm\le e^{Pt}$, and
$|\partial_a^j\log f_\pm|\le C_nPt e^{2t}$ for fixed $j\ge1$.
It remains valid when $a-t<0$.
After dividing the affine coefficients by $2a$, every required
$a$ derivative is bounded by a constant times
$r(1+t)P^nt^n(1+Pt)^{n-1}e^{(P+C_n)t}$.
The explicit $b$ derivatives of those coefficients have the same bound.
Each derivative of the normalized density
$[\Phi(b+t)/\Phi(b)]/I_0(b)$ is the density times a fixed polynomial
in logarithmic derivatives bounded by $C_n(1+qt e^{2t})$.
Choose $D$ and the high start so that $q\ge2(P+C'_n)$.
Integrating the resulting bounds, including all density derivatives,
against $Ce^{-qt}q$ proves (W73). No part of either half-line integral
is removed.

### Scale the complete jet before comparing its determinant

The fixed-order theta expansion and Bell's derivative formula give
$c_k^{(i)}=(-1)^k(2k)^iP^k/k!+O_n(P^{k-1})$ for $k\ge1$.
Set

$$
\alpha_k=P^ka^{-\epsilon_k},\qquad
\beta_k=q^{-k}b^{\epsilon_k},\qquad
 d_k=\alpha_k\beta_k=r^{\epsilon_k}\rho^k.
$$

Let $\widehat U$ have entries $U_k^{(i)}/\alpha_k$ and
$\widehat V$ entries $V_k^{(j)}/\beta_k$, with $0\le i,j,k<n$.
Equations (W72)--(W73) imply

$$
\widehat U_{ik}=
 \frac{(-1)^k}{k!}(2k)^i+O_n(a^{-1}+P^{-1}),\qquad
\widehat V_{jk}=k!(-2k)^j+O_n(b^{-1}+q^{-1}).
$$

The $k=0$ columns are exactly $(1,0,\ldots,0)^T$.
These fixed Vandermonde limits are invertible, so both inverse norms
are bounded beyond a start depending only on $n$. Write the complete
mixed jet matrix $\mathcal J_nZ=[\partial_a^i\partial_b^jZ]_{i,j<n}$
as

$$
\widehat U^{-1}(\mathcal J_nZ)\widehat V^{-T}
 =\operatorname{diag}(d_0,\ldots,d_{n-1})+\mathcal E,
\qquad \|\mathcal E\|\le C_nr\rho^n.
$$

Since $r\ge1$ and $r\rho\le C(1+b-a)e^{-2(b-a)}$, choose one
$D=D_n$ so large that $r\rho<1$. Successive $d_k$ then decrease:
their ratios are $r\rho$ and $\rho/r$. Consequently

$$
\|\operatorname{diag}(d_k)^{-1}\mathcal E\|
 \le C_n\frac{r\rho^n}{r^{\epsilon_{n-1}}\rho^{n-1}}
 \le C_nr\rho.
$$

Increasing $D_n$ makes this as small as required, uniformly in both
positions. This scaling is essential: an absolute error in the
unscaled determinant would not pay its small distant main term.
The determinants of the two limiting Vandermonde matrices have
product

$$
\kappa_n=2^{n(n-1)}\prod_{k=0}^{n-1}(k!)^2>0.
$$

Choose the high start so their actual determinant product is at least
$\kappa_n/2$, and $D_n$ so the transformed relative determinant
is at least $1/2$. With $N_n=n(n-1)/2$ and
$e_n=\lfloor n/2\rfloor$, this proves

$$
\boxed{\det\mathcal J_nZ(a,b)
 \ge\frac{\kappa_n}{4}\,r^{e_n}\rho^{N_n}>0
 \qquad(b\ge a+D_n).}
\tag{W74}
$$

For $n=3$, the leading factor is
$\kappa_3r\rho^3=256(b/a)(P/q)^3$. Terms retained only through
first order have rank at most two and would lose this main term.

Multiplication by positive separable factors changes a mixed jet
determinant only by a positive factor, using triangular derivative
matrices. Thus (W74) gives the actual mixed jet sign for $R$ and
$L_0$. Symmetry treats $a\ge b+D_n$.
On $|a-b|\le D_n$, reuse (W33) through total order $2n-2$.
The confluent Cauchy determinant gives

$$
\det\mathcal J_n[\operatorname{sech}(a-b)]
 =\left(\prod_{k=0}^{n-1}(k!)^2\right)
   \operatorname{sech}^{n^2}(a-b)>0.
$$

Its minimum on this one fixed strip is positive. Uniform derivative
convergence therefore pays the same actual jet sign there after
increasing the start. Taking the maximum for $1\le n\le m$ yields
one start for all those orders, independent of distance.

### Reuse the classical Chebyshev criterion twice

Use Grau--Mañosas--Villadelprat,
[*A Chebyshev criterion for Abelian integrals*, arXiv:0805.1140v2](https://arxiv.org/pdf/0805.1140v2),
Definitions 2.1--2.2 and Lemma 2.3(a)--(b), printed pp.4--5.
It states the equivalence of nonvanishing leading Wronskians and the
extended complete Chebyshev property for analytic functions on an
open interval, as well as its ordinary collocation counterpart.
Only this classical criterion is reused, not that paper's additional
Abelian-integral hypotheses. Analyticity of the present actual kernel
is already supplied in (W37); the positive diagonal makes $R$ analytic.

For fixed $a$, apply the criterion in $b$ to
$R(a,b),\partial_aR(a,b),\ldots,\partial_a^{m-1}R(a,b)$.
Their leading Wronskians are the positive mixed jets just paid.
Their ordered Hermite collocations are nonzero by the zero-count
property and positive by coalescence and the positive local jets.
For a fixed ordered column multiset, these collocations are the
leading $a$-Wronskians of its column functions
$\partial_b^jR(a,b_\ell)$. Apply the same criterion in $a$.
It follows that every ordered row/column Hermite minor through size
$m$ is positive. Increase the reported start by one so all compact
node sets lie inside the open interval of application. In (W34)'s
normalized notation this gives

$$
\boxed{\mathcal Q_n(R;\mathbf a,\mathbf b)>0
 \quad(1\le n\le m,\quad
 \mathbf a,\mathbf b\text{ ordered in }[A_m,\infty)),}
\tag{W75}
$$

including all coincident-node limits. No uniform assertion over $m$
is made.

### Consume the same complete form for finite sign degree

Fix $r\le m-1$ and a monic separator $p$ of degree $r$ with roots
in $[A_m,T]$, allowing multiplicities. Let $\mu\ne0$ be a finite real
measure supported in $[A_m,T]$ with $\epsilon p\mu\ge0$.
Use exactly (W35)--(W36)'s Hermite anchor matrix $E$, observation
vector $h$, $d\nu=\sqrt J\,d\mu$ and $z=\int h\,d\nu$.
Equation (W75) makes $E$ positive definite and the exact quotient
$\mathcal Q_{r+1}(R;(s,a),(s,b))/\mathcal Q_r(R;s,s)$ positive
and continuous on the full compact node sets. Hence its minimum
$c_{m,r,T}>0$ can be chosen uniformly in the separator roots.
The existing exact Schur identity therefore gives

$$
\boxed{Q_{L_0}(\mu)\ge z^TE^{-1}z+
 c_{m,r,T}\left(\int|p(a)|\,d|\nu|(a)\right)^2>0.}
\tag{W76}
$$

For degree zero use already owned one-signed positivity. The root
atoms in positive degrees keep unrestricted signs; if all mass is
at the roots, the positive anchor square supplies strictness just as
in (W36). The constant in the final moment lower bound may depend on
$T$; the high start does not. Every direct/reflected contribution and
all mutual sign-block interactions remain in the actual full form.

Thus each fixed finite separator degree has a width-independent high
half-line, including arbitrary sample density and confluence. This
does not give one start for all degrees, unrestricted complex measures,
all-order positivity on one fixed interval, compact-core positivity,
the independent original Robin signed upper, or RH. The analytic
finite-degree gain is not a claim that FIB coordinate changes preserve
or improve the arithmetic form.


## An explicit growing degree range on arbitrary-width supports

There is a constant $C>0$ for the complete actual kernel such that
(W75)--(W76) hold with

$$
\boxed{A_m=\exp\!\bigl(Cm^4\log(m+1)\bigr),\qquad m\ge3.}
\tag{W77}
$$

Thus the finite separator degree may grow without bound with the
minimum support position, subject to
$Cm^4\log(m+1)\le\log A$. The support above $A$ may have arbitrary
finite width and density, and the roots may coincide. This bounds the
growth of the order-dependent start; it is not a diagonal selection of
unknown fixed-order starts. The complete endpoint expansion and Chebyshev--Schur
consumer remain (W72)--(W76). The additional estimates below pay the
order-dependent constants in that actual application. No numerical value of $C$, optimal exponent, common start for every
order, literature priority or Lean verification is claimed.

### A complex comparison whose near-strip cost is explicit

Fix small complex discs of radius $2\delta>0$ with the strip clearance
already supplied in (W46)--(W47). There are absolute $C_0,A_0$ such
that, for real $A\ge A_0$, $D\ge0$, $A\ge C_0(D+1)$ and
$|u|,|v|\le2\delta$,

$$
\boxed{|R(A+u,A+D+v)-\operatorname{sech}(u-D-v)|
 \le\frac{C_0(D+1)}A.}
\tag{W78}
$$

The discs, $C_0$ and $A_0$ do not depend on $D$. All diagonal square
roots continue the positive-real branch as in (W62).

To verify the distance dependence, use the existing congruence
$\mathcal P(a,b)=8\pi e^{a+b}L_0(a,b)/(\Phi(a)\Phi(b))$.
Put $a=A+u$, $b=A+D+v$, $x=(a+b)/2$, $d=(a-b)/2$ and
$\varepsilon=e^{-2A}$. The direct calculation in (W46), retaining
$D$ in its constants, has

$$
F_0=-2\pi(e^{2u}+e^{2(D+v)})s,\qquad
\Re F,\Re F_0\le-cs,
$$

$$
|F-F_0|\le C\varepsilon e^{2D}
 (s+s^2e^{2\varepsilon s}).
$$

The same exponential difference identity on the complete half-line
therefore gives

$$
\mathcal P^{\rm direct}(a,b)
=x\operatorname{sech}(a-b)
 +O\!\left((A+D+1)e^{-2A+3D}\right).
$$

For the reflected contribution retain exactly (W46)'s representation
with $\mathscr H(x,z)=g(x+\sqrt z)+g(x-\sqrt z)$.
For every $s\ge0$ one still has
$|\Im\sqrt{d^2+\varepsilon s}|\le|\Im d|$.
On the positive half of the $q$-segment in the formula for
$\mathscr H_z$, the real argument is at least $\Re x\ge A-O(\delta)$;
on its negative half use the same global upper bound on $\Re g''$.
Consequently, with constants independent of $D$,

$$
\Re[\mathscr H(x,d^2+\varepsilon s)-\mathscr H(x,d^2)]
 \le-ce^Ds.
$$

The reflected prefactor has size at most $Ce^D$, so its full integral
is $O(1)$, uniformly in $D$. The region where the negative argument
leaves the right tail remains included. No contour truncation is used.
Finally (W46) and (W62) supply
$\mathcal P(z,z)=z+O(1)$ on every such high diagonal disc, uniformly
in its center, and

$$
R(a,b)=\frac{\mathcal P(a,b)}
 {\sqrt{\mathcal P(a,a)\mathcal P(b,b)}}.
$$

For $A\ge C_0(D+1)$,
$x/\sqrt{ab}=1+O((D+1)/A)$ and
$(1+D/A)e^{-2A+3D}=O(A^{-1})$ after enlarging $C_0,A_0$.
These complete estimates prove (W78), including its uniform complex
neighborhood. It is not an assertion at $D$ arbitrarily large relative
to $A$; the distant account is supplied separately by (W74).

### Pay the constants in the full distant endpoint expansion

Choose one sufficiently large constant $C_1$ and set

$$
B_n=\exp\!\bigl(C_1n^2\log(n+1)\bigr)\quad(n\ge2).
$$

The moment, Taylor and finite-matrix costs in (W72)--(W74) admit the
following simultaneous bounds at $a\ge B_n^4$:

$$
\begin{aligned}
\|[\partial_a^i\partial_b^jF_n]_{i,j<n}\|_2&\le B_n r\rho^n,\\
\|\widehat U-\widehat U_\infty\|&\le B_n/a,&
\|\widehat V-\widehat V_\infty\|&\le B_n/b,\\
\|\widehat U_\infty^{-1}\|+
\|\widehat V_\infty^{-1}\|&\le B_n.
\end{aligned}
\tag{W79}
$$

The first line is used for $b-a\ge D_0$ with a fixed sufficiently
large $D_0$; the other lines use $b\ge a$. The symbols and exact
rank-$n$ expansion are unchanged from (W73)--(W74). Here is a
quantitative accounting without unknown order-dependent constants.

First, Cauchy estimates on one smaller fixed source strip give
$|g^{(j)}(z)|\le C^{j+1}j!e^{2|\Re z|}$ and the corresponding
right-tail remainder bound $C^{j+1}j!e^{-2\Re z}$.
For complex $b$ in a fixed high disc, $q=p(b)$ has
$\Re q\ge c|q|$, and horizontal integration gives

$$
\Re[g(b+t)-g(b)],\ \Re(-qt)\le-c|q|t,\qquad
|g(b+t)-g(b)+qt|\le C|q|t^2e^{2t}.
$$

The classical exponential integral and the same exponential difference
identity used above give, for every $k\ge0$,

$$
\left|I_k(b)-k!q^{-k-1}\right|
 \le C^{k+3}(k+2)!|q|^{-k-2}.
$$

In particular $I_0$ is nonzero on those high discs. Apply the ordinary
quotient and Cauchy estimates to $I_k/I_0$; compare
$p(b+w)^{-k}$ with $p(b)^{-k}e^{-2kw}$ on a smaller fixed disc.
For $k,j<n$ the resulting error constants in (W72) are bounded by
$(Cn)^{Cn}$, which is below $B_n$ after increasing $C_1$.

For the other endpoint, the finite Bell formula for
$\Phi^{(k)}/\Phi$ has leading term $(-p)^k$; all other monomials have
at most $k-1$ factors. The same fixed-disc Cauchy estimates bound
its $i<n$ parameter derivatives and the coefficient errors in
$\widehat U$ by $(Cn)^{Cn}$ times the powers already displayed in
(W73)--(W74). Differentiating $a^{-1}$ adds at most $i!$ and the
stated $a^{-1}$ loss. The analogous $b$ factor contributes $b^{-1}$.

For the complete Taylor remainder, keep its complex parameter discs
and apply the integral remainder before estimating. The Bell formula
and the whole-strip bound give
$|\partial_t^nf_\pm(t)|\le n!(CP)^ne^{(CP+Cn)t}$ there, where
$P$ denotes the real center's $p$-value. The omitted affine $2t$ term
has the same allowance. The complex normalized density is bounded by
$Cq e^{-cqt}$ with the real center's $q$-value. Choose $D_0$ fixed
so that its latter exponent dominates $CPt$, and use $a\ge B_n^4$
to dominate $Cnt$. Integration gives a remainder at most
$(Cn)^{Cn}r\rho^n$ on those discs. Cauchy differentiation through
$i,j<n$ adds $i!j!\delta^{-i-j}$ and preserves a bound of the same
$(Cn)^{Cn}$ shape. Thus the first line of (W79) includes all mixed
jets and the entire reflected exterior.

Finally apply Batenkov,
[*On the norm of inverses of confluent Vandermonde matrices*,
arXiv:1212.0172v2](https://arxiv.org/pdf/1212.0172v2),
Definition 1 and Theorem 1, equation (1.1), printed p.1.
Use its ordinary-node case with $N=n$, every multiplicity one,
$x_k=k/(n-1)$, $0\le k<n$, and $\delta=1/(n-1)$.
These auxiliary nodes lie in the unit disc and have the required
separation. The published row bound gives
$\|\widetilde V^{-1}\|_\infty\le2[2(n-1)]^n$.
For $V_{ik}=(2k)^i$, write
$V=\operatorname{diag}([2(n-1)]^i)\widetilde V$;
the inverse row-scaling factor has norm at most one.
Converting to Euclidean operator norm costs at most $\sqrt n$,
and the factorial column factors in the two limiting matrices cost
at most $(n-1)!$. Thus their inverse norms are bounded by
$(Cn)^{Cn}$. This is a direct published-theorem application, without
reproving a generic inverse formula or imposing any spacing on the
physical support nodes.

The moment and Taylor estimates above initially bound entries.
Converting an $n\times n$ entrywise bound to Euclidean operator norm
costs at most $n$. Enlarging $C_1$ once absorbs this factor as well
as the finite matrix factors, and verifies the operator-norm first
line and all other bounds in (W79) with one constant.

For $a\ge B_n^4$, these bounds and the finite Neumann estimate give
actual inverse norms at most $2B_n$ and an actual determinant-factor
product at least $\kappa_n/2$. In the transformed jet, the remainder
has norm at most $4B_n^3r\rho^n$. Choose

$$
D_n=D_0+8\log B_n.
$$

Since $r\rho\le C(1+b-a)e^{-2(b-a)}$, enlarging $C_1,D_0$ once
gives $4B_n^3r\rho\le1/(8n)$ for every $b-a\ge D_n$.
The same decreasing-diagonal comparison in (W74) therefore pays the
relative determinant, with factor at least $1/2$. Thus its complete
actual lower bound holds whenever $a\ge B_n^4$ and $b-a\ge D_n$.
In particular $D_n\le C_2n^2\log(n+1)$ with one absolute $C_2$.

### Pay the remaining strip before allowing the order to grow

Apply bivariate Cauchy estimates to (W78). For real $a,b$ with
$A=\min(a,b)\ge C_0(D+1)$ and $|a-b|\le D$, they give

$$
\max_{i,j<n}|\partial_a^i\partial_b^j(R-S)|
 \le (Cn)^{2n}\frac{C(D+1)}A,\qquad S(a,b)=\operatorname{sech}(a-b).
$$

The entries of the reference jet obey the corresponding
$(Cn)^{2n}$ bound, with no $D$ dependence. The finite determinant
multilinearity bound thus supplies

$$
|\det\mathcal J_nR-\det\mathcal J_nS|
 \le\exp\!\bigl(C_3n^2\log(n+1)\bigr)\frac{D+1}A,
$$

when the displayed entry error is at most one. Meanwhile the exact
confluent Cauchy determinant already used in (W74) gives

$$
\det\mathcal J_nS=
 \left(\prod_{k=0}^{n-1}(k!)^2\right)\operatorname{sech}^{n^2}(a-b)
 \ge e^{-n^2D}.
$$

Use $D=D_n$. Its preceding explicit bound shows that
$A\ge\exp(C_4n^4\log(n+1))$ pays half of this positive reference
minor, as well as $B_n^4$, $C_0(D_n+1)$ and the entry-error condition.
One enlargement of $C_4$ works for every $n\ge2$.
Take the maximum through $n=m$, and enlarge it once to leave the
open-interval clearance required by (W75). The same classical
Chebyshev applications and unchanged Hermite Schur consumer prove
(W77). The minor and weighted-moment constants retain their stated
support-endpoint dependence.

This gives an explicit unbounded degree range for complete real
profiles on arbitrary-width high supports. It does not give all orders
at any fixed start, positivity for unrestricted complex measures,
compact-core positivity or the original strict Robin joint upper.

## A shrinking gap pays arbitrary complex theta samples on the full high half-line

Keep the complete actual odd kernel $L_0$, its diagonal $J(a)=L_0(a,a)$ and $R(a,b)=L_0(a,b)/\sqrt{J(a)J(b)}$. Reuse the exact complete forward integral from (W52), the real restriction of the already proved theta expansion (W23)/(W47), and the classical Cauchy inverse formula for the reference in (W34)/(W61). No theta-series proof, generic interpolation theorem or numerical certificate is repeated. This is a source-specific paper application, without a literature-priority or Lean/kernel claim.

For every fixed $\kappa>\pi^2/2$, one start $A_\kappa$ works for all finite sets of distinct physical nodes $a_i\ge A\ge A_\kappa$ with minimum gap

$$
|a_i-a_j|\ge\delta_A:=\frac{\kappa}{\log A}\quad(i\ne j).
$$

There is no bound on the number of nodes or on their upper endpoint. The quantitative estimate below concerns the same actual complete kernel and arbitrary complex coefficients.

### Compare the full actual kernel uniformly over both escaping positions

There are constants $C,A_0>0$ independent of both positions such that

$$
\boxed{\left|R(a,b)-\operatorname{sech}(a-b)\right|
\le \frac CA(1+|a-b|)e^{-|a-b|}\qquad(a,b\ge A\ge A_0).}
\tag{W80}
$$

Unlike (W33), the containing interval has no fixed width. To verify it, write $b=a+d$, $d\ge0$, and $Q=e^{2a}+e^{2b}$. The owned real expansion is

$$
g(s)=\log\Phi(s)=\log(4\pi^2)+\tfrac92s-\pi e^{2s}+v(s),\qquad v(s)=O(e^{-2s})\quad(s\ge1).
$$

The same formula defines a continuous $v$ on the whole real axis. Evenness of $g$ gives $v(s)\to-\infty$ as $s\to-\infty$, so $\sup_{\mathbb R}v<\infty$. This upper bound does not assert that the right-tail expansion is a two-sided asymptotic.

In the exact forward formula put

$$
U_+=\frac14\int_0^\infty(a+b+2t)e^{g(a+t)-g(a)+g(b+t)-g(b)}\,dt,
$$

$$
U_-=\frac14\int_0^\infty(d+2t)e^{g(a-t)-g(a)+g(b+t)-g(b)}\,dt,\qquad
\frac{L_0(a,b)}{\Phi(a)\Phi(b)}=U_+-U_-.
$$

For $U_+$, the substitution $z=e^{2t}-1$ yields

$$
U_+=\frac18\int_0^\infty
[a+b+\log(1+z)](1+z)^{7/2}e^{-\pi Qz}e^{\Delta v_+(z)}\,dz.
$$

Here $|\Delta v_+(z)|\le C e^{-2a}$ uniformly for every $z\ge0$, because both shifted arguments stay on the right tail. Elementary Laplace integrals of these fixed polynomial weights give

$$
U_+=\frac{a+b}{8\pi Q}\bigl(1+O(e^{-2a})\bigr),
$$

uniformly for all $b\ge a\ge A_0$. For example,
$|(1+z)^{7/2}-1|\le C z(1+z)^3$ and $\log(1+z)\le z$ bound the relative integral error by $C/Q\le C e^{-2a}$; the constants do not depend on $a+b$ since $a+b\ge2$.

For $U_-$ the global upper bound on $v$, not a deleted reflected tail, gives

$$
e^{g(a-t)-g(a)+g(b+t)-g(b)}
\le C\exp\{-2\pi e^{a+b}[\cosh(d+2t)-\cosh d]\}\qquad(t\ge0).
$$

This remains true when $a-t<0$. The function $u/\sinh u$ decreases on $[0,\infty)$, with value $1$ at zero. Substituting $u=d+2t$, then $x=\cosh u-\cosh d$, therefore gives

$$
0\le U_-\le C e^{-(a+b)}\frac d{\sinh d},
$$

with the quotient read continuously at $d=0$. This retains the whole reflected exterior.

At $a=b$, these two bounds give the actual diagonal expansion

$$
J(a)=\frac{a\Phi(a)^2}{8\pi e^{2a}}\bigl(1+O(a^{-1})\bigr).
$$

Choose the common start so its factor is positive. Dividing the two complete terms by $\sqrt{J(a)J(b)}$ shows that the direct term is

$$
\frac{a+b}{2\sqrt{ab}}\,\operatorname{sech}d\bigl(1+O(A^{-1})\bigr),
$$

and the reflected term has modulus at most $C A^{-1}d/\sinh d$. Since
$0\le(a+b)/(2\sqrt{ab})-1\le d/(2a)$,
$\operatorname{sech}d\le2e^{-d}$ and $d/\sinh d\le C(1+d)e^{-d}$, this proves (W80). Symmetry handles $a>b$. All constants are uniform on the unbounded set of both positions.

### Reuse the exact inverse of the separated Cauchy reference

Order an arbitrary finite node set of minimum gap $0<\delta\le1$, and put $S_{ij}=\operatorname{sech}(a_i-a_j)$. With $x_i=e^{2a_i}$ this is the normalized Cauchy Gram $2\sqrt{x_ix_j}/(x_i+x_j)$. The classical inverse formula gives

$$
(S^{-1})_{ij}=S_{ij}p_i p_j,\qquad
p_i=\prod_{k\ne i}\frac{x_i+x_k}{x_i-x_k}.
$$

The $n$th node on either side is at distance at least $n\delta$, so

$$
|p_i|^2\le\prod_{n\ge1}\coth(n\delta)^4
\le\exp\!\left(\frac{\pi^2}{2\delta}\right).
$$

The last bound uses the decreasing integrable function $\log\coth t$ and its classical integral $\int_0^\infty\log\coth t\,dt=\pi^2/8$. The same ordered row sum satisfies
$\sum_j S_{ij}\le1+4/(e^\delta-1)\le5/\delta$. Applying the standard Hermitian row-sum bound directly to this inverse yields the reference estimate

$$
S\succeq \frac{\delta}{5}\exp\!\left(-\frac{\pi^2}{2\delta}\right)I.
$$

This is a reused Cauchy-matrix estimate inside the actual source comparison, not a new generic positivity criterion. No upper bound on the number or diameter of the sampled nodes enters it.

### Pay the actual error before letting the gap shrink

The function $(1+t)e^{-t}$ decreases on $[0,\infty)$ and has integral $2$. Thus (W80) on the same separated nodes gives

$$
\|[R(a_i,a_j)-S_{ij}]\|_{\rm op}
\le\frac{C}{A}\left[1+2\sum_{n\ge1}(1+n\delta)e^{-n\delta}\right]
\le\frac{5C}{A\delta}.
$$

Consequently $[R(a_i,a_j)]\succeq\tfrac12[S_{ij}]$, and hence has half the displayed reference scalar lower bound, whenever

$$
\boxed{A\delta^2\exp\!\left(-\frac{\pi^2}{2\delta}\right)\ge50C,\quad
0<\delta\le1,\quad A\ge A_0.}
\tag{W81}
$$

Take $\delta=\delta_A=\kappa/\log A$ with fixed $\kappa>\pi^2/2$, and write $\rho_\kappa=\pi^2/(2\kappa)<1$. The left side of (W81) is
$\kappa^2 A^{1-\rho_\kappa}/(\log A)^2$, which tends to infinity. One $A_\kappa$ therefore works for every $A\ge A_\kappa$ and every finite such family. For the original arbitrary complex physical coefficients $c_i$, apply the normalized estimate to $z_i=\sqrt{J(a_i)}c_i$ to get

$$
\boxed{\sum_{i,j}\overline{c_i}L_0(a_i,a_j)c_j
\ge\frac{\kappa}{10\log A}\,A^{-\rho_\kappa}\sum_i J(a_i)|c_i|^2>0\qquad(c\ne0).}
\tag{W82}
$$

All interactions and the complete actual direct/reflected theta integrals are included. The start and constants are independent of total node count, arbitrary upper endpoint and coefficient magnitudes. The new paid parameter is a minimum physical gap tending to zero like $1/\log A$, in contrast with (W61)'s prescribed fixed gap and unspecified dependence of the start on that gap.

At each fixed $A$, (W82) still imposes a positive minimum gap. It does not cover arbitrary dense sampling or arbitrary complex measures on one fixed interval, identify these samples with the actual prime/Robin source, or supply a signed strict Robin upper. The $J(a_i)$ weights are the actual diagonals, not an unweighted physical norm. Full fixed-window all-order positivity remains unproved. The statement is paper mathematics under the owned actual-source identities; no numerical execution, Lean build, new agent or priority claim is involved.

## The complete kernel has no finite upper comparison with the stationary reference

The complete actual kernel also excludes an unrestricted two-sided
$S$-relative error estimate. This application reuses (W27), (W37)--(W38)
and the cited Danciger--Rubinstein-Salzedo Theorem 4; it does not infer
the result from the first correction in (W29).

For positive real positions define

$$
T(a,b)=\frac{\Phi(a)\Phi(b)e^{-a-b}}{8\pi}
 \operatorname{sech}(a-b),\qquad
\mathcal J(a)=\frac{8\pi e^{2a}L_0(a,a)}{\Phi(a)^2}.
$$

The diagonal consequence of (W27) is
$\mathcal J(a)=a-\tfrac12+o(1)\to+\infty$.
For $0<\eta<\pi/4$, the reference has the Hermitian extension

$$
T(z,w)=\frac{\Phi(z)\overline{\Phi(w)}e^{-z-\overline w}}{8\pi}
 \operatorname{sech}(z-\overline w)
 \qquad(z,w\in D_\eta).
$$

It is sesquiholomorphic: $|\Im(z-\overline w)|<2\eta<\pi/2$
avoids every pole of $\operatorname{sech}$. No division by complex
$\Phi$ is used. On distinct positive real nodes, $T$ is strictly
positive definite by the existing Cauchy representation of $S$ and
positive diagonal congruence.

For every nonempty open interval $I\subset(0,\infty)$ and every
finite $B>0$, there are finitely many distinct $a_i\in I$ and a
nonzero real vector $c$ such that

$$
\boxed{\sum_{i,j}c_iL_0(a_i,a_j)c_j
 >B\sum_{i,j}c_iT(a_i,a_j)c_j.}
\tag{W83}
$$

Indeed, otherwise $BT-L_0$ would be positive semidefinite on every
finite sample in $I$. Its common-strip Hermitian extension is supplied
above and by (W38). Apply the cited Theorem 4, using a real subinterval
as a uniqueness set in a relatively compact disk in $D_\eta$, exactly
as in the local transport argument. Positivity would extend to the
whole connected strip. Its large positive real diagonal is instead
$T(a,a)[B-\mathcal J(a)]<0$, a contradiction. The failed real
symmetric finite matrix admits real coefficients, and repeated nodes
can be merged. This uses the complete $L_0$, including its reflected
exterior.

In the existing coordinates $a=A+u$, $M_A=\mathcal P_A/A$, positive
diagonal congruence sends $T$ to $S(u,v)=\operatorname{sech}(u-v)$
and $L_0$ to $\mathcal P_A$. Thus, for every fixed $A>0$ and every
nonempty open offset interval $U$ with $A+U\subset(0,\infty)$,

$$
\boxed{\sup_{\substack{u_1,\ldots,u_n\in U\ \mathrm{distinct},\ n\ge1\\
 c\in\mathbb R^n\setminus\{0\}}}
 \frac{\sum_{i,j}c_iM_A(u_i,u_j)c_j}
 {\sum_{i,j}c_iS(u_i,u_j)c_j}=+\infty.}
\tag{W84}
$$

The denominator is strictly positive. Consequently no finite
$\varepsilon_A$ can bound
$|Q_{M_A-S}(c)|\le\varepsilon_A Q_S(c)$ on all such finite samples,
even when the allowance depends on $A$ and $U$.

This excludes the complete kernel's unrestricted two-sided comparison
with this stationary reference. It supplies no node-count or witness
size bound, no negative direction of $L_0$, and no failure of a
one-sided lower comparison. Other reference metrics, the separately
normalized diagonal-one correlation kernel, and the existing restricted
sign-complexity or minimum-gap estimates are outside this exclusion.
The all-order positive lower bound remains unproved. This is a paper application of existing results,
without a priority claim or Lean certification.


## The odd anchor also excludes a positive stationary lower comparison

There is a separate obstruction to a strictly positive lower comparison
with the same $T$. The complete odd kernel satisfies $L_0(0,0)=0$,
whereas $T(0,0)=\Phi(0)^2/(8\pi)>0$. For every nonempty open
$I\subset(0,\infty)$ and every $b>0$, some finite distinct sample
$a_i\in I$ and nonzero real vector $c$ therefore satisfy

$$
\boxed{\sum_{i,j}c_iL_0(a_i,a_j)c_j
 <b\sum_{i,j}c_iT(a_i,a_j)c_j.}
\tag{W85}
$$

Indeed, otherwise $L_0-bT$ would be positive semidefinite on all finite
samples in $I$. The same common-strip extension and cited analytic
positivity transport used for (W83) would extend this to the origin,
where its diagonal is $-b\Phi(0)^2/(8\pi)<0$. Reality and merging
repeated nodes give the stated real distinct sample. The argument
retains the full reflected exterior.

By the same positive diagonal congruence, for each fixed $A>0$ and
nonempty open $U$ with $A+U\subset(0,\infty)$,

$$
\boxed{\inf_{\substack{u_1,\ldots,u_n\in U\ \mathrm{distinct},\ n\ge1\\
 c\in\mathbb R^n\setminus\{0\}}}
 \frac{\sum_{i,j}c_iM_A(u_i,u_j)c_j}
 {\sum_{i,j}c_iS(u_i,u_j)c_j}\le0.}
\tag{W86}
$$

Thus a positive multiple of this stationary reference cannot supply
the unrestricted all-order lower margin, even on a remote positive
window. The zero lower bound required for actual kernel positivity
is not excluded: (W85)--(W86) give no negative actual direction and
do not decide whether the infimum is zero or negative. The restricted
minimum-gap and sign-complexity estimates remain intact.

This is a paper application of the already cited analytic transport,
without a new general theorem, priority claim or Lean certification.
Actual all-order positivity remains unproved.

## Exponentially growing sign count on one fixed complete theta window

The complete source admits a stronger fixed-window estimate than
(W58): the allowed polynomial-sign degree can grow as $e^{\kappa A}$
for some fixed $\kappa>0$. This is a repository-derived paper estimate
for the same actual odd $L_0$, including the reflected exterior.
It uses classical Taylor remainders, Stieltjes integrals, Hardy moments
and Fourier comparison inside the actual-source proof. These tools
are not proposed as new general results. Growing Laplace truncation
also has classical precedents, for example
[Paris, *On an extension of Watson's lemma due to Ursell*,
arXiv:1505.06905v1](https://arxiv.org/pdf/1505.06905v1), Theorems 2--3.
That selected-order theorem does not supply the uniform-in-order
actual-source expansion needed here; its remainder is paid below.
No literature priority or Lean verification is asserted.

### Keep an exact congruence of the complete source

Define the nonvanishing entire Gaussian leading factor and its
one-term theta correction by

$$
\Phi_{\rm g}(t)=4\pi^2e^{9t/2-\pi e^{2t}},\qquad
c_*=\frac3{2\pi},\qquad
\Phi_1(t)=\Phi_{\rm g}(t)(1-c_*e^{-2t}).
$$

For real $A>0$ put $E=e^{-2A}$ and

$$
D_A^{\rm g}(u)=\sqrt{\frac{8\pi}{A}}
 \frac{e^{A+u}}{\Phi_{\rm g}(A+u)},\qquad
M_A^{\rm g}(u,v)=D_A^{\rm g}(u)L_0(A+u,A+v)D_A^{\rm g}(v).
$$

For real offsets $D_A^{\rm g}>0$. Thus $M_A^{\rm g}$ is an exact
positive diagonal congruence of the complete $L_0$, rather than the
kernel obtained by replacing its source by $\Phi_1$.
Choose one sufficiently small fixed complex offset bidisc within the
neighborhoods of (W46)--(W56). Choose a fixed $0<R<1/2$ whose
$\operatorname{arctanh}$ image lies inside that bidisc, and put

$$
\begin{gathered}
u=\operatorname{arctanh}z,\qquad v=\operatorname{arctanh}w,\qquad
h=R/4,\qquad q=2/R,\qquad \Lambda=(1+4/R)^2,\\
\mathcal K_A^{\rm g}(z,w)=\cosh u\cosh v\,M_A^{\rm g}(u,v),\qquad
H(z,w)=\frac1{1-zw}.
\end{gathered}
$$

Keep precisely the real finite signed measures of (W55):
$\epsilon p\nu\ge0$, where $p$ is monic of degree $m$ with all
roots in $[-h,h]$ and $\epsilon\in\{-1,1\}$. Repeated roots and
atoms at roots are allowed. With $a_j=\int z^j\,d\nu(z)$, reuse

$$
Q_H(\nu)=\sum_{j\ge0}a_j^2,\qquad
\sum_{j\ge0}q^{2j}a_j^2\le9\Lambda^mQ_H(\nu).
$$

For a physical measure on the corresponding window, the exact
transport is

$$
d\nu(z)=\frac{d\mu(A+u)}{\cosh u\,D_A^{\rm g}(u)},\qquad
z=\tanh u,\qquad
Q_{L_0}(\mu)=Q_{\mathcal K_A^{\rm g}}(\nu).
$$

The positive weight and increasing coordinate preserve sign changes.
All subsequent allowances concern this same transported measure.

### Pay a complete expansion uniformly in its truncation order

There are fixed $C,c,A_0>0$ and compatible real-symmetric coefficient
kernels $B_{k,A}$, independent of the truncation order $N$, such that
for every integer $N\ge3$ and $A\ge A_0$, on the fixed complex bidisc,

$$
\boxed{
\begin{aligned}
M_A^{\rm g}
 &=S+\frac{C_{\rm core}}A
   +\sum_{1\le k<N}E^k B_{k,A}+R_{N,A},\\
\sup|R_{N,A}|
 &\le C^N N!E^N+C e^{-c e^A},\\
S(u,v)&=\operatorname{sech}(u-v),\\
C_{\rm core}(u,v)
 &=\frac{u+v}{2}S(u,v)-\frac{u-v}{2\sinh(u-v)}.
\end{aligned}}
\tag{W87}
$$

The removable values are included. In particular the remainder pays
for $N$ growing with $A$; no fixed-$N$ asymptotic is extrapolated.

First compare the full source with $\Phi_1$ inside the exact
integrals. In the reflected integral, use evenness of the complete
$\Phi$ first to obtain the product $\Phi(x+y)\Phi(x-y)$, where
$a=A+u$, $b=A+v$, $x=(a+b)/2$, $d=(a-b)/2$.
Only then compare it with the symmetric model
$\Phi_1(x+y)\Phi_1(x-y)$. Since $\Phi_1$ is not even, this is
not the raw source substitution in every occurrence of $K_0$.

On the reflected contour $y=\sqrt{d^2+Es}$ from (W46),
$|\Im y|\le|\Im d|$. When $\Re y\le A/2$, both arguments lie
in the right tail and the relative theta-series error is
$O(e^{-c e^A})$. The whole-half-line Gaussian majorant already paid
in (W46) pays its normalized integral. When $\Re y>A/2$, the
$x+y$ factor has the upper tail $e^{-c e^{3A}}$, which beats the
normalizing cost $e^{C e^{2A}}$. The other complete-$\Phi$ and
$\Phi_1$ factors are bounded on the chosen narrow strip. Integration
of that tail therefore gives the same stated error. The direct
integral has both arguments in the right tail throughout and is paid
by its corresponding majorant. This proves a full-to-model normalized
error at most $C e^{-c e^A}$ on the fixed bidisc. In particular the
region $\Re(x-y)<0$ remains included.

The model integrals make the remaining factorial allowance explicit.
Set

$$
\begin{gathered}
Q=2\pi e^{a+b},\qquad c_0=\cosh(a-b),\qquad Y=Qc_0,\\
r_a=c_*e^{-2a},\qquad r_b=c_*e^{-2b},\\
\Psi(s)=\frac{\operatorname{arcosh}s}{\sqrt{s^2-1}}
 =\int_0^\infty\frac{dt}{s+\cosh t},\qquad \Psi(1)=1.
\end{gathered}
$$

The branch of $\Psi$ is analytic for $\Re s>0$. Direct substitutions
in the symmetric model give the complete normalized terms

$$
\boxed{
\begin{aligned}
\mathcal P_{{\rm dir},1}^{\rm g}
 &=Q\int_1^\infty
 \left(x+\tfrac12\log\tau\right)\tau^{7/2}e^{-Y(\tau-1)}
 (1-r_a/\tau)(1-r_b/\tau)\,d\tau,\\
\mathcal P_{{\rm ref},1}^{\rm g}
 &=\frac Q2\int_0^\infty e^{-Qs}\Psi(c_0+s)
 \left[1-r_a-r_b-2c_*e^{-(a+b)}s
       +c_*^2e^{-2(a+b)}\right]ds.
\end{aligned}}
\tag{W88}
$$

Here $(\mathcal P_{{\rm dir},1}^{\rm g}
-\mathcal P_{{\rm ref},1}^{\rm g})/A$ is the model for
$M_A^{\rm g}$. The reflected substitution is
$s=\cosh(2y)-\cosh(2d)$. For complex offsets,
$\Re Q,\Re Y\ge c e^{2A}$ on a small enough fixed bidisc.
The displayed integrals are holomorphic there. Their equality on real
offsets and the identity-theorem argument of (W38), (W46) identify
the continuation. The actual-source comparison was paid separately
and is not inferred from these model formulas.

For the direct integral, expand the three amplitudes
$(x+\tfrac12\log\tau)\tau^{7/2-j}$, $j=0,1,2$, at $\tau=1$.
Their coefficients of order $\ell$ are bounded by
$C^\ell(|x|+1)$. Their Taylor remainders on $\tau\ge1$ are
bounded by
$C^N(\tau-1)^N(1+\tau)^5(|x|+1)$, using the integral Taylor
formula for the powers and logarithm. Integration against
$e^{-\Re Y(\tau-1)}$, with the leading $Q$ and division by $A$,
gives $C^N N!E^N$, for every $N$. The finitely many extra polynomial
powers and index shifts are absorbed by increasing $C$.

For the reflected amplitude the exact Stieltjes remainder is

$$
\begin{aligned}
\Psi(c_0+s)
 &=\sum_{j<N}(-s)^jh_j(c_0)
   +(-s)^N\int_0^\infty
    \frac{dt}{(c_0+\cosh t)^N(c_0+s+\cosh t)},\\
h_j(c_0)&=\int_0^\infty(c_0+\cosh t)^{-j-1}\,dt.
\end{aligned}
$$

Since $\Re c_0$ is bounded below positively, the remainder is
bounded by $C^N s^N$. Its Laplace integral costs $C^N N!E^N$.
The explicit prefactors in (W88) shift indices by at most two; their
fixed extra factorial factors are also absorbed into $C^N N!$.
Collecting equal powers of $E$ defines the same $B_{k,A}$ for every
$N$. The leading direct and reflected terms are respectively
$xS$ and $\Psi(c_0)/2=(a-b)/(2\sinh(a-b))$. Together with the
full-source payment, this proves (W87).

### Pay every retained coefficient polynomially in the same sign degree

For some sufficiently large fixed absolute exponent $P$ and fixed
$C_1$, the coefficients just constructed satisfy

$$
\boxed{
\left|Q_{\cosh u\cosh v\,B_{k,A}}(\nu)\right|
 \le[C_1(m+k+1)]^{P(k+1)}Q_H(\nu)
 \qquad(k\ge1,\ A\ge A_0).}
\tag{W89}
$$

Only existence of a fixed $P$ is used; no numerical value is claimed.
A fixed-radius Cauchy bound alone would lose the polynomial dependence
on $m$ and is not the coefficient estimate used here.

The reused moment-radius bound first gives

$$
\sum_{n\ge\ell}a_n^2
 \le\min(1,9\Lambda^m q^{-2\ell})Q_H(\nu),\qquad
\sum_{n\ge0}(n+1)^j a_n^2
 \le[C(m+j+1)]^jQ_H(\nu)\quad(j\ge1).
$$

Indeed, split the exponential tail at an index proportional to $m+1$
and sum its polynomially weighted remainder. For the moment shift
$B(a)_n=a_{n+1}$ and $f_r(z)=e^{-r\operatorname{arctanh}z}$,
$r\ge0$, Cauchy on the circle of radius $1-1/(j+r+2)$ bounds the
$j$th coefficient of $f_r$ by $[C(j+r+2)]^{r/2}$.
Summing against
$\|B^j a\|_2\le\min(1,3\Lambda^{m/2}q^{-j})\|a\|_2$,
again splitting at an index proportional to $m+1$, yields

$$
\|f_r(B)a\|_2\le[C(m+r+1)]^{r/2+2}\|a\|_2.
$$

Weighted versions require no independently extremal moment sequence:
$f_r(z)>0$ on the actual support, so $f_r\nu$ has the same
separator $p$. Apply the preceding weighted-moment bound directly to
that measure after paying its unweighted norm. Likewise
$(1-z)^\ell>0$ and its shift operator has norm at most $2^\ell$.
Multiplication by $\operatorname{arctanh}z$ costs the
$C\log(m+2)$ norm already paid in (W57). The resulting measure has
separator $zp$ of degree $m+1$, since
$z\operatorname{arctanh}z\ge0$; its weighted moments are paid by
the same argument.

Every direct coefficient reduces to the exact identity

$$
\cosh u\cosh v\,e^{-\ell(u+v)}
 \operatorname{sech}^{\ell+1}(u-v)
 =\frac{(1-z)^\ell(1-w)^\ell}{(1-zw)^{\ell+1}}.
$$

Its form is the sum of $\binom{n+\ell}{\ell}$ times squares of
finite moment differences. The preceding weighted bounds pay these
terms, the extra $e^{-2u}$ or $e^{-2v}$ prefactors and the affine
$x$ term. Scalar Taylor coefficients cost at most $C^\ell\ell!$.

For the reflected coefficients use the stationary factors
$h_j(\cosh t)$, $t=u-v$, $j\le k$. Put $b_0=3\pi/4$.
The elementary hyperbolic-cosine factorization gives

$$
|\cosh(t+ib_0)+\cosh s|
 \ge\cos^2(b_0/2)(\cosh t+\cosh s).
$$

The horizontal $L^1$ norm of $h_j(\cosh(t+ib_0))$ is therefore
at most $C^{j+1}$. A Fourier contour shift, with convention
$\widehat f(\xi)=\int f(t)e^{-i\xi t}dt$, gives
$|\widehat{h_j\circ\cosh}(\xi)|
\le C^{j+1}e^{-b_0|\xi|}$.
The classical transform
$\widehat{\operatorname{sech}}(\xi)
=\pi/\cosh(\pi\xi/2)$ then bounds its stationary bilinear form
by $C^{j+1}$ times the two $S$ norms. The remaining multipliers
$e^{-ru-sv}$ have $r,s\le k+2$ and are paid above.
The factors $j!$, $(j+1)!$ and the finitely specified prefactor
cases are absorbed in powers of $m+k+1$. These estimates prove
(W89) with one fixed $P$, without an exponential-in-$m$ coefficient
cost or a combination of independently attainable profiles.

### Spend the full allowance at a growing truncation order

Reuse the first-core estimate of (W57), apply (W89) to the retained
coefficients and apply (W55)'s Cauchy/moment allowance to (W87)'s
remainder. The complete actual estimate is

$$
\boxed{
\begin{aligned}
\frac{|Q_{\mathcal K_A^{\rm g}-H}(\nu)|}{Q_H(\nu)}
\le{}&\frac{C_3\log(m+2)+1}{A}\\
 &+\sum_{1\le k<N}e^{-2Ak}[C_1(m+k+1)]^{P(k+1)}\\
 &+C_2\Lambda^m
       \left[C^NN!e^{-2AN}+e^{-c e^A}\right].
\end{aligned}}
\tag{W90}
$$

This holds for nonzero $\nu$ under the same sign contract, with
constants independent of $m,N,A$. No favorable sign is assigned to
either the reflected error or the full-theta correction.

Choose fixed

$$
0<\kappa<\min\left\{\frac14,\frac1{8P},
                         \frac1{16(C_3+1)}\right\},\qquad
N=\left\lceil D\left(1+\frac{m+1}{A}\right)\right\rceil,
$$

where $D$ is a fixed sufficiently large constant depending on
$\Lambda$, increased to make $N\ge3$. For $m\le e^{\kappa A}$,
$\log N\le\kappa A+O(1)$ and
$\log(C^NN!)\le N(\kappa A+O(1))$.
Consequently the factorial remainder after multiplication by
$\Lambda^m$ is at most $e^{-c_1A-c_1m}$, on increasing $D$.
The full-theta remainder is at most $e^{-c e^A/2}$ since
$\kappa<1$. For $k<N$ one has $m+k+1\le C_D(m+1)$, so each
middle summand in (W90) is at most $e^{-Ak}$ for one common
sufficiently large start. The first allowance is at most
$C_3\kappa+o(1)$. Thus some common $A_1$ gives

$$
\boxed{Q_{\mathcal K_A^{\rm g}}(\nu)\ge\tfrac12Q_H(\nu)>0
\quad\left(A\ge A_1,\quad
0\le m\le\lfloor e^{\kappa A}\rfloor,\quad \nu\ne0\right).}
\tag{W91}
$$

Strictness uses the existing compact-moment uniqueness argument.
Through the exact positive transport this is an actual $L_0$
estimate on the one fixed physical window
$[A-\operatorname{arctanh}h,A+\operatorname{arctanh}h]$.
For arbitrary complex coefficients on at most
$\lfloor e^{\kappa A}\rfloor+1$ distinct sites there, apply the real
estimate separately to the real and imaginary coefficient measures;
each has at most one fewer sign change than its number of sites.
Reality and symmetry make the two forms add. No internal node-gap
restriction is imposed. The metric is the transported Hardy form,
not the unweighted physical coefficient norm.

The estimate strengthens (W58)'s linear sign range on a fixed small
window. It does not replace (W77)'s arbitrary-width contract.
At each fixed $A$ the allowed order remains finite, consistently with
(W83)--(W86). No unrestricted fixed-window all-order positivity,
arbitrary-width exponential range, numerical start, identification
with the original prime/Robin source, uniform strict Robin bound or
RH proof is supplied.

## A compact core couples to an exponentially complex remote profile

The exponential sign range in (W91) needs a stronger compact coupling
than (W66), whose factor $\Lambda^{m/2}$ grows too fast in that range.
The following actual mixed-source estimate replaces that factor by
$\sqrt{m+1}$. It retains a rank-one leading pairing and a remainder
uniform in the permitted cancellations. This is a repository-derived
paper application of the existing theta identities, Taylor/Laplace
remainder method and moment bounds, without a literature-priority or
Lean-verification claim.

Fix $U>0$ and the small window and Gaussian-leading transport of
(W87)--(W91). For a remote measure $\lambda$ supported in
$[B-w,B+w]$, where $w=\operatorname{arctanh}h$, put

$$
\begin{gathered}
v=\operatorname{arctanh}z,\qquad
 d_B^{\rm g}(z)=\cosh v\,D_B^{\rm g}(v),\qquad
 d\nu(z)=\frac{d\lambda(B+v)}{d_B^{\rm g}(z)},\\
 a_n=\int z^n\,d\nu(z),\qquad
 Q=Q_H(\nu)=\sum_{n\ge0}|a_n|^2,\qquad
 \ell(\nu)=\int\frac{d\nu(z)}{1+z}.
\end{gathered}
$$

For real $\nu$, require $\epsilon p\nu\ge0$ with $p$ monic of
 degree $m$, all roots in $[-h,h]$, and $\epsilon\in\{-1,1\}$.
Repeated roots and root atoms are allowed. A complex $\nu$ may instead
satisfy this condition separately on its real and imaginary parts,
each with degree at most $m$. In that case $Q$ is the sum of their
 two Hardy forms.

For any finite complex measure $\mu$ on $[0,U]$, retain
$\mathcal M(\mu)=\int\sqrt{J(a)}\,d|\mu|(a)$ from (W51), and set

$$
\mathcal C(\mu)=\int a\Phi(a)\,d\overline\mu(a),\qquad
B_{L_0}(\mu,\lambda)
 =\iint L_0(a,b)\,d\overline\mu(a)d\lambda(b).
$$

There are fixed $\kappa>0$, $B_U,C_U>0$, with $\kappa$ no larger
than the local rate in (W91), such that for every $B\ge B_U$ and
$0\le m\le\lfloor e^{\kappa B}\rfloor$,

$$
\boxed{
\begin{aligned}
\left|B_{L_0}(\mu,\lambda)
 -\frac{e^{-B}}{\sqrt{2\pi B}}
    \mathcal C(\mu)\ell(\nu)\right|
 &\le C_U\frac{e^{-2B}}{\sqrt B}\mathcal M(\mu)\sqrt Q,\\
|B_{L_0}(\mu,\lambda)|
 &\le C_Ue^{-B}\sqrt{\frac{m+1}{B}}
              \mathcal M(\mu)\sqrt Q.
\end{aligned}}
\tag{W92}
$$

The constants do not depend on the measures, roots, density, sample
count or allowed degree. The compact core has no sign restriction.
Its atom at zero contributes nothing. The compact size is fixed; no
uniformity as $U\to\infty$ is asserted.

### Keep the compact source complete in the actual Laplace integral

Reuse the whole forward identity of (W50), (W62), (W65), with
$b=B+v$ and $B>U+1$:

$$
L_0(a,b)=\frac14\int_0^\infty
 [(a+b+2t)\Phi(a+t)-(b-a+2t)\Phi(a-t)]\Phi(b+t)\,dt.
$$

Its complex continuation and domination were already paid there.
In particular the part with $t-a<0$ remains present.
Put $s=e^{2t}-1$ and $t(s)=\tfrac12\log(1+s)$. Define

$$
\begin{aligned}
F_a(s)&=(1+s)^{5/4}
 \frac{\Phi(a+t(s))-\Phi(a-t(s))}{a},\\
G_a(s)&=(1+s)^{5/4}\left[
 \Phi(a+t(s))+\Phi(a-t(s))
 +\log(1+s)\frac{\Phi(a+t(s))-\Phi(a-t(s))}{a}\right].
\end{aligned}
$$

Evenness of the complete $\Phi$ removes the quotients at $a=0$.
For real $a\in[0,U]$, these functions and their quotients by $1+s$
are analytic on one fixed complex $s$-disc, uniformly in $a$, and
$F_a(0)=0$, $G_a(0)=2\Phi(a)$.
Indeed choose the disc small enough that $t(s)$ stays strictly inside
 the source strip. On a fixed complex neighborhood of the compact
$a$ interval the source is bounded, and the odd difference divided by
$a$ is removable. Cauchy therefore bounds each Taylor coefficient of
 the four amplitudes by $C_U^{k+1}$.

For real $s\ge0$, the full source and its first derivative are bounded
on the real axis. Evenness also gives
$|[\Phi(a+t)-\Phi(a-t)]/a|\le2\|\Phi'\|_\infty$.
Consequently the four amplitudes have absolute value at most
$C_U(1+s)^4$. Their remainder after $N$ Taylor terms is at most
$C_U^{N+1}s^N(1+s)^4$, for every $N\ge1$ and every $s\ge0$.
On a smaller disc this is the Cauchy remainder. Outside its positive
radius, the polynomial growth and the coefficient bound pay the raw
amplitude and the Taylor polynomial separately, absorbing the finite
geometric sum in $C_U^{N+1}$. This is uniform in $N$.

Only the high source is approximated. Its actual theta series gives

$$
\frac{\Phi(b+t)}{\Phi_{\rm g}(b)}
 =(1+s)^{9/4}e^{-\pi e^{2b}s}
 \left[1-\frac{c_*e^{-2b}}{1+s}+\Delta_b(s)\right],\qquad
|\Delta_b(s)|\le C e^{-c e^{2B}(1+s)}.
$$

These bounds hold on the same fixed small complex offset disc, where
$\Re(\pi e^{2b})\ge c e^{2B}$. The compact factors remain the
complete $\Phi$. Thus the model with only the high theta factor
replaced has the exact formula

$$
\boxed{\frac{L_1(a,b)}{\Phi_{\rm g}(b)}
 =\frac a8\int_0^\infty e^{-\pi e^{2b}s}
 [bF_a(s)+G_a(s)]
 \left[1-\frac{c_*e^{-2b}}{1+s}\right]ds.}
\tag{W93}
$$

Integration of the displayed $\Delta_b$ bounds the complete-to-model
error, after the exact transport, by
$C_Ua e^{-B}(B+1)e^{-c e^{2B}}/\sqrt B$ on the fixed Hardy disc.
This pays the whole half-line and its reflected part; no positivity of
$L_1$ is assumed.

Integrate the Taylor terms using
$\int_0^\infty s^k e^{-Qs}ds=k!Q^{-k-1}$ for $\Re Q>0$.
For every $N\ge3$, the resulting actual expansion is

$$
\boxed{
\begin{aligned}
\frac{d_B^{\rm g}(z)L_0(a,B+v)}a
 =\frac{e^{-B}}{\sqrt B}\bigg[
 &\frac{\Phi(a)}{\sqrt{2\pi}}g_0(z)\\
 &+\sum_{1\le k<N}e^{-2kB}
     [\alpha_k(a)(B+v)+\beta_k(a)]g_k(z)
     +R_N(a,z)\bigg],\\
g_k(z)&=\cosh v\,e^{-(2k+1)v}
       =\frac{(1-z)^k}{(1+z)^{k+1}},\\
|\alpha_k(a)|+|\beta_k(a)|&\le C_U^{k+1}k!,\\
\sup_{\substack{a\in[0,U]\\|z|\le R}}|R_N(a,z)|
 &\le C_U(B+1)
       [C_U^NN!e^{-2BN}+e^{-c e^{2B}}].
\end{aligned}}
\tag{W94}
$$

At $a=0$ the quotient is interpreted removably only in this estimate;
 the original kernel still vanishes. The coefficients are independent
of $N$. The high prefactor shifts an index by at most one, giving the
same $g_k$ and an absorbed $(k-1)!$. In the remainder the fixed
polynomial growth introduces $(N+j)!$, $j\le4$, absorbed by
$C_U^NN!$. The leading term follows from $G_a(0)=2\Phi(a)$:
$L_1/\Phi_{\rm g}(b)$ starts at
$a\Phi(a)e^{-2b}/(4\pi)$, yielding exactly the constant in (W92).

### Pay polynomial degree costs before choosing the growing order

Reuse (W55)'s moment-radius comparison and its shift-tail consequence

$$
\sum_{n\ge0}q^{2n}|a_n|^2\le9\Lambda^mQ,\qquad
\|\mathsf T^\ell a\|_2
 \le\min(1,3\Lambda^{m/2}q^{-\ell})\|a\|_2.
$$

Here $\mathsf T(a)_n=a_{n+1}$ is the moment shift. Splitting $\sum(-1)^na_n$ at an index proportional to
$m+1$, Cauchy--Schwarz pays its first part and the exponential tail
pays the rest. Therefore

$$
|\ell(\nu)|\le C\sqrt{m+1}\sqrt Q.
$$

For $k\ge1$, the $n$th Taylor coefficient of $g_k$ has magnitude at
most $2^k\binom{n+k}{k}$. Sum against the same shift-tail bound,
splitting at $L=\lceil C(m+k+1)\rceil$. The first $L$ terms cost
at most $[C(m+k+1)]^{k+1}$. For $n=L+t$ the bound
$(L+t+k)^k\le(L+k)^ke^t$ and $q>4$ pay the remaining sum.
It follows that

$$
\|g_k(\mathsf T)a\|_2\le[C(m+k+1)]^{k+1}\|a\|_2.
$$

Since $g_k>0$ on the real support, the measure $g_k\nu$ retains
 the same separator. Apply the already paid logarithmic
$\operatorname{arctanh}$ multiplier bound from (W57) to that
measure. Together with the coefficient factorials in (W94), this gives,
for some fixed sufficiently large $P$,

$$
\left|\int[\alpha_k(a)(B+v)+\beta_k(a)]g_k(z)\,d\nu(z)\right|
 \le C_U(B+1)[C_U(m+k+1)]^{P(k+1)}\sqrt Q.
$$

The same measure supplies all these bounds. For the remainder use the
linear Cauchy allowance already paid in (W63), obtaining

$$
\left|\int R_N(a,z)\,d\nu(z)\right|
 \le C_U(B+1)\Lambda^{m/2}
       [C_U^NN!e^{-2BN}+e^{-c e^{2B}}]\sqrt Q.
$$

Choose fixed $0<\kappa<\min(\kappa_{\rm W91},1/4,1/(8P))$ and
$N=\lceil D(1+(m+1)/B)\rceil\ge3$, with fixed sufficiently large
$D$. For $m\le e^{\kappa B}$ one has
$\log N\le\kappa B+O(1)$ and $m+k+1\le C_D(m+1)$ for $k<N$.
The retained $k\ge1$ terms have total integral at most
$C_Ue^{-B}\sqrt Q$, absorbing $B+1$ in the unused exponential
rate. The factorial remainder has the same bound, after increasing
$D$ and then the common start, since
$\log(C_U^NN!)\le N(\kappa B+O_U(1))$ absorbs
$\Lambda^{m/2}$. The full-theta error is smaller because
$\kappa<2$. These choices are uniform over every allowed measure
and every $a\in[0,U]$.

Thus (W94), after integration in $\nu$, has remainder at most
$C_Ua e^{-2B}\sqrt{Q/B}$ in the original transported kernel.
From (W49), both $a/\sqrt{J(a)}$ and
$a\Phi(a)/\sqrt{J(a)}$ are bounded for $0<a\le U$.
Integrating against $d\overline\mu(a)$ proves (W92), including
 the compact origin. For complex remote measures, split into the two
real separator classes and absorb the fixed constant; the leading
pairing remains exactly the displayed complex one.

### Spend the same remote credit on one full attachment

For the same $\lambda$, (W91) gives $Q_{L_0}(\lambda)\ge Q/2$.
Apply Young's inequality to the full cross term in (W92), keeping one
quarter of that $Q$ as credit. The actual total form satisfies

$$
\boxed{
\begin{aligned}
Q_{L_0}(\mu+\lambda)
 &\ge Q_{L_0}(\mu)+\tfrac14Q
       -C_U\frac{(m+1)e^{-2B}}B\mathcal M(\mu)^2,\\
\mathcal C(\mu)=0\quad\Longrightarrow\quad
Q_{L_0}(\mu+\lambda)
 &\ge Q_{L_0}(\mu)+\tfrac14Q
       -C_U\frac{e^{-4B}}B\mathcal M(\mu)^2.
\end{aligned}}
\tag{W95}
$$

The first defect is at most $C_Ue^{-(2-\kappa)B}/B$ times the
compact size. The second uses cancellation of the actual compact
moment $a\Phi(a)$ and remains uniform over the permitted exponential
sign range.

This pays one compact-to-remote attachment of an arbitrarily dense
profile with exponentially growing sign degree. Joint credit for
several such remote profiles would require their mutual interactions
to be paid separately; it is not inferred from the local credits.
Neither a sign for $Q_{L_0}(\mu)$ nor a comparison of
$\mathcal M(\mu)^2$ to a nearly null compact form is supplied.
At fixed $B$ the allowed degree is finite. Fixed-window all-order
positivity and the original signed prime/Robin estimate remain unproved.
