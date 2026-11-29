---
bibkey: romik2021orthogonalpolynomialclustermodelwithout
authors: trureturing research synthesis
year: 2026
title: "A polynomial cluster model without a prescribed source-root spacing"
doi: null
url: https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Analytic/romik2021orthogonal.md#a-polynomial-cluster-model-without-a-prescribed-source-root-spacing
claim: "Repository applications beginning with a polynomial cluster model without a prescribed source-root spacing. Each result uses the hypotheses stated in its section."
strata_touched: []
license: Apache-2.0
triage: anchor
---

# Research notes

The [source note](../Analytic/romik2021orthogonal.md) carries the bibliography and statement of scope. The [earlier version](https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Analytic/romik2021orthogonal.md#a-polynomial-cluster-model-without-a-prescribed-source-root-spacing) records these sections in their original setting.

## A polynomial cluster model without a prescribed source-root spacing

The fixed-cluster conditions (LC27) use a pure-multiplicity Hermite
model. For a cluster of close distinct real zeros, a finite polynomial
model has a reusable separation supplier: Katkova, Shapiro and
Vishnyakova, [*Multiplier sequences and logarithmic mesh*,
arXiv:1010.6052v1](https://arxiv.org/abs/1010.6052v1), Theorem 6,
printed p.3; the published DOI is
[10.1016/j.crma.2010.11.031](https://doi.org/10.1016/j.crma.2010.11.031).
Their theorem bounds the logarithmic mesh of a Schur--Szego product
below by the larger input mesh. It permits repeated input roots.
Reuse that theorem and the existing finite Laguerre and adjacent-row
identities, without another general multiplier or root-repulsion proof.
The bounds below are ordinary model applications, without Lean or
originality certification. They do not yet estimate the original
source's growing real-cluster error.

### The finite Jensen model acquires its own separation

For a polynomial $q(t)=\sum q_kt^k$ define
$\mathscr T_nq(t)=\sum_{k=0}^n(n)_{\underline k}n^{-k}q_kt^k$.
Let $Q(t)=\prod_{j=1}^r(t-\tau_j)$, where $2\le r\le n$ and
$\tau_j\ge\tau_{\min}>0$; repetitions are allowed. Put
$H=\mathscr T_nQ$ and $V=\mathscr T_nQ'$.
The diagonal symbol in degree $r$ is

$$
B_{r,m}(u)=\sum_{k=0}^r\binom rk\frac{(m)_{\underline k}}{m^k}u^k
=r!(u/m)^rL_r^{(m-r)}(-m/u),\qquad m\ge r.
\tag{LC199}
$$

This is exactly [DLMF (18.5.12)](https://dlmf.nist.gov/18.5.E12)
in the stated parameters, with its polynomial continuation at $u=0$.
The Laguerre polynomial has positive simple roots
$\ell_1<\cdots<\ell_r$, because $m-r\ge0$; reuse the classical
orthogonal-polynomial zero theorem in
[DLMF section 18.2(vi)](https://dlmf.nist.gov/18.2#vi).
Thus $B_{r,m}$ has simple negative roots $-m/\ell_j$ and mesh
$\zeta_{r,m}=\min_{j<r}\ell_{j+1}/\ell_j>1$.

The Schur--Szego product of $Q(-u)$ and $B_{r,n}(u)$ is exactly
$H(-u)$ in the binomial coefficient convention. Both inputs have only
negative roots. Theorem 6 therefore gives
$\operatorname{lmesh}(H)\ge\zeta_{r,n}>1$.
In particular $H$ has positive simple roots, even if some or all
$\tau_j$ coincide. This is a consequence of the published theorem,
not a source-root spacing hypothesis. No large-$n$, fixed-$r$ limit
has been used. The same observation applies with ambient degree $n+1$.

### An explicit joint model margin

Use only the polynomial identity accompanying Dumas's Theorem 2.3
in the cited [adjacent-row supplier](https://doi.org/10.5281/zenodo.22897068).
Its finite coefficient identities remain valid when the coefficients
above index $r$ vanish; its positive-sequence equivalence is not applied
to that zero tail. Set

$$
\begin{aligned}
P(x)&=\sum_{k=0}^r(n)_{\underline k}(-1)^kq_kx^k,\\
Q_1(x)&=\sum_{k=0}^{r-1}(n)_{\underline k}(k+1)(-1)^{k+1}q_{k+1}x^k,\\
R(x)&=\sum_{k=0}^r(n+1)_{\underline k}(-1)^kq_kx^k.
\end{aligned}
$$

Here $q_k$ are the coefficients of the monic $Q$, not coefficients
of a changed original source. One has $R=P+xQ_1$,
$R'=(n+1)Q_1$, $P(-t/n)=H(t)$ and $Q_1(-t/n)=-V(t)$.
The reused Wronskian identity is
$W[P,Q_1]=[n(R')^2-(n+1)RR'']/(n+1)^2$.
The polynomial $R$ has $r$ simple negative roots. For its minimum
root magnitude reuse another already cited result:
Arizmendi, Fujie, Perales and Ueda,
[*S-transform in finite free probability*, arXiv:2408.09337v2](https://arxiv.org/html/2408.09337v2),
Introduction following (1.2), recalls the classical bound
$\max\operatorname{root}(p\boxtimes_rk)\le
(\max\operatorname{root}p)(\max\operatorname{root}k)$
for polynomials with nonnegative roots. Put
$p(y)=y^rQ(1/y)/Q(0)$ and
$k(y)=(-1)^rr!L_r^{(n+1-r)}(y)$.
Their normalized elementary coefficients are respectively those of
the reciprocal source-cluster roots and $(n+1)_{\underline j}$.
Coefficient matching in (1.1)--(1.2) gives exactly
$y^rR(-1/y)/R(0)=p\boxtimes_rk$.
If $\ell_{r,n+1}$ is the largest root of that Laguerre polynomial,
the cited product bound therefore gives
$|r_j|\ge\tau_{\min}/\ell_{r,n+1}$ for every root of $R$.
Consequently its absolute root gaps are at least

$$
\begin{aligned}
\delta_{r,n}&=(\zeta_{r,n+1}-1)\frac{\tau_{\min}}{\ell_{r,n+1}},\\
f_r&=\lfloor(r-1)/2\rfloor!\,\lceil(r-1)/2\rceil!,\\
\mu_{r,n}&=\frac{n+1-r}{n(n+1)^2}
             ((n+1)_{\underline r})^2
             (\delta_{r,n}/2)^{2r-2}f_r^2>0.
\end{aligned}
\tag{LC200}
$$

For real $x$ away from the roots of $R$, the same real-root expansion
used in the supplier gives
$W[P,Q_1]=R^2[(n+1)\sum_j(x-r_j)^{-2}
-(\sum_j(x-r_j)^{-1})^2]/(n+1)^2$.
Cauchy--Schwarz bounds this below by
$(n+1-r)/(n+1)^2\sum_j(R/(x-r_j))^2$.
Choose a nearest root $r_j$. For $k\ne j$,
$|x-r_k|\ge|r_j-r_k|/2\ge|j-k|\delta_{r,n}/2$.
Since the absolute leading coefficient of $R$ is
$(n+1)_{\underline r}$, that single summand supplies the square
in (LC200), with $(j-1)!(r-j)!\ge f_r$.
Polynomial continuity covers the root points as well.
The exact parameter map then gives the global real-variable model bound

$$
H'(t)V(t)-H(t)V'(t)\ge\mu_{r,n}\qquad(t\in\mathbb R).
\tag{LC201}
$$

The Laguerre root sum is $r(n+1)$, so
$\ell_{r,n+1}\le r(n+1)$. Compared with using only $R$'s own
reciprocal-root sum, the model margin is improved by the explicit
factor $[r(n+1)/\ell_{r,n+1}]^{2r-2}$.
Every dependence on $r,n$ and the Laguerre mesh remains in (LC200).
In particular a positive margin for each finite model is not an
$r$-uniform constant or a bound on the actual source's errors.

### Keep the source factor's drift in the model

For real $a_*\ne0$, $b$ and center $\tau$, consider the auxiliary
entire function $f_*(z)=a_*e^{b(z-\tau)}Q(z)$.
Finite coefficient extraction, with the same ambient $n$, gives exactly

$$
\begin{aligned}
d(t)&=1+bt/n,\quad y(t)=t/d(t),\quad E(t)=a_*e^{-b\tau}d(t)^n,\\
M(t)&=\mathscr T_nf_*(t)=E(t)H(y(t)),\\
U(t)&=\mathscr T_nf_*'(t)=E(t)\{V(y(t))+bH(y(t))\},\\
M'(t)U(t)-M(t)U'(t)
&=a_*^2e^{-2b\tau}d(t)^{2n-2}
   \{H'(y(t))V(y(t))-H(y(t))V'(y(t))\}.
\end{aligned}
\tag{LC202}
$$

These are the ordinary exponential tilt and its transported derivative;
the extra $bH$ term is retained. On a prescribed compact interval $I$
where $d(t)>0$, define
$\mu_*(I)=a_*^2e^{-2b\tau}\min_{t\in I}d(t)^{2n-2}\mu_{r,n}>0$.
Equation (LC201) then supplies the same lower bound for the model
Wronskian on all of $I$. The pole of the displayed fractional coordinate
is excluded explicitly; the extracted polynomials themselves still
have their polynomial continuation there.

In a selected real source cluster with $F=AQ$ and $A$ zero-free near
$\tau$, one can choose $a_*=A(\tau)$ and $b=A'(\tau)/A(\tau)$.
Reality makes these real and $a_*\ne0$. This does not assume that $A$
is constant or that the source has only real zeros elsewhere. The
auxiliary $f_*$ is a comparison function; $F$, $\mathcal J_n$,
$\mathcal G_n$ and coefficient shift zero remain unchanged.

### The unpaid part is now a four-response source budget

On the same independently prescribed $I$, write

$$
\begin{aligned}
e_0&=\|\mathcal J_n-M\|_I,&
e_1&=\|\mathcal J_n'-M'\|_I,\\
v_0&=\|\mathcal G_n-U\|_I,&
v_1&=\|\mathcal G_n'-U'\|_I,
\end{aligned}
$$

where $\|\cdot\|_I$ is the uniform norm. Set
$S_0=\|M\|_I$, $S_1=\|M'\|_I$, $T_0=\|U\|_I$, $T_1=\|U'\|_I$.
Expanding the two products at the same argument gives the sufficient
joint condition

$$
e_1T_0+S_1v_0+e_1v_0+e_0T_1+S_0v_1+e_0v_1
<\mu_*(I).
\tag{LC203}
$$

Under (LC203), $\mathcal J_n'\mathcal G_n-
\mathcal J_n\mathcal G_n'>0$ on $I$. At every actual
$\mathcal J_n$ node in $I$, this is the required strict product
$\mathcal J_n'\mathcal G_n>0$. No approximate-node replacement,
source-zero simplicity or within-cluster spacing is needed for this
implication. It also excludes repeated or adjacent-common actual
nodes in the certified interval. Condition (LC203) is stronger than
positivity only at nodes; its failure is not a counterexample to that
target.

No bound proving (LC203) for the actual growing source clusters is
supplied here. The four errors are exact transforms of $F-f_*$ and its
derivatives; their local and remote contributions, including the
$n-1$ extraction offsets, must be paid on the original source contour.
The real-cluster premise must also be checked for every cluster being
used. A positive model margin cannot turn a cluster containing
nonreal source zeros into an all-real one. Neither the isolated-cluster
geometry nor the required growing-$r$ error bound is supplied by the
five FIB inclusion modes, reference-frame rotation or an unweighted
length-conservation identity. All-node coverage and a numerical margin certificate remain unresolved; this model application has not been checked in Lean.

### A local original-source bound after removing the selected real zeros

The model factor can receive a source-specific local estimate through
Titchmarsh's already checked Theorem 9.6(A), rather than an assumed
pointwise lower bound on $F'$ at a multiple source zero.
Let $T\ge32$, $L=\log(T+2)$, $s_0=1/2+iT$ and $0<\rho\le1/8$.
Assume that all source zeros in the closed disc $|s-s_0|\le4\rho$
lie on the critical line; this is a selected local premise, not RH.
List those zeros as $1/2+i\gamma_j$, with multiplicities, and form
$Q(z)=\prod_j(z-\gamma_j^2)$.
For use with the preceding model assume its degree is at least two.
The existing count in (LC193) bounds its degree by $CL$.
Put $\tau=T^2$ and $A(z)=F(z)/Q(z)$.
The removed multiplicities are exactly those of $F$ because $\Phi$
is injective and noncritical near $s_0$. Thus $A$ is analytic and
zero-free on the image of the open radius-$4\rho$ disc.
No condition is imposed on the other source zeros.

Let $\Sigma_T$ contain every source zero $\omega$ with
$|\Im\omega-T|\le2$, with multiplicity. On $|s-s_0|\le1/2$,
Titchmarsh's local sum is a subset of $\Sigma_T$.
The extra terms each have $|\Im\omega-\Im s|>1$, so replacing that
varying sum by the fixed one changes the bound by $O(L)$.
The already used Gamma/polynomial factor for $\xi$ also has logarithmic
derivative $O(L)$ there. The remainder after this fixed pole sum is
analytic near the selected disc and is uniformly $O(L)$.

For each selected zero,
$\Phi(s)-\gamma_j^2=-(s-1/2-i\gamma_j)(s-1/2+i\gamma_j)$.
Hence its near pole cancels in
$g(s)=\frac{d}{ds}\log A(\Phi(s))$.
Its conjugate pole is at distance comparable to $T$ and costs at most
$Cr/T$ in total. All remaining poles in $\Sigma_T$ are outside the
radius-$4\rho$ disc, so on the radius-$2\rho$ disc they are at least
$2\rho$ away. The fixed count and Cauchy estimate consequently give

$$
|g(s)|\le CL/\rho\quad(|s-s_0|\le2\rho),\qquad
|g'(s)|\le CL/\rho^2\quad(|s-s_0|\le\rho).
\tag{LC204}
$$

These bounds hold across the removed source zeros. They require no
separation between those zeros and no simplicity assumption.
Cauchy is applied to the analytic pole-removed function $g$, not to
$F'/F$ across its poles or to a discontinuously selected zero sum.

The local inverse of $\Phi(s)=-(s-1/2)^2$ maps
$|z-\tau|\le T\rho/4$ inside $|s-s_0|<\rho/2$; its first and second
derivatives are bounded by $C/T$ and $C/T^3$.
Applying the chain rule to (LC204) gives
$|(\log A)'|\le CL/(T\rho)$ and
$|(\log A)''|\le CL/(T^2\rho^2)$ on that $z$ disc.
Choose $a_*=A(\tau)\ne0$ and $b=A'(\tau)/A(\tau)$ as in (LC202).
An analytic logarithm of $A(z)/A(\tau)$ exists on this disc, with
value zero at $\tau$. Its linear Taylor remainder therefore gives

$$
\begin{aligned}
|b|&\le CL/(T\rho),\\
\left|\frac{A(z)}{a_*e^{b(z-\tau)}}-1\right|
&\le\exp\!\left(\frac{CL|z-\tau|^2}{T^2\rho^2}\right)-1,\\
|F(z)-f_*(z)|
&\le |f_*(z)|\left\{
\exp\!\left(\frac{CL|z-\tau|^2}{T^2\rho^2}\right)-1\right\},
\qquad |z-\tau|\le T\rho/4.
\end{aligned}
\tag{LC205}
$$

The last line is also valid at zeros of $Q$ by continuity; it divides
only by the zero-free factor, not by $F$. Reality of $F,Q$ gives real
$a_*,b$, even when the center itself is a removed source zero.
This is an original-source parameter application of the existing pole
sum, Gamma bounds, count and analytic Taylor estimate, without a new
local logarithmic-derivative theorem or Lean certification.

Equation (LC205) supplies a local curvature remainder for the model
factor. It does not supply the four extracted error bounds in (LC203):
those still involve the exact coefficient kernel, the derivative
extractions and the entire remote source circle. The interval and
cluster spread must also be small enough for a useful quadratic
remainder; the displayed exponential is not automatically small on
the whole disc. A uniform real-cluster premise, sufficient bounds
through the unpaid moving real-node band, and numerical constants remain
unresolved.

### Extract all four errors from the same undifferentiated source remainder

The local factor estimate can be connected to the four-response budget
without separately supplying global bounds for $F'$ and $F''$.
This uses the existing exact coefficient circle (LC176); it is a
source-specific extraction interface, not another multiplier, mesh or
logarithmic-derivative theorem. The ordinary derivation below carries
no Lean or originality certificate and does not establish that the
resulting budget is small enough.

Keep the cluster, $Q$, $a_*,b,f_*$ and compact interval $I$ from
(LC202)--(LC205). Put $\mathscr D=F-f_*$, an entire function.
For $t>0$, $v=e^{i\theta}$, use exactly the kernel $\mathcal K_n$ in
(LC176) and define

$$
\begin{aligned}
\omega_0(t,\theta)&=1,\\
\omega_D(t,\theta)&=\frac nt(1-v),\\
\omega_G(t,\theta)&=\frac{(n+1)v^{-1}-n}{t},\\
\omega_{DG}(t,\theta)&=
\frac n{t^2}\{(n+1)v^{-1}+nv-2n\}.
\end{aligned}
\tag{LC206}
$$

The four actual errors, including both derivatives, are exactly

$$
\begin{pmatrix}
\mathcal J_n(t)-M(t)\\
\mathcal J_n'(t)-M'(t)\\
\mathcal G_n(t)-U(t)\\
\mathcal G_n'(t)-U'(t)
\end{pmatrix}
=
\int_{-\pi}^{\pi}\mathcal K_n(\theta)
\begin{pmatrix}\omega_0\\\omega_D\\\omega_G\\\omega_{DG}\end{pmatrix}
\mathscr D(te^{i\theta})\,d\theta.
\tag{LC207}
$$

For the derivative extraction differentiate the original circle and
integrate by parts, using
$\partial_\theta\mathscr D(tv)=itv\mathscr D'(tv)$ and
$\mathcal K_n'/\mathcal K_n=in(v-1)$.
Periodicity removes the endpoint terms. This gives $\omega_D$.
For $\mathscr T_n\mathscr D'$ the same integration by parts with the
additional $v^{-1}$ gives $\omega_G$.
Differentiating its integral in $t$ gives
$t^{-2}\{-A+i(\mathcal K_n A)'/\mathcal K_n\}$,
where $A=(n+1)v^{-1}-n$, which is exactly $\omega_{DG}$.
All integrands are smooth on the compact circle, so the differentiations
and integration by parts are legitimate. These identities keep the
$n-1$ and upper-adjacent extraction costs inside their exact weights;
in particular the $n+1$ terms cannot be replaced by $n$.
For $-\pi\le\theta\le\pi$ the weights satisfy

$$
|\omega_D|\le n|\theta|/t,\qquad
|\omega_G|\le\{1+(n+1)|\theta|\}/t,\qquad
|\omega_{DG}|\le n\{1+n\theta^2\}/t^2.
$$

The last bound uses the exact expression
$\omega_{DG}=n\{v^{-1}-2n(1-\cos\theta)\}/t^2$,
rather than discarding its opposite angular terms.

### One local--remote envelope for that source remainder

For the original-source specialization in (LC204)--(LC205), let
$R=T\rho/4$ and prescribe a nonempty compact
$I\subset(\tau-R,\tau+R)$, still with $d(t)>0$.
Set $t_{\max}=\max I$ and $a_I=\max_{t\in I}|t-\tau|<R$.
Choose
$0<\theta_0\le\min\{1,(R-a_I)/(2t_{\max})\}$.
Then every local-arc point $te^{i\theta}$, $t\in I$,
$|\theta|\le\theta_0$, lies in the disc covered by (LC205).
Write $\kappa_A=CL/(T^2\rho^2)$ with the same sufficiently large
source constant as that estimate. For $z=te^{i\theta}$ define

$$
\begin{aligned}
B_*(t,\theta)&=|a_*|e^{b(t\cos\theta-\tau)}
                     \prod_{j=1}^r|te^{i\theta}-\tau_j|,\\
B_F(t,\theta)&=CE_T(T+2)^4e^{C(T+2)L|\theta|},\\
\mathcal E_j&=\sup_{t\in I}\left\{
\int_{|\theta|\le\theta_0}|\mathcal K_n\omega_j|
 B_*(t,\theta)(e^{\kappa_A|te^{i\theta}-\tau|^2}-1)\,d\theta
+\int_{|\theta|>\theta_0}|\mathcal K_n\omega_j|
 \{B_F(t,\theta)+B_*(t,\theta)\}\,d\theta
\right\},\qquad j\in\{0,D,G,DG\}.
\end{aligned}
\tag{LC208}
$$

Here $B_*$ is the exact model modulus, retaining its signed drift
and all cluster roots. The already checked (LC188) supplies $B_F$:
$|t-\tau|<T\rho/4$ puts $1/2+i\sqrt t$ in its fixed source window.
On the local arc apply (LC205); on the remote arc use
$|\mathscr D|\le|F|+|f_*|$. Equation (LC207) then gives
$e_0\le\mathcal E_0$, $e_1\le\mathcal E_D$,
$v_0\le\mathcal E_G$ and $v_1\le\mathcal E_{DG}$ on the same $I$.
If numerical or symbolic evaluation is needed, the elementary bound
$|te^{i\theta}-\tau_j|\le|t-\tau_j|+t|\theta|$ keeps each
spread contribution explicit, without an input-spacing denominator.

Consequently, substituting these four upper bounds for the four errors
in (LC203) is a sufficient original-source contour criterion. Its
satisfaction would certify every actual node in this prescribed
interval. Both the original source and the model remain in every
remote integral; no source derivatives, independent-row approximations
or uncharged offset replacements enter this criterion.

The integrals are upper bounds, not a proved winning budget. No
height-uniform inequality comparing them with $\mu_*(I)$ is established.
The smallness of the local exponent, Gaussian suppression of the
remote model as well as source, growth of $r$, decline of the model
margin, placement of $I$, the local all-real-source premise and
all-node coverage must still be controlled jointly. Separate
localization or boundary relative-error bounds do not supply that
comparison.

## A centred source-to-node budget in a growing real-source chart

A tangent fixed at the cluster center can leave an error proportional
to the square of the cluster spread even as the extraction degree grows.
For the actual-node sign task, the full-interval Wronskian certificate
(LC203) is sufficient but stronger than necessary. Instead freeze a
separate source tangent at each local model node, estimate against its
actual derivative product, and use only the three responses needed to
preserve endpoint signs and the two node factors. The original $F$,
$\mathcal J_n$, $\mathcal G_n$ and coefficient shift remain unchanged.

The suppliers below are reused: the finite-free root order theorem,
KSV's finite multiplier and mesh theorems, classical Laguerre equations,
the original exact circle, and the checked Buck/Titchmarsh source
estimates. This is an ordinary analytical application without Lean,
numerical-constant or originality certification. The local all-real
source premise remains explicit. It is not asserted for every height.

### Rootwise bounds retain the source cluster's spread

Let $H=\mathscr T_nQ$, $V=\mathscr T_nQ'$, where
$Q(z)=\prod_{j=1}^r(z-\alpha_j)$ has positive roots listed in
nondecreasing order, including repetitions. For $r\ge2$, write
$0<\beta_1<\cdots<\beta_r$ for the roots of $H$ and
$\kappa=(n)_{\underline r}/n^r$ for its leading coefficient.
The already cited Arizmendi--Fujie--Perales--Ueda,
[*S-transform in finite free probability*, arXiv:2408.09337v2](https://arxiv.org/html/2408.09337v2),
Notation 4.3 and Theorem 4.4, preserve the coordinatewise sorted-root
order under finite-free multiplicative convolution with a
nonnegative-root polynomial. This includes repeated input roots.
Reuse that theorem, rather than another root-monotonicity proof.

Put $S_{n,r}(z)=\mathscr T_n(z-1)^r$ and let $s_-,s_+$ be its
smallest and largest roots. In the supplier's monic convention,
$H/\kappa=Q\boxtimes_r(S_{n,r}/\kappa)$: its normalized elementary
coefficient of index $j$ is multiplied by
$\lambda_{n,r-j}/\kappa$.
Compare $S_{n,r}/\kappa$ with $(z-s_-)^r$ and $(z-s_+)^r$.
The two endpoint convolutions are dilations of $Q$, so the cited
order theorem gives the individual, rather than only extreme, bounds

$$
s_-\alpha_i\le\beta_i\le s_+\alpha_i.
\tag{LC209}
$$

For the source chart below, $\tau/2\le\alpha_i\le2\tau$.
When $n\ge25r$, the existing Laguerre symbol and classical zero
estimates give absolute constants $c,C>0$ such that, with
$\sigma=\tau/\sqrt n$,

$$
\max_i|\beta_i-\alpha_i|\le C\sigma\sqrt r,
\qquad
\delta:=\min_i(\beta_{i+1}-\beta_i)\ge c\sigma/\sqrt r,
\qquad
\kappa\ge e^{-Cr}.
\tag{LC210}
$$

Here is the precise Laguerre parameter application behind these costs.
The roots of $S_{n,r}$ are $n/x_j$, in reverse order, where $x_j$
are the roots of $L_r^{(n-r)}$.
The classical three-term recurrence from
[DLMF 18.9.13--14](https://dlmf.nist.gov/18.9#E13) gives the symmetric Jacobi matrix
with diagonal $n-r+2k-1$ and off-diagonal
$\sqrt{k(n-r+k)}$. Thus
$x_j\in[n-d,n+d]$ with
$d=r-1+2\sqrt{(r-1)(n-1)}<n/2$.
For the spacing, the Laguerre equation in
[DLMF Table 18.8.1, row 8](https://dlmf.nist.gov/18.8#T1), under its
usual removal of the first derivative, gives
$Y''+WY=0$ with
$W=-1/4+(n+r+1)/(2x)-((n-r)^2-1)/(4x^2)$.
Its positive supremum is
$\{(n+r+1)^2-(n-r)^2+1\}/\{4((n-r)^2-1)\}$.
The classical Dirichlet--Wirtinger inequality between consecutive
zeros therefore gives
$x_{j+1}-x_j\ge2\pi\sqrt{((n-r)^2-1)/((n+r+1)^2-(n-r)^2+1)}
\ge c\sqrt{n/r}$.
Combining these standard estimates with (LC209) and the already reused
KSV logarithmic-mesh bound proves (LC210). No source spacing enters.
The bound on $\kappa$ is the elementary logarithm of its finite product.
These are parameter applications, not new general Laguerre or
root-order theorems.

The same finite multiplier preserves the real-root pencils
$Q+uQ/(z-\alpha_\ell)$ for every real $u$.
Classical interlacing then gives
$(\mathscr T_n(Q/(z-\alpha_\ell)))(\beta_i)/H'(\beta_i)\ge0$.
Apply $\mathscr T_n$ to
$zQ'=rQ+\sum_\ell\alpha_\ell Q/(z-\alpha_\ell)$, using its
commutation with $zD$. This yields the model residues

$$
\frac{V(z)}{H(z)}=\sum_i\frac{w_i}{z-\beta_i},
\qquad
\frac{\beta_i}{\alpha_{\max}}\le w_i\le
\frac{\beta_i}{\alpha_{\min}},
\qquad c\le w_i\le C.
\tag{LC211}
$$

The last constants follow from the source root range and the symbol
bounds above. It does not require each cofactor to interlace strictly.

### An independent floor for the removed source factor

Fix $T\ge32$, $L=\log(T+2)$, $0<\rho\le1/8$, $\tau=T^2$ and
$R=T\rho/4$. Assume every source zero in the closed radius-$4\rho$
disc about $1/2+iT$ is on the critical line. Select them all, with
multiplicities, as $Q(z)=\prod_j(z-\gamma_j^2)$, and put $A=F/Q$.
The source count is $r\le C_0L$ and its roots lie in
$[\tau/2,2\tau]$. The pole-removal calculation (LC204) also applies
when $r=0$ or $1$; the earlier degree restriction was for the mesh model,
not for cancellation of the pole sum.
On the closed $z$ disc of radius $R$, $A$ is zero-free and the same
source estimates give

$$
|A'/A|\le B:=C L/(T\rho),\qquad
|(\log A)''|\le K:=C L/(T^2\rho^2),\qquad
|A(t)|\ge cE_Te^{-CL(1+\log(1/\rho))}(CT\rho)^{-r}
\quad(|t-\tau|\le R/2).
\tag{LC212}
$$

The last bound is independent of a source derivative at a zero.
Indeed take $h=\rho/1024$ in the already checked complete exceptional
union of (LC193)--(LC194). Its total radii are at most $h/32$,
so some point $s_a=1/2+x+iT$, $h\le x\le2h$, is outside the
entire union. Its source modulus is at least
$cE_TV_T^{-K_h}\ge cE_Te^{-CL(1+\log(1/\rho))}$.
The point $z_a=\Phi(s_a)$ lies in the radius-$R/32$ disc.
Every selected root has distance at most $CT\rho$ from $z_a$,
so division by $Q$ bounds $|A(z_a)|$ below by this floor times
$(CT\rho)^{-r}$. Integrate the already bounded $A'/A$ along the
segment from $z_a$ to $t$. Its cost is at most $CBR\le CL$.
The zero-free factor, not $F$, is used along that segment.
The same reasoning covers the empty product.

### Freeze the tangent separately at each model node

For real $t$ in $[\tau-R/2,\tau+R/2]$ put
$b(t)=A'(t)/A(t)$ and
$y(t)=t/(1+b(t)t/n)$.
Require first that $B\sigma$ and $K\sigma^2$ are sufficiently small,
$\sigma\le cR$, and $n\ge25\max(1,r)$.
These conditions imply $1+b(t)t/n$ is bounded away from zero and

$$
y'(t)=\frac{1-b'(t)t^2/n}{(1+b(t)t/n)^2}\in[1/2,2],
\qquad |y(t)-t|\le CB\sigma^2.
\tag{LC213}
$$

For every $\beta_i\in[\tau-R/4,\tau+R/4]$ there is consequently a
unique real $c_i\in[\tau-R/3,\tau+R/3]$ with $y(c_i)=\beta_i$.
Set $a_i=A(c_i)$, $b_i=b(c_i)$ and freeze
$f_i(z)=a_ie^{b_i(z-c_i)}Q(z)$.
Thus $c_i$ is exactly a node of $M_i=\mathscr T_nf_i$.
Put $U_i=\mathscr T_nf_i'$ and
$D_i=|H'(\beta_i)|=\kappa\prod_{k\ne i}|\beta_i-\beta_k|$.
For a sufficiently large absolute $C_*$ choose
$q=\min\{\delta/(C_*r),\sigma/C_*\}$ and
$I_i=[c_i-4q,c_i+4q]$.
The intervals are disjoint and contained in the working source chart,
and $q\ge c\sigma/r^{3/2}$.

The exact tilt (LC202), the root product and (LC211) give

$$
|M_i|\ge c|a_i|D_iq\quad\text{at both endpoints of }I_i,
\qquad
|M_i'|,|U_i|\ge c|a_i|D_i\quad\text{on }I_i,
\qquad M_i'U_i>0\quad\text{on }I_i.
\tag{LC214}
$$

To check the neighborhood costs, put
$y_i(t)=t/(1+b_it/n)$, whose coefficients are frozen.
On $I_i$, $|y_i(t)-\beta_i|\le8q$.
The other root factors lose at most
$(1-8q/\delta)^{r-1}$, and the off-node residue sum loses at most
$8q(r-1)\max w_i/(\delta-8q)$.
Choose $C_*$ to leave both losses below one quarter.
The $b_iH$ in $U_i$ and the $E_i'H$ in $M_i'$ cost at most
$CBq$, also small. Moreover
$E_i(t)=a_ie^{-b_ic_i}(1+b_it/n)^n$ satisfies
$c|a_i|\le|E_i(t)|\le C|a_i|$:
at $c_i$ its logarithmic attenuation is $O(B^2\sigma^2)$,
and across $I_i$ its logarithmic change is $O(Bq)$.
All differentiation of $M_i,U_i$ here keeps $a_i,b_i,c_i$ fixed.
It does not differentiate a moving choice of tangent.

### The local errors pay against the actual derivative product

Use the exact weights $\omega_0,\omega_D,\omega_G$ of (LC206).
For $u=\sqrt n|\theta|$, (LC209)--(LC210) give, uniformly for
$t\in I_i$,

$$
|Q(te^{i\theta})|
\le C\sigma D_i(\sqrt r+u)e^{Cr+C u\sqrt r}.
\tag{LC215}
$$

For clarity, each factor with $k\ne i$ is at most
$|\beta_i-\beta_k|+C\sigma(\sqrt r+u)$.
Dividing by the actual derivative product leaves
$\kappa^{-1}\prod_{k\ne i}(1+C(r+u\sqrt r)/|i-k|)$.
Its factorial denominator is $(i-1)!(r-i)!$; using
$(i-1)!(r-i)!\ge((r-1)/(2e))^{r-1}$ bounds the product by
$e^{Cr+C u\sqrt r}$. The remaining $i$ factor is at most
$C\sigma(\sqrt r+u)$.
Thus cluster spread is compared through corresponding roots, and the
factorial is retained. Replacing the derivative product by a single
worst root gap before this division would lose that comparison.

Take a fixed $\theta_0=cR/\tau\asymp\rho/T$ small enough for all
local-arc points to lie inside the source disc. The analytic logarithm
of $A$ gives
$|F(z)-f_i(z)|\le|f_i(z)|(e^{K|z-c_i|^2/2}-1)$ there.
Also $|z-c_i|\le C\sigma(1+u)$ and
$|f_i(te^{i\theta})|\le
C|a_i|e^{B t\theta^2/2}|Q(te^{i\theta})|$.
The fixed kernel supplies $|\mathcal K_n|\le C\sqrt n e^{-c_0n\theta^2}$.
For small $K\sigma^2$ and sufficiently large $n/(B\tau)$, absorb the
two quadratic factors into half this Gaussian.
The weights obey
$|\omega_D|,|\omega_G|\le C(1+u)/\sigma$.
Complete the square in
$-cu^2+Cu\sqrt r$; its remaining polynomial moments cost at most
$e^{Cr}$. Therefore the three local errors satisfy

$$
e_{0,i}^{\rm loc}\le C|a_i|D_iK\sigma^3e^{Cr},
\qquad
 e_{D,i}^{\rm loc},e_{G,i}^{\rm loc}
\le C|a_i|D_iK\sigma^2e^{Cr}.
\tag{LC216}
$$

All three integrals use the same $F-f_i$ and exact degree offsets.
No whole-circle upper bound for a derivative of $F$ is substituted.

### Pay both remote functions and exclude extra actual real nodes

On the remote arc, (LC188) bounds the original source by
$CE_T(T+2)^4e^{C(T+2)L|\theta|}$.
Its angular growth is absorbed for
$n\ge C(T+2)^2L/\rho$.
The model is bounded by
$C|a_i|(C\tau)^re^{B t\theta^2/2}$ on the entire circle, so its
quadratic growth is separately absorbed for $n\ge CB\tau$.
The remote integrals are bounded by these complete envelopes times
$C\sqrt n e^{-cn\rho^2/(T+2)^2}$; the derivative and adjacent weights
add at most $Cn/\tau$.
The independent floor (LC212),
$D_i\ge e^{-Cr}(c\sigma/\sqrt r)^{r-1}$ and
$q\ge c\sigma/r^{3/2}$ retain all normalization costs.
Together with (LC216), the actual three errors on $I_i$ consequently
have the dimensionless bound

$$
\max\left\{
\frac{\|\mathcal J_n-M_i\|_{I_i}}{|a_i|D_iq},
\frac{\|\mathcal J_n'-M_i'\|_{I_i}}{|a_i|D_i},
\frac{\|\mathcal G_n-U_i\|_{I_i}}{|a_i|D_i}
\right\}
\le CK\sigma^2e^{Cr}
+\exp\!\left[-\frac{cn\rho^2}{(T+2)^2}
+CL\{\log(n+2)+L+\log(1/\rho)\}\right]
=:\varepsilon_n.
\tag{LC217}
$$

If this is smaller than a fixed fraction of the constant in (LC214),
endpoint signs persist and the actual derivative and adjacent response
have the same fixed sign throughout $I_i$. There is exactly one actual
simple real node there and its actual product is at least
$c|a_i|^2D_i^2>0$.

This is not yet enough to identify every actual node in a central
interval. For that exclusion, at each real
$|t-\tau|\le R/16$ freeze instead the tangent at that very $t$.
Its model value is $E_tH(y(t))$, with $|E_t|\asymp|A(t)|$.
Suppose $\operatorname{dist}(y(t),\{\beta_i\})\ge q$ and choose a
nearest root $\beta_i$. Every other distance is at least
$|\beta_i-\beta_k|/2$.
Dividing the circle product by $|H(y(t))|$ now gives the same factorial
estimate as (LC215), with the remaining factor bounded by
$1+C\sigma(\sqrt r+u)/q$.
Its polynomial $r$ cost is absorbed into $e^{Cr}$.
The local relative error is thus at most $CK\sigma^2e^{Cr}$.
For the remote relative error use
$|H(y(t))|\ge\kappa q(\delta/2)^{r-1}(i-1)!(r-i)!$
and the same independent source-factor floor.
It is bounded by the remote term of (LC217).
When $\varepsilon_n<1/2$, such a point cannot be an actual node.
Every remaining actual central node has $|y(t)-\beta_i|<q$;
(LC213) places it within $2q$ of $c_i$, inside its certified $I_i$.
The associated $\beta_i$ belongs to the selected central model roots.
This covers actual real nodes, without asserting an unproved complex
root matching or zero count.

If $r=1$, use $H=z-\alpha_1$, $V=1$, $D_1=1$ and
$q=\sigma/C_*$; the same construction and exclusion have an empty
other-root product. If $r=0$, the tangent model value is the nonzero
$E_t$, and the same local and remote relative estimates exclude all
actual central nodes. These cases do not invoke a nonexistent mesh.

### A polynomial sufficient degree and an actual-node converse

There are constants $C_1,A_1>0$ for the unchanged fixed source such
that all the initial smallness conditions and the sufficient budgets
above hold for every integer

$$
n\ge C_1(T+2)^{A_1}\rho^{-A_1}
\quad\Longrightarrow\quad
\left[\ |t-T^2|\le T\rho/64,\quad
\mathcal J_n(t)=0\ \right]
\Longrightarrow\mathcal J_n'(t)\mathcal G_n(t)>0,
\tag{LC218}
$$

under the stated local all-critical-source premise.
Indeed $r\le C_0L$ makes $e^{Cr}$ at most a fixed power of $T+2$.
Choose $A_1$ greater than that power plus four and enlarge $C_1$.
This makes $K\sigma^2e^{Cr}$ small and pays $B\sigma$, the chart
clearance and both angular absorptions.
For the remote term, its exponent is decreasing once
$n\ge CL(T+2)^2/\rho^2$.
At the chosen threshold its negative term dominates
$CL\{\log(n+2)+L+\log(1/\rho)\}$ uniformly for $T\ge32$ and
$0<\rho\le1/8$. Enlarging $C_1$ pays the remaining fixed margin.
The conditions then hold for every larger $n$, not only at a
subsequence. None of these constants is numerically certified.

Taking $T=\sqrt t$, the contrapositive locates a genuine source
obstruction: if $t\ge32^2$ is an actual positive $\mathcal J_n$ node,
$\mathcal J_n'(t)\mathcal G_n(t)\le0$ and
$n\ge C_1(\sqrt t+2)^{A_1}\rho^{-A_1}$, then the closed radius-$4\rho$
disc about $1/2+i\sqrt t$ contains an actual off-line source zero.
The statement includes a zero derivative or a zero adjacent response.
It supplies neither a positive lower bound on that zero's off-line
distance nor a complex-root trajectory of the Jensen polynomial.

The winning source budget here is for centred node neighborhoods and
a central real-node exclusion; it does not establish (LC203) on its
original entire interval. Fixed $\rho$ permits a growing height
$T\lesssim n^{1/A_1}$, with an unevaluated exponent, conditional on
local source realness. It does not cover the whole unpaid interval
$t\asymp n/\log n$, certify every local premise, exclude all complex
Jensen roots or close the first-birth height/resolution obligation.
The existing fixed-band, angular-capture and defect results remain
valid independently.

### A sharper degree payment in the actual chart resolution

The polynomial threshold in (LC218) is a sufficient coarse bound.
Keeping the same source floor, derivative product and exact angular
weights during normalization gives a smaller resolution cost.
No new general convolution, multiplier or special-function supplier
is required for this refinement. Put
$\nu=n\rho^2/T^2$, so $\sigma=T\rho/\sqrt\nu$.
All source/model definitions and the local real-source premise remain
those of (LC209)--(LC218).

The factorial in the already used derivative product gives the weaker,
but useful, uniform floor
$D_i\ge e^{-Cr}\sigma^{r-1}$.
Indeed $\delta\ge c\sigma/\sqrt r$ and
$(i-1)!(r-i)!\ge e^{-Cr}r^{r-1}$.
Thus (LC212) and $q\ge c\sigma/r^{3/2}$ give
$E_T/(|a_i|D_iq)\le e^{Cr+CL(1+\log(1/\rho))}\nu^{r/2}$,
with the polynomial $r$ factor absorbed in $e^{Cr}$.
For the derivative and adjacent errors, the corresponding normalization
is $E_T/(|a_i|D_i\sigma)$ and has the same bound.
This uses $T\rho/\sigma=\sqrt\nu$; it does not pay a separate
$r\log n$ term after that ratio has already been accounted for.

For the remote model, keep (LC215) on the entire circle instead of its
coarse maximum. Exactly,
$|\mathcal K_n|e^{b_i(t\cos\theta-c_i)}
=c_ne^{b_i(t-c_i)}e^{-(n+b_it)(1-\cos\theta)}$
with $c_n\asymp\sqrt n$.
For $u=\sqrt n\theta$, the kernel prefactor cancels with $d\theta$;
$n+b_it\ge n/2$ and the model product costs at most
$e^{Cr+C\sqrt r|u|}$ times its stated polynomial factors.
Take $\theta_0=c\rho/T$, with the same fixed small chart constant.
The model tail consequently costs $e^{Cr-c\nu}$ after completing the
square. For the actual source, the angular envelope (LC188) costs
$C\rho L|u|/\sqrt\nu$; completing its square adds only
$C\rho^2L^2/\nu$, and the Gaussian tail again costs $e^{-c\nu}$.
The original exact $\omega_D,\omega_G$ weights supply only the finite
polynomial factors $(1+|u|)/\sigma$.
Both remote functions are still included.

Together with (LC216), this sharpens (LC217) to

$$
\begin{aligned}
\max\left\{
\frac{\|\mathcal J_n-M_i\|_{I_i}}{|a_i|D_iq},
\frac{\|\mathcal J_n'-M_i'\|_{I_i}}{|a_i|D_i},
\frac{\|\mathcal G_n-U_i\|_{I_i}}{|a_i|D_i}
\right\}
\le{}&\frac{CL}{\nu}e^{Cr}\\
&+C\exp\!\left[-c\nu+
C\left\{r+L(1+\log(1/\rho))
+r\log(2+\nu)+\frac{\rho^2L^2}{\nu}\right\}\right].
\end{aligned}
\tag{LC219}
$$

For the separate pointwise-centered exclusion the nearest-root floor
is $|H(y(t))|\ge e^{-Cr}\sigma^r/r^{3/2}$ whenever its nearest distance
is at least $q$. Its extra polynomial factors are treated in precisely
the same factorial comparison, so its relative error obeys the right
side of (LC219) with a larger fixed constant.
For $r=0$ use the nonzero constant-root model and the same relative
source-floor calculation; for $r=1$ use its single-root derivative
product. Neither case requires a mesh denominator.

There is a fixed source constant $C_2$ such that the earlier central
actual-node conclusion, including $r=0,1$, holds whenever

$$
n\ge25\max(1,r),\qquad
\nu\ge C_2\left[
L e^{C_2r}+L^2+L(1+\log(1/\rho))\right].
\tag{LC220}
$$

The first term pays the local source curvature against the endpoint
and two response margins. The $L^2$ term pays $B\sigma$ and the tilt
normalization. It also pays the logarithmic root-normalization term:
for every fixed small $\eta>0$,
$r\log(2+\nu)\le\eta\nu+C_\eta r\log(2+r)$, while
$r\log(2+r)\le C(1+L^2)$ by $r\le C_0L$.
The last term pays the independent reciprocal-factor floor for
shrinking $\rho$. Increasing $C_2$ makes (LC219) smaller than every
fixed fraction used in the node and exclusion arguments, and pays
chart clearance. All inequalities remain valid for every larger
$\nu$, not only at its lower endpoint.
Unlike the coarser remote payment, completing the source's angular
square requires no separate absorption threshold (LC189).

One may replace $r$ in (LC220) by its independent count bound $C_0L$.
The resulting sufficient degree is a fixed power of height times
$\rho^{-2}$ and logarithmic resolution terms; it is more informative
than using $\rho^{-A_1}$ for all costs.
With $r$ replaced by $C_0L$ in (LC220), an actual bad node at $t=T^2$
still forces an actual
off-line source zero in the closed radius-$4\rho$ source disc by
contraposition. The sign application remains conditional on source
realness when stated forward. Neither the smaller resolution cost nor
this inverse statement gives an off-line-distance lower bound, the full
unpaid moving band, a numerical degree, RH or strict Robin for every
integer $H>5040$. The earlier thresholds remain valid independently.


## Signed finite extraction pays the growing-cluster Taylor budget

The exact tilt (LC202), root order and residues (LC209)--(LC211),
source-factor bounds (LC212), and the original circle and weights
(LC206)--(LC207) are reused. The local all-critical-source premise,
selection of every multiplicity in its closed disc, source count
$r\le C_0L$, original coefficient shift zero, and original $F$,
$\mathcal J_n$, $\mathcal G_n$ are exactly those of (LC212)--(LC220).
The arbitrary-center Poisson--Charlier supplier already cited in
[Zacharovas, Theorem 2.8](../Asymptotics/zacharovas2025depoissonization.md) supplies
the truncation-error context; its absolute coefficient remainder alone
is not a node-relative budget. Exact finite Taylor extraction here
comes from the previously established finite tilt. Only a high-order
remainder is bounded on the original circle.
The application below is repository-derived ordinary analysis; it has
no Lean, numerical-constant or originality certification. None of the
published root-order, mesh or general asymptotic results is reproved.

### The harmonic root sum sets a larger certified neighborhood

Put

$$
P=(r+1)[1+\log(r+2)]^2,\qquad
\sigma=T^2/\sqrt n,\qquad \nu=n\rho^2/T^2.
\tag{LC221}
$$

For $r\ge2$, the mesh (LC210) gives

$$
S_i:=\sum_{k\ne i}|\beta_i-\beta_k|^{-1}
\le C\sqrt P/\sigma.
\tag{LC222}
$$

Indeed sum $1/(|i-k|\delta)$, keeping its harmonic rather than
linear count. Replace the old neighborhood width only in this
application by $q=c_*\sigma/\sqrt P$, with a sufficiently small fixed
$c_*>0$, and $I_i=[c_i-4q,c_i+4q]$. The centers and frozen tangents
remain those of (LC213). Since $qS_i\le Cc_*$ and
$q\le c\delta$, the intervals remain disjoint. For
$|w-\beta_i|\le8q$, their other-root product lies between
$e^{-CqS_i}$ and $e^{CqS_i}$ times its value at $\beta_i$.
Also $\sum_{k\ne i}|w-\beta_k|^{-1}\le2S_i$.
The off-node residue sum in (LC211) and the extra $b_iH$ and
$E_i'H$ terms therefore have the same strictly smaller-than-one
relative losses as before. Thus (LC214) holds with this new $q$.
For $r=1$ take $S_1=0$, $D_1=1$ and the same formula for $q$;
its constant factor is immaterial. The empty-cluster case needs only
value exclusion. The smallness conditions imposed below pay
$B\sigma$, $K\sigma^2$ and chart clearance throughout.

### A flat analytic factor and its exact signed Taylor moments

Choose a sufficiently small fixed $a>0$ and set

$$
R_A=aT\rho/\sqrt L,\qquad
U=R_A/\sigma=a\sqrt{\nu/L},\qquad
N=\lceil D(r+1)\rceil,
\tag{LC223}
$$

where $D\ge4$ is a fixed absolute constant. Every closed
radius-$R_A$ disc around a selected $c_i$ lies inside the original
source disc. Write

$$
g_i(z)=\frac{A(z)}{a_i e^{b_i(z-c_i)}}
=1+\sum_{m\ge2}d_{m,i}(z-c_i)^m,
\qquad
P_{N,i}(z)=1+\sum_{m=2}^Nd_{m,i}(z-c_i)^m.
\tag{LC224}
$$

The source logarithm satisfies
$|\log g_i(z)|\le K|z-c_i|^2/2$ on that disc.
Since $KR_A^2\le Ca^2$, Cauchy's inequality applied to
$(g_i-1)/(z-c_i)^2$ gives

$$
|d_{m,i}|\le CKR_A^{2-m}\quad(m\ge2),\qquad
|g_i-P_{N,i}|\le CK|z-c_i|^2
\frac{(|z-c_i|/R_A)^{N-1}}{1-|z-c_i|/R_A}
\quad(|z-c_i|<R_A).
\tag{LC225}
$$

This is a factor expansion, not an expansion of $F$ about a zero
with a presumed derivative floor. Keep $a_i,b_i,c_i$ fixed and define

$$
\begin{aligned}
\mathscr M_i(s,t)
&=\mathscr T_n[e^{s(z-c_i)}f_i](t)\\
&=a_ie^{-(b_i+s)c_i}
 (1+(b_i+s)t/n)^n
 H\!\left(\frac{t}{1+(b_i+s)t/n}\right),\\
\mathscr U_i(s,t)
&=\mathscr T_n[(e^{s(z-c_i)}f_i)'](t)\\
&=a_ie^{-(b_i+s)c_i}
 (1+(b_i+s)t/n)^n
 \left[(b_i+s)H(y_s)+V(y_s)\right],
\quad y_s=\frac{t}{1+(b_i+s)t/n}.
\end{aligned}
\tag{LC226}
$$

The apparent rational expressions are polynomial identities after
cancellation, since $n\ge r$; the bounds use only discs where their
written denominator is separated from zero. Differentiating in $s$
at zero gives exactly $\mathscr T_n[(z-c_i)^mf_i]$ and
$\mathscr T_n[((z-c_i)^mf_i)']$, respectively. The latter includes
both product-rule terms. Differentiating $\mathscr M_i$ in $t$
gives the actual derivative of the extraction with all tangent
parameters still frozen. No moving tangent is differentiated.

For $2\le m\le N$, put $p_m=\sqrt m+\sqrt P$ and use the complex
$s$ circle of radius $\eta_m=m/(C\sigma p_m)$.
Assume $n\ge C N$, $B\sigma\le c$ and $U\ge C p_N$.
Then $|s|t/n\le C\sqrt{m/n}$ is small,
$|y_s-\beta_i|\le C(q+\sigma^2\eta_m)$, and

$$
\begin{aligned}
|H(w)|&\le D_i|w-\beta_i|e^{S_i|w-\beta_i|},\\
|H'(w)|&\le D_i(1+S_i|w-\beta_i|)e^{S_i|w-\beta_i|},\\
|V(w)|&\le CD_i(1+S_i|w-\beta_i|)e^{S_i|w-\beta_i|}.
\end{aligned}
\tag{LC227}
$$

The first two inequalities follow by expanding the other-root
product about $\beta_i$. For the last one expand
$V=\sum_k w_k\kappa\prod_{\ell\ne k}(w-\beta_\ell)$ and apply
(LC211); it stays valid at roots and introduces no division by a
vanishing factor. At $w=y_s$ the exponent and polynomial factors
are bounded by $e^{Cm}$, since
$S_i\sigma^2\eta_m\le Cm$.
The prefactor in (LC226), divided by $|a_i|$, is bounded by

$$
C\exp C\{\eta_m(q+B\sigma^2)+\sigma^2\eta_m^2\}
\le e^{Cm}.
$$

To see the linear term, its logarithmic $s$ derivative at zero is
$y_i(t)-c_i=O(q+B\sigma^2)$; the second derivative is
$O(\sigma^2)$ on the whole $s$ disc. Its value at zero is bounded
by the already paid $B^2\sigma^2+Bq$.
In the $t$ derivative the new factors are
$(b_i+s)/(1+(b_i+s)t/n)$ and
$(1+(b_i+s)t/n)^{-2}$; their multiplication with (LC227) adds
only $e^{Cm}$. Cauchy's inequality and $m!\le m^m$ consequently give

$$
\begin{aligned}
|\mathscr T_n[(z-c_i)^mf_i](t)|
&\le C|a_i|D_i\sigma^{m+1}(Cp_m)^{m-1},\\
|\partial_t\mathscr T_n[(z-c_i)^mf_i](t)|,
\quad |\mathscr T_n[((z-c_i)^mf_i)'](t)|
&\le C|a_i|D_i(C\sigma p_m)^m,
\qquad t\in I_i.
\end{aligned}
\tag{LC228}
$$

For the first bound, the factor
$q+\sigma^2\eta_m\le C\sigma m/p_m$ removes one power of $p_m$;
its remaining $m$ is absorbed into $C^m$. This factor matters at
endpoint normalization. Since $N\le C_D(r+1)$, $p_m\le C_D\sqrt P$.
Summing the Taylor terms with (LC225), and taking
$C_D\sigma\sqrt P/R_A<1/2$, yields

$$
\max\left\{
\frac{\|\mathscr T_n[f_i(P_{N,i}-1)]\|_{I_i}}{|a_i|D_iq},
\frac{\|\partial_t\mathscr T_n[f_i(P_{N,i}-1)]\|_{I_i}}{|a_i|D_i},
\frac{\|\mathscr T_n[(f_i(P_{N,i}-1))']\|_{I_i}}{|a_i|D_i}
\right\}
\le CK\sigma^2P.
\tag{LC229}
$$

These are signed complete-circle contributions, evaluated exactly
before bounding. No absolute contour cost $e^{Cr}$ has been paid
for the low Taylor terms.

### The high remainder and both remote functions are paid together

Choose $\theta_0=cR_A/\tau$, with $c>0$ sufficiently small.
On $|\theta|\le\theta_0$, $t\in I_i$, we have
$|te^{i\theta}-c_i|\le R_A/2$ and
$|te^{i\theta}-c_i|\le C\sigma(1+u)$, where
$u=\sqrt n|\theta|$. The former follows from $q/R_A\ll1$.
The root envelope (LC215) still holds: its proof requires only
$|t-c_i|\le C\sigma$, which the larger neighborhoods satisfy.
Apply it and the exact weights $1,\omega_D,\omega_G$ to the one
remainder $F-f_iP_{N,i}$. The local logarithmic tilt and source
curvature are absorbed into the same Gaussian as in (LC216).
Using (LC225), the three normalized local remainder errors are at most

$$
CK\sigma^2P\,
 e^{C(r+N)}
 \left[\frac{C\sqrt{r+N+1}}{U}\right]^{N-1}.
\tag{LC230}
$$

Here is the growth accounting. Before integration the value bound
contains $\sqrt P(\sqrt r+u)$ from $\sigma/q$ and (LC215),
$(1+u)^2$ from the quadratic factor, and
$[C(1+u)/U]^{N-1}$ from the Taylor remainder.
The derivative and adjacent weights add at most $C(1+u)/\sigma$.
Complete the square in $-cu^2+Cu\sqrt r$ and use its Gaussian
moment bound of degree at most $N+3$. The moment is bounded by
$e^{C(r+N)}[C\sqrt{r+N+1}]^{N-1}$ times a fixed polynomial in
$r+N+1$ and $\sqrt P$; that polynomial is absorbed into the
exponential and the displayed $P$. Thus no factorial or tail-order
cost is omitted. With $N=\lceil D(r+1)\rceil$, a sufficiently large
fixed constant in $U^2\ge CP$ makes the extra factor in (LC230)
at most one, uniformly including $r=1$.

Keep two angular cutoffs: $\theta_0=cR_A/\tau$ as above and
$\theta_R=c'R/\tau$, where $c'$ is fixed small enough for the
original source disc to contain every point with
$|\theta|\le\theta_R$, $t\in I_i$.
On $\theta_0<|\theta|\le\theta_R$ the original source satisfies
$|F(z)|\le|f_i(z)|e^{K|z-c_i|^2/2}$.
The curvature factor is absorbed into the Gaussian when
$K\sigma^2\ll1$. After (LC215) and endpoint or response normalization,
this intermediate-arc contribution is bounded by
$C\exp[-cU^2+Cr]$. Thus the independent source-factor floor need
only be paid outside the original source arc, rather than already
outside the smaller Taylor disc.

The complete model $f_iP_{N,i}$ is retained for all
$|\theta|>\theta_0$. On the entire original circle,
$|te^{i\theta}-c_i|/R_A\le C(1+u)/U$. The coefficient bound
in (LC225), without its local remainder inequality, gives

$$
|P_{N,i}(te^{i\theta})|
\le 1+CKR_A^2\sum_{m=2}^N
       (|te^{i\theta}-c_i|/R_A)^m
\le C(N+1)[1+C(1+u)/U]^N.
\tag{LC231}
$$

Use (LC215) and the full model tilt to bound this complete model.
For $u\ge cU$, the polynomial cost
$N\log[1+C(1+u)/U]$ is absorbed into a fixed fraction of $u^2$
when $U^2\ge C N$; its remaining finite constants cost $CN$.
The factors $e^{Cr+Cu\sqrt r}$ and $(1+u)$ are also absorbed,
leaving normalized model tails bounded by
$C\exp[-cU^2+C(r+N)]$ (enlarging the latter constant covers
$q^{-1}\sigma$). There is no global payment of
$(\tau/R_A)^N$: the polynomial is bounded along its Gaussian arc.

For the original source on $|\theta|>\theta_R$, use (LC188), the independent factor
floor (LC212), and the actual derivative product. The factorial in
that product gives $D_i\ge e^{-Cr}\sigma^{r-1}$, after reducing
an absolute constant. Hence
$D_iq\ge e^{-Cr}\sigma^r/\sqrt P$ up to a fixed factor.
The normalization ratio is bounded by
$\exp C\{r+L(1+\log(1/\rho))+r\log(2+\nu)\}$,
since $T\rho/\sigma=\sqrt\nu$ and $\log P\le C(r+1)$.
The source's angular term completes the Gaussian square at cost
$C(T+2)^2L^2/n\le C\rho^2L^2/\nu$.
The exact derivative weights add $(1+u)/\sigma$; their Gaussian
moments on $u\ge c\sqrt\nu$ retain $-c\nu$ after reducing $c$.
Combining (LC229)--(LC231), and $N\le C_D(r+1)$, gives

$$
\begin{aligned}
\max\left\{
\frac{\|\mathcal J_n-M_i\|_{I_i}}{|a_i|D_iq},
\frac{\|\mathcal J_n'-M_i'\|_{I_i}}{|a_i|D_i},
\frac{\|\mathcal G_n-U_i\|_{I_i}}{|a_i|D_i}
\right\}
\le{}&\frac{CLP}{\nu}\\
&+C\exp[-c\nu/L+Cr]\\
&+C\exp\!\left[-c\nu+
 C\left\{r+L(1+\log(1/\rho))+r\log(2+\nu)
       +\rho^2L^2/\nu\right\}\right].
\end{aligned}
\tag{LC232}
$$

This estimate requires $n\ge CN$, $B\sigma\le c$ and
$U^2\ge CP$; constants absorb the fixed $a,D,c_*$.
The Taylor and high-remainder terms are bounded on the same source
chart. The complete remote source and model remain in this bound.

### The query-centered exclusion still covers every central real node

At each real query $|t-\tau|\le R/16$, freeze the tangent at that
very $t$, not at a moving parameter inside a derivative.
Suppose $\operatorname{dist}(y(t),\{\beta_i\})\ge q$.
For a nearest root the other distances are at least
$|\beta_i-\beta_k|/2$, so

$$
\sum_k|y(t)-\beta_k|^{-1}\le C\sqrt P/\sigma.
\tag{LC233}
$$

With this $y=y(t)$, the polynomial product directly gives
$|H(w)/H(y)|\le\exp(C\sqrt P|w-y|/\sigma)$.
The exact generating family (LC226), now with $c=t$, therefore
bounds its signed value moments relative to $|A(t)H(y)|$ by
$[C\sigma p_m]^m$. The factor Taylor coefficients and their sum
again cost $CK\sigma^2P$.
For the high remainder a direct query-centered product estimate
is needed; the node-local envelope (LC215) is not applied outside
$I_i$. At $z=te^{i\theta}$, $u=\sqrt n|\theta|$, the paired
root displacement (LC210) gives
$|z-\alpha_k|\le|y-\beta_k|+C\sigma(\sqrt r+1+u)$,
because $|z-y|\le C\sigma(1+u)$.
Consequently, for $r\ge1$,

$$
\frac{|Q(z)|}{|H(y)|}
\le\kappa^{-1}\prod_k
 \left(1+\frac{C\sigma(\sqrt r+1+u)}{|y-\beta_k|}\right)
\le C[1+\sqrt P(\sqrt r+1+u)]e^{Cr+Cu\sqrt r}.
$$

For the nearest factor use $|y-\beta_i|\ge q$.
For $k\ne i$ use $|y-\beta_k|\ge|\beta_i-\beta_k|/2$
and the mesh, retaining $(i-1)!(r-i)!$ in the denominator.
The same factorial calculation bounds that other-root product by
$e^{Cr+Cu\sqrt r}$; $\kappa^{-1}\le e^{Cr}$ is included.
This does not require proximity of $t$ to any $c_i$.
The nearest factor's full $\sqrt r+1+u$ is retained; its fixed-degree
polynomial cost is absorbed by the $P$ and $e^{C(r+N)}$ terms in
the high-remainder calculation.
The Gaussian calculation (LC230) and the intermediate-source-arc
bound now apply to relative value error. For the complete model
tail use this same product estimate and the coefficient-based
polynomial bound (LC231) with the query's frozen center $c=t$.
Finally
$|H(y)|\ge e^{-Cr}\sigma^r/\sqrt P$ from the same nearest-root
factorial floor, so the complete remote normalization is the one
in (LC232). Its right-hand side bounds this relative error too.

Once that bound is below $1/2$, these queries cannot be actual nodes.
Every remaining actual central real node has
$|y(t)-\beta_i|<q$, so (LC213) places it within $2q$ of its
certified $c_i$. That root lies in the selected central chart.
On $I_i$, making (LC232) smaller than the fixed fractions in
(LC214) preserves both endpoint signs and both response signs.
There is exactly one actual simple real node there, and its
$\mathcal J_n'\mathcal G_n$ product is strictly positive.
For $r=1$ the same estimates use the empty other-root product.
For $r=0$, $H=1$, the query model is nonzero, its signed moments
are bounded using only the prefactor in (LC226), and the root-free
remainder and remote bounds exclude all actual central nodes.
There is no empty-mesh argument and no asserted complex-root matching.

### A polylogarithmic sufficient degree, conditional on the same source premise

A fixed source constant $C_3$ suffices for all those requirements when

$$
n\ge C_3(r+1),\qquad
\nu\ge C_3\left[ L^2[1+\log(L+2)]^2
                       +L(1+\log(1/\rho))\right].
\tag{LC234}
$$

Indeed $r\le C_0L$ gives $LP\le CL^2[1+\log(L+2)]^2$.
This pays the first term of (LC232), $U^2\ge CP$,
$B\sigma=O(L/\sqrt\nu)$, and chart clearance.
For each fixed small $\eta>0$,

$$
r\log(2+\nu)\le\eta\nu+C_\eta r\log(2+r).
$$

The second term on the right is $O(L\log(L+2))$.
The threshold pays it, $L(1+\log(1/\rho))$ and the tilt-square
cost against $\nu$ on the actual remote source arc.
Separately, its $L^2[1+\log(L+2)]^2$ term pays $Cr$ against
$\nu/L$ on the intermediate source arc and the complete model tail.
Increasing $C_3$ makes every term of the budget sufficiently small,
for every larger degree as well.
Consequently, under the explicitly unchanged premise that all source
zeros in the closed $4\rho$ disc around $1/2+iT$ are critical,

$$
\left[\ |t-T^2|\le T\rho/64,\quad\mathcal J_n(t)=0\ \right]
\quad\Longrightarrow\quad
\mathcal J_n'(t)\mathcal G_n(t)>0
\qquad\text{whenever (LC234) holds}.
\tag{LC235}
$$

With fixed $\rho$, this sufficient degree has order
$T^2\log^2T[1+\log\log T]^2$ up to unevaluated source constants,
rather than the fixed height power needed by the absolute-value
low-order envelope. The signed Taylor moments are what remove its
$e^{Cr}$ local loss; no improvement to the published mesh theorem
or root-order theorem is needed. This pays a larger conditional
height range but still falls short of the complete moving band
$t\asymp n/\log n$.

Replace $r$ in the initial degree condition by $C_0L$ before testing
an actual bad node. Then (LC234), $t=T^2$,
$\mathcal J_n(t)=0$ and $\mathcal J_n'(t)\mathcal G_n(t)\le0$
force an actual off-line source zero in that closed $4\rho$ disc
by contraposition. This is an existence conclusion, not a positive
lower bound on off-line distance or a complex-root trajectory.
The source-realness premises, all-height coverage, first-defect
closure remain unresolved. No unconditional height-uniform RH margin is claimed.

## Freeze at the source-circle center before transporting the actual node

The exponential-tilt identity (LC202), its signed generating-family
application (LC226)--(LC229), and the source and model bounds in
(LC209)--(LC235) are reused. The original $F$, coefficient shift zero,
$\mathscr T_n$, $\mathcal J_n$, $\mathcal G_n$ and the explicit
closed-$4\rho$-disc source-realness premise remain unchanged.
This source-specific application removes a linear-drift normalization
condition; it introduces no new generic exponential-tilt theorem.
It is ordinary analysis, with no Lean, numerical-constant or
originality certification.

The earlier tangent was fixed at its transported node $c_i$.
Instead fix it at the center of the source circle. The exponential
factor can then be removed exactly, before any endpoint, derivative
or adjacent-response estimate. Its amplitude need not be compared
with the source amplitude by a fixed constant.

### The source-to-node chart needs only $\nu$ proportional to $L$

Keep $B,K,R,\tau,\sigma,L,\nu$ from (LC212), (LC221).
For real $x$ in $[\tau-R/2,\tau+R/2]$ define

$$
b(x)=A'(x)/A(x),\qquad
h(x)=\frac{x}{1-b(x)x/n}.
\tag{LC236}
$$

For $\nu\ge C L$ with a sufficiently large fixed source constant,
$B\tau/n\le CL\rho/(T\nu)$ and $K\sigma^2\le CL/\nu$ are small.
The denominator is positive, and direct differentiation gives

$$
h'(x)=\frac{1+b'(x)x^2/n}{(1-b(x)x/n)^2}\in[1/2,2],
\qquad
|h(x)-x|\le CB\sigma^2\le CT\rho L/\nu.
\tag{LC237}
$$

Enlarge $C$ so the last displacement is at most $R/100$.
Then the chart covers all $|t-\tau|\le R/16$ and its inverse lies
in $|x-\tau|\le R/8$. These conditions do not require $B\sigma$
to be small; $B\sigma=O(L/\sqrt\nu)$ may grow.

For every selected model root $\beta_i\in[\tau-R/4,\tau+R/4]$,
put $b_i=b(\beta_i)$, $a_i=A(\beta_i)$, and

$$
g_i(z)=\frac{A(z)}{a_i e^{b_i(z-\beta_i)}},\qquad
W_i=Qg_i,\qquad
\widehat J_i=\mathscr T_n W_i,\qquad
\widehat G_i=\mathscr T_n W_i',\qquad
h_i(x)=\frac{x}{1-b_ix/n}.
\tag{LC238}
$$

The quotient $A=F/Q$ is entire after removal of the selected zeros,
so $W_i=e^{-b_i(z-\beta_i)}F/a_i$ is entire. Its definition is an
auxiliary exact factorization of the original source. Here
$g_i(\beta_i)=1$, $g_i'(\beta_i)=0$.
The node center is $t_i=h(\beta_i)=h_i(\beta_i)$.
All $a_i,b_i,\beta_i$ are frozen when the auxiliary functions are
differentiated.

### Transport all three responses before taking any absolute value

For fixed $i$, set $d_i(t)=1+b_it/n$,
$y_i(t)=t/d_i(t)$ and $E_i(t)=e^{-b_i\beta_i}d_i(t)^n$.
The exact tilt already established in (LC202), applied to $W_i$,
gives

$$
\begin{aligned}
\mathcal J_n(t)&=a_iE_i(t)\widehat J_i(y_i(t)),\\
\mathcal J_n'(t)&=a_iE_i(t)
 \left[\frac{b_i}{d_i(t)}\widehat J_i(y_i(t))
       +\frac{\widehat J_i'(y_i(t))}{d_i(t)^2}\right],\\
\mathcal G_n(t)&=a_iE_i(t)
 \left[b_i\widehat J_i(y_i(t))+\widehat G_i(y_i(t))\right].
\end{aligned}
\tag{LC239}
$$

The derivative is taken with fixed tangent parameters.
On this chart $d_i>0$ and $E_i>0$, regardless of the size of
$B\sigma$. At an actual original node the two extra multiples of
$\widehat J_i$ vanish exactly. Consequently

$$
\mathcal J_n(t)=0
\quad\Longrightarrow\quad
\mathcal J_n'(t)\mathcal G_n(t)
=\frac{a_i^2E_i(t)^2}{d_i(t)^2}
  \widehat J_i'(y_i(t))\widehat G_i(y_i(t)).
\tag{LC240}
$$

Thus the sign task and repeated-node exclusion can be paid in the
source coordinate without estimating the size of $E_i$.
No assertion that a moving choice of tangent commutes with
differentiation is used.

### Reuse the signed factor budget with zero linear drift

Take $P=(r+1)[1+\log(r+2)]^2$ and
$q=c_*\sigma/\sqrt P$, as in (LC221)--(LC222).
For $r\ge1$ put $J_i=[\beta_i-4q,\beta_i+4q]$ and
$I_i=h_i(J_i)$. The same harmonic product and bounded residues
supply

$$
|H|\ge cD_iq\ \text{at both endpoints of }J_i,\qquad
|H'|,|V|\ge cD_i,\quad H'V>0\ \text{on }J_i.
\tag{LC241}
$$

Since $t_i=h(\beta_i)$ and $h'\ge1/2$, the centers retain the
model mesh up to a fixed factor. Also $h_i'$ is bounded above
and below on its interval. Choosing $c_*$ sufficiently small makes
the $I_i$ disjoint and inside the source chart.

The expansion of $g_i$ about $\beta_i$ uses exactly (LC223)--(LC225):
$R_A=aT\rho/\sqrt L$, $U=R_A/\sigma$, $N=\lceil D(r+1)\rceil$,
$|[ (z-\beta_i)^m ]g_i|\le CKR_A^{2-m}$ for $m\ge2$.
The exact signed moments (LC228)--(LC229) now have tangent parameters
$a=1$, $b=0$, $c=\beta_i$ and query variable $x\in J_i$.
Therefore their proof requires no condition on the original $B\sigma$.
Its local contribution and the high remainder are again bounded by
$CK\sigma^2P$, once $n\ge CN$ and $U^2\ge CP$.
The intermediate source arc is bounded by
$|W_i(z)|\le|Q(z)|e^{K|z-\beta_i|^2/2}$.
The entire model Taylor-polynomial tail uses the coefficient bound
(LC231). Both tails cost $C\exp[-c\nu/L+Cr]$.
There is no linear exponential left in either auxiliary model.

On the complete remote source arc the auxiliary source instead obeys

$$
|W_i(xe^{i\theta})|
\le\frac{|F(xe^{i\theta})|}{|a_i|}
 \exp\{B|x-\beta_i|+Bx(1-\cos\theta)\}.
\tag{LC242}
$$

This retains the whole original source. The term $Bx\theta^2/2$
is absorbed into the kernel Gaussian since $B\tau/n$ is small.
The constant term on $J_i$ costs
$CBq\le CL/(\sqrt\nu\sqrt P)$; it is not discarded.
The original source's linear angular growth and the independent
factor floor are still paid as in (LC232).
The three exact weights, including the $n+1$ adjacent offset,
apply to the same auxiliary remainder $W_i-QP_{N,i}$.
Thus

$$
\begin{aligned}
\max\left\{
\frac{\|\widehat J_i-H\|_{J_i}}{D_iq},
\frac{\|\widehat J_i'-H'\|_{J_i}}{D_i},
\frac{\|\widehat G_i-V\|_{J_i}}{D_i}
\right\}
\le{}&\frac{CLP}{\nu}+Ce^{-c\nu/L+Cr}\\
&+C\exp\!\left[-c\nu+C\left\{
 r+L(1+\log(1/\rho))+r\log(2+\nu)
 +\frac{\rho^2L^2}{\nu}+\frac{L}{\sqrt\nu\sqrt P}
\right\}\right].
\end{aligned}
\tag{LC243}
$$

The assumptions here are $n\ge CN$, $\nu\ge CL$ and
$U^2\ge CP$; no $B\sigma$ smallness or source derivative floor
has been used. If the bound is a sufficiently small fixed constant,
$\widehat J_i$ has exactly one simple real node in $J_i$, and
$\widehat J_i'\widehat G_i>0$ there by (LC241).
Equation (LC240) transports the same conclusion to $I_i$.

### Query-centered exclusion retains every actual central real node

For a central original query $t$, let $x=h^{-1}(t)$, freeze
$b=b(x)$, $a=A(x)$ at this physical source coordinate, and set
$g_x(z)=A(z)/(a e^{b(z-x)})$.
The value identity (LC239) uses $y(t)=x$ and
$\widehat J_x=\mathscr T_n(Qg_x)$.
This is only a pointwise value comparison; no moving tangent is
differentiated.
If $\operatorname{dist}(x,\{\beta_i\})\ge q$, the reciprocal-root
sum and the direct full-circle $Q/H(x)$ product comparison proved
following (LC233) apply at this $x$. The signed factor sum, high
remainder, intermediate arc and entire polynomial-model tail have
the same relative value bounds as (LC243).
For the remote source (LC242) its constant term is now zero because
the circle center and tangent center are both $x$.
The factorial floor for $|H(x)|$ is unchanged. Hence such a query
cannot be an original node when (LC243) is below $1/2$.

Every remaining actual central node has $|x-\beta_i|<q$ for a
selected central root. Its center is $t_i=h(\beta_i)$, so
$|t-t_i|\le2q$ by (LC237). More explicitly

$$
|h(x)-h_i(x)|\le C\sigma^2K|x-\beta_i|,
\tag{LC244}
$$

using $|b(x)-b_i|\le K|x-\beta_i|$ and the two bounded
denominators. Thus $t=h(x)$ lies inside the image $I_i=h_i(J_i)$
when $K\sigma^2$ is small: the inverse $y_i$ has bounded derivative,
so $|y_i(t)-\beta_i|<4q$.
This places every actual central node in its certified interval.
For $r=1$, the same statements use the empty other-root product.
For $r=0$ use $H=Q=1$ and the nonzero query model; the relative
value bound excludes all central actual nodes without a mesh or $D_i$.

### A source-count-adaptive sufficient degree

A sufficiently large fixed source constant $C_4$ pays every initial
condition and every term of (LC243) when

$$
n\ge C_4(r+1),\qquad
\nu\ge C_4\left[
 L(r+1)[1+\log(r+2)]^2+L(1+\log(1/\rho))\right].
\tag{LC245}
$$

The first term pays the signed local error, $U^2\ge CP$, the
intermediate exponent and all finite Taylor-order conditions.
It implies $\nu\ge CL$, so it pays chart clearance and
$K\sigma^2$, $B\tau/n$ smallness.
For the remote exponent use
$r\log(2+\nu)\le\eta\nu+C_\eta r\log(2+r)$.
Its last term is dominated by $LP$; the independent factor floor
is paid by the second term of (LC245).
Also $\rho^2L^2/\nu\le CL/P$ and
$L/(\sqrt\nu\sqrt P)\le C\sqrt L/P$; both are absorbed by
$-c\nu$ after enlarging $C_4$.
All bounds remain controlled for every larger degree, rather than
only at the threshold. Under the explicitly unchanged local
all-critical-source premise, they therefore give

$$
\left[\ |t-T^2|\le T\rho/64,\quad\mathcal J_n(t)=0\ \right]
\quad\Longrightarrow\quad
\mathcal J_n'(t)\mathcal G_n(t)>0
\qquad\text{whenever (LC245) holds}.
\tag{LC246}
$$

For independently bounded $r\le\bar r$, this sufficient degree,
with fixed $\rho$, has order $T^2\log T$, with constants depending
on $\bar r$ and $\rho$. More generally (LC245) keeps the actual
source count in the budget. No uniform bounded source count is
asserted at all heights or supplied by the local realness premise.
An independently certified upper bound for all source multiplicities
in the disc may replace $r$ before a bad-node inverse test.
The universal count $r\le C_0L$ recovers the earlier worst-case
$T^2\log^2T[1+\log\log T]^2$ sufficient order.

The linear-drift cost is therefore removable by exact source-centered
transport. The growing-cluster curvature cost $K\sigma^2P$ remains.
it has not been removed by renaming the auxiliary source or by
bounding $E_i$. A quadratic or more accurate local model would still
need its own actual-node margins, all-response finite extraction
comparison, complete tails and query exclusion.
The whole unpaid moving band, source-realness certification,
first-defect closure remain unresolved. This application asserts no global Jensen-root
matching or numerical degree.


## A quadratic tangent leaves a distinct same-source high-order obligation

The source-centered budget (LC245) removes the unnecessary linear-drift
normalization condition. For growing clusters, its remaining curvature
cost suggests incorporating a quadratic source factor into the local
model. The exact Gaussian identity needed for that model already exists;
it does not control the actual source's higher-order factor.
The following application and countermodel distinguish those obligations.
They are ordinary analysis without Lean, numerical-constant or originality
certification, and do not assert a counterexample to RH or to actual-node
positivity of the original $\Xi$ source.

### Reuse the published quadratic identity with its actual coordinates

Hall--Ho--Jalowy--Kabluchko,
[*The heat flow, GAF, and $SL(2,\mathbb R)$*, arXiv:2304.06665v2](https://arxiv.org/html/2304.06665v2),
Proposition 2.8, equation (2.13), gives the exponential-quadratic
conjugacy for the heat operator. Its hypothesis is a finite order-two
type bound (2.2), with heat time less than
$1/(2\sigma_0+|a|)$. A polynomial has type $\sigma_0=0$, so for
real $a,b$, $h>0$, $|a|h<1$, the cited theorem applies directly.
With $x=t-c$, $\widetilde Q(x)=Q(c+x)$, put

$$
\begin{aligned}
\mathcal H_h&=e^{-hD^2/2},\qquad d=1+ah>0,\qquad v=h/d,\qquad
 y=(x-bh)/d,\\
P(y)&=\mathcal H_v\widetilde Q(y),\\
E(x)&=\frac{A(c)}{\sqrt d}
 \exp\!\left(\frac{ax^2+2bx-hb^2}{2d}\right).
\end{aligned}
\tag{LC247}
$$

For the frozen model
$f(c+x)=A(c)e^{bx+ax^2/2}\widetilde Q(x)$, that published identity
states $\mathcal H_hf(c+x)=E(x)P(y)$.
Its amplitude, effective heat time and physical coordinates must all
be transported. In particular $E(0)/A(c)=d^{-1/2}e^{-hb^2/(2d)}$.
If the polynomial $P$ has a simple root $\beta_i$, the corresponding
physical model node and its derivative are

$$
t_i=c+bh+d\beta_i,\qquad
(\mathcal H_hf)'(t_i)=E(t_i-c)P'(\beta_i)/d.
\tag{LC248}
$$

The heat operator commutes with differentiation, so its adjacent
response equals this same derivative. The physical separation is
$d|\beta_i-\beta_j|$, not just the separation in the $y$ coordinate.
These are direct parameter applications of the cited formula;
no generic heat-flow theorem is reproved or presented as new.
They do not imply global hyperbolicity of the finite Jensen extraction:
for instance $\mathscr T_2(e^{az^2/2})=1+az^2/4$ has nonreal roots
when $a>0$.

For the actual $F$, a comparison with this Gaussian model splits into

$$
\begin{aligned}
\mathcal R_nF-\mathcal R_{\rm G}f
&=\mathcal R_n(F-f)+(\mathcal R_nf-\mathcal R_{\rm G}f),\\
\mathcal R_nu&=(\mathscr T_nu,D\mathscr T_nu,\mathscr T_nDu),\qquad
\mathcal R_{\rm G}f=(\mathcal H_hf,D\mathcal H_hf,D\mathcal H_hf).
\end{aligned}
\tag{LC249}
$$

The second term is a finite-operator/Gaussian comparison.
The first is the original source's tangent remainder, with its own
signed low terms and complete tails. Paying the second term cannot
remove the first. The countermodel below makes the first term large
in the proposed derivative-product units, even with no linear or
quadratic source drift.

### A locally real cluster with zero quadratic jet

Fix $\rho=1/64$ and $C_*>0$. Let $T\to\infty$,
$L=\log(T+2)$, and let $r$ be odd with $r/L\to\epsilon>0$,
where $\epsilon$ is small enough for $r\le C_0L$.
Put $c=T^2$, $R=T\rho/4$,
$n=\lceil C_*T^2L/\rho^2\rceil$,
$\sigma=c/\sqrt n$, $\nu=n\rho^2/T^2$, and

$$
D_0=16T\rho=64R,\qquad
Q_*(z)=(z-c)^r,\qquad
A_*(z)=\left[1+\frac{(z-c)^4}{D_0^4}\right]^r,
\qquad F_*=A_*Q_*.
\tag{LC250}
$$

On $|z-c|\le R$, with $w=z-c$, the factor is zero-free and

$$
\begin{aligned}
|A_*(z)|&\ge(1-64^{-4})^r,\\
A_*'/A_*&=\frac{4rw^3}{D_0^4+w^4},\\
(\log A_*)''&=\frac{12rw^2}{D_0^4+w^4}
             -\frac{16rw^6}{(D_0^4+w^4)^2}.
\end{aligned}
\tag{LC251}
$$

The two derivatives have the same upper orders
$CL/(T\rho)$ and $CL/(T^2\rho^2)$ as (LC212), and the first
line is an independent nonvanishing floor. At the center,
$A_*(c)=1$ and $(\log A_*)'(c)=(\log A_*)''(c)=0$.
Thus its quadratic tangent is exactly $Q_*$.
All zeros of $A_*$ lie at distance $D_0$ from $c$.
Under the original map $z=-(s-1/2)^2$, points
$s=1/2+iT+u$, $|u|\le4\rho$, satisfy
$|z-c|\le8T\rho+16\rho^2<D_0$ for large $T$.
The closed source disc therefore contains only the central critical-line
zero, with multiplicity $r$; the extra nonreal zeros are outside it.
This verifies the actual local zero geometry instead of stipulating
it for an unrelated formal factor.

This family is a countermodel to an inference from just the displayed
local factor data. It is not the original $\Xi$, its theta kernel,
or a certificate of the original complete remote-source envelope.
Multiplying both $F_*$ and its model by a nonzero real scalar leaves
all relative derivative comparisons below unchanged. A scalar amplitude
floor alone therefore cannot remedy this local obstruction.

### The signed Gaussian derivative already has exponential amplification

Set $M=\mathcal H_{\sigma^2}Q_*$.
The classical probabilists' Hermite polynomial normalization used in
(LC24)--(LC26) gives
$\mathcal H_{\sigma^2}(z-c)^m
=\sigma^m\operatorname{He}_m((z-c)/\sigma)$.
Since $r$ is odd, $c$ is a simple model root and
$M'(c)=\sigma^{r-1}\operatorname{He}_r'(0)\ne0$.
Expand the finite polynomial $F_*$ from (LC250).
The exact Hermite coefficients at zero give

$$
\begin{aligned}
\frac{\operatorname{He}_{r+4j}'(0)}{\operatorname{He}_r'(0)}
 &=\prod_{k=1}^{2j}(r+2k)>0,\\
\frac{(\mathcal H_{\sigma^2}F_*)'(c)}{M'(c)}
 &=\sum_{j=0}^r\binom rj
   \left(\frac\sigma{D_0}\right)^{4j}
   \prod_{k=1}^{2j}(r+2k)
 \ge\left(1+\frac{\sigma^4r^2}{D_0^4}\right)^r.
\end{aligned}
\tag{LC252}
$$

All summands have the same sign; this is an actual signed response,
not an absolute-contour upper bound. Now
$\sigma^4r^2/D_0^4=r^2/(16^4\nu^2)
\to\epsilon^2/(16^4C_*^2)>0$.
The ratio in (LC252) grows at least exponentially in $r$.
The Gaussian model derivative floor $|M'(c)|$ thus fails to normalize
the original-source derivative remainder to a small quantity at
$\nu\asymp C_*L$, even though the quadratic jet is zero.
The fourth-order logarithmic coefficient is $r/D_0^4$;
on the cluster scale $\sigma\sqrt r$ its magnitude is
$\sigma^4r^3/D_0^4\asymp L$, not a vanishing quantity.

### The same obstruction survives the complete finite extraction

Write $p_m(z)=(z-c)^m$. The already established exact exponential
extraction gives
$\sum_m\mathscr T_np_m(t)u^m/m!=e^{-cu}(1+tu/n)^n$.
Set $w=\sigma u$ and differentiate with all parameters fixed.
The two complete finite response generators at $t=c$ are

$$
\begin{aligned}
\sum_{m\ge0}\frac{(\mathscr T_np_m)'(c)}{\sigma^{m-1}}
 \frac{w^m}{m!}
 &=w e^{-\sqrt n w}(1+w/\sqrt n)^{n-1},\\
\sum_{m\ge0}\frac{\mathscr T_n(p_m')(c)}{\sigma^{m-1}}
 \frac{w^m}{m!}
 &=w e^{-\sqrt n w}(1+w/\sqrt n)^n.
\end{aligned}
\tag{LC253}
$$

Uniformly over the odd $1\le m\le5r$, these imply

$$
(\mathscr T_np_m)'(c),\quad \mathscr T_n(p_m')(c)
=\sigma^{m-1}\operatorname{He}_m'(0)
       [1+O(r^2/\sqrt n)].
\tag{LC254}
$$

For completeness this is a coefficient estimate at a fixed center,
not a general growing-degree Charlier theorem. For $m>1$ let
$k=m-1$, which is even, and use the Cauchy circle $|w|=\sqrt k$.
For $\ell=0,1$,
$-\sqrt n w+(n-\ell)\log(1+w/\sqrt n)
=-w^2/2+O(k^{3/2}/\sqrt n)$ uniformly on that circle.
The error is small because $r^3/n\to0$.
The exact comparison coefficient is
$[w^k]e^{-w^2/2}=(-1)^{k/2}/(2^{k/2}(k/2)!)$.
Cauchy's bound on the difference is
$k^{-k/2}e^{k/2}O(k^{3/2}/\sqrt n)$.
Dividing by the exact coefficient and applying Stirling increases
this by only $O(\sqrt k)$, proving $O(k^2/\sqrt n)$.
The case $m=1$ is exact. These bounds are uniform across all
$r+4j$, $0\le j\le r$, and keep their signed Hermite coefficients.

For $J_* =\mathscr T_nF_*$, $G_* =\mathscr T_nF_*'$,
linearity and the same-sign expansion (LC252) consequently give

$$
\frac{J_*'(c)}{M'(c)},\qquad\frac{G_*(c)}{M'(c)}
\ge [1-O(r^2/\sqrt n)]
 \left(1+\frac{\sigma^4r^2}{D_0^4}\right)^r
\longrightarrow+\infty.
\tag{LC255}
$$

The same conclusion holds if the denominator is replaced by the
finite-model response $(\mathscr T_nQ_*)'(c)$ or
$\mathscr T_nQ_*'(c)$, respectively, since (LC254) compares those
with $M'(c)$ by a factor tending to one.
No circle arc or source/model tail is omitted: (LC253) is an exact
finite coefficient identity. The physical center $c$ need not be a
zero of $J_*$, and its two derivative responses amplify with the same
sign. Thus (LC255) refutes only the proposed relative derivative
smallness from the listed local data, not actual-node positivity,
original-source RH, or the finite source-centered budget (LC245).

The remaining route must use additional structure of the same original
$\Xi$ factor, or absorb its signed high-order contributions into a
common nonvanishing response amplitude with controlled variation.
A standalone finite/Gaussian comparison for the quadratic tangent
would leave the first term of (LC249) unpaid.
That same-source amplitude construction, growing-cluster actual-node
margins and query exclusion at the complete moving scale remain open.

## Same-source amplitude gives an actual node in the quartic obstruction

The obstruction (LC250)--(LC255) concerns small error measured against a
quadratic tangent. It leaves the actual-node sign unanswered.
For that same finite source, the signed contributions can instead be
kept in one common derivative amplitude. This application reuses the
complete finite generators (LC253) and the classical Hermite coefficients
already used in (LC252)--(LC254). The additional estimate is uniform on
a neighborhood and produces an actual finite node; it is not another
generic heat identity or a claim of a new published theorem.
The argument is ordinary analysis without Lean, numerical-constant or
originality certification.

### Keep all contributions of one odd congruence class

Let $r\ge1$ be odd, $c>0$, let $n$ be a positive integer with
$n\ge M=r+4J$, and take a finite source

$$
\begin{aligned}
P(z)&=\sum_{j=0}^J a_j(z-c)^{m_j},\qquad m_j=r+4j,\\
a_j&\ge0,\qquad \sum_j a_j>0,\qquad \sigma=c/\sqrt n,\\
J_P&=\mathscr T_nP,\qquad G_P=\mathscr T_nP',\\
\mathcal D_P&=\sum_j a_j\sigma^{m_j-1}\operatorname{He}_{m_j}'(0).
\end{aligned}
\tag{LC256}
$$

All $\operatorname{He}_{m_j}'(0)$ have sign $(-1)^{(r-1)/2}$.
Consequently $|\mathcal D_P|$ equals the sum of the moduli of its
summands and is strictly positive. The coefficients may depend on
$c,n,M$; none of the following constants depends on them.
This amplitude uses the entire finite source, not its quadratic jet.

Fix $\eta=1/4$ and write $t=c+\sigma v$ with
$|v|\le\eta/\sqrt M$. The interval is positive.
For odd $m=2k+1$ put $Z_m(v)=\operatorname{He}_m(v)/
\operatorname{He}_m'(0)$. The already used Hermite coefficient formula
and its derivative give

$$
\begin{aligned}
Z_m'(v)&=\sum_{\ell=0}^k
 \frac{(-1)^\ell2^\ell(k)_{\underline\ell}v^{2\ell}}{(2\ell)!},\\
|Z_m'(v)-1|&\le\cosh(\sqrt{m-1}|v|)-1
 \le\cosh\eta-1<1/8,\qquad Z_m(0)=0.
\end{aligned}
\tag{LC257}
$$

Thus $\mathcal H_{\sigma^2}P$ has derivative with
$\mathcal D_P$'s sign and modulus at least $7|\mathcal D_P|/8$
on this whole interval. Its endpoint values have the respective signs
of $\pm\mathcal D_P$, with modulus at least
$7\sigma|\mathcal D_P|\eta/(8\sqrt M)$.
These margins sum same-sign source responses; they do not compare
against the unamplified tangent derivative.

### Extend the complete finite coefficient estimate to that interval

For $p_m(z)=(z-c)^m$ put
$E_{n,v}(w)=e^{-\sqrt n w}(1+w/\sqrt n+vw/n)^n$.
The exact generating identity behind (LC253), now evaluated at $t$, is

$$
\begin{aligned}
\sum_m\frac{\mathscr T_np_m(t)}{\sigma^m}\frac{w^m}{m!}
 &=E_{n,v}(w),\\
\sum_m\frac{(\mathscr T_np_m)'(t)}{\sigma^{m-1}}\frac{w^m}{m!}
 &=w e^{-\sqrt n w}(1+w/\sqrt n+vw/n)^{n-1},\\
\sum_m\frac{\mathscr T_np_m'(t)}{\sigma^{m-1}}\frac{w^m}{m!}
 &=w E_{n,v}(w).
\end{aligned}
\tag{LC258}
$$

For every odd $3\le m\le M$, use the Cauchy circle
$|w|=\sqrt k$, $k=m-1$. Uniformly in this $v$ interval and
$\ell=0,1$,
$-\sqrt n w+(n-\ell)\log(1+w/\sqrt n+vw/n)
=vw-w^2/2+O(m^{3/2}/\sqrt n)$.
Under $M^2/\sqrt n$ sufficiently small, the logarithm has its analytic
branch on the disc and the error tends uniformly to zero.
The Gaussian modulus on the circle is at most $e^{k/2+\eta}$.
Cauchy's coefficient bound, divided by the exact normalization
$|\operatorname{He}_m'(0)|=m!/[2^{k/2}(k/2)!]$, gives

$$
\begin{aligned}
\frac{|\mathscr T_np_m(t)/\sigma^m-\operatorname{He}_m(v)|}
 {|\operatorname{He}_m'(0)|}
 &\le C m^{3/2}/\sqrt n,\\
\frac{|(\mathscr T_np_m)'(t)/\sigma^{m-1}-\operatorname{He}_m'(v)|}
 {|\operatorname{He}_m'(0)|}
 &\le C m^2/\sqrt n,\\
\frac{|\mathscr T_np_m'(t)/\sigma^{m-1}-\operatorname{He}_m'(v)|}
 {|\operatorname{He}_m'(0)|}
 &\le C m^2/\sqrt n.
\end{aligned}
\tag{LC259}
$$

For the value, the coefficient normalization costs only
$2^{k/2}(k/2)!k^{-(k+1)/2}e^{k/2}=O(1)$.
For either derivative the extra $w$ raises that cost to $O(\sqrt k)$,
as in (LC254). There is no exponential comparison loss.
All three formulas are exact at $m=1$.
No source or model arc is removed; these are complete polynomial
coefficients, including the original derivative and adjacent response.

### The normalization now pays endpoint and actual-node margins

Sum (LC259) with the coefficients in (LC256). Sign coherence gives

$$
\begin{aligned}
|J_P-\mathcal H_{\sigma^2}P|
 &\le C\sigma|\mathcal D_P|M^{3/2}/\sqrt n,\\
|J_P'-(\mathcal H_{\sigma^2}P)'|
 +|G_P-(\mathcal H_{\sigma^2}P)'|
 &\le C|\mathcal D_P|M^2/\sqrt n.
\end{aligned}
\tag{LC260}
$$

There is a sufficiently small absolute $c_\eta>0$ such that
$M^2/\sqrt n\le c_\eta$ makes the value error smaller than both
endpoint margins and makes each response error at most
$|\mathcal D_P|/8$. The derivative and adjacent response then have
$\mathcal D_P$'s sign and modulus at least $3|\mathcal D_P|/4$
on the entire interval. The endpoint signs and strict monotonicity
therefore supply exactly one actual real simple $J_P$ node $t_*$ there,
with

$$
\begin{aligned}
J_P'(t_*)G_P(t_*)&\ge9|\mathcal D_P|^2/16>0,\\
|t_*-c|&\le C\sigma M^{3/2}/\sqrt n.
\end{aligned}
\tag{LC261}
$$

The displacement follows from the value error at $c$ and the same
nonzero derivative bound. The assertion is about this central interval;
it makes no claim about the remaining roots or all degrees.

For the actual quartic family (LC250), take
$a_j=\binom rjD_0^{-4j}$ and $M=5r$. At fixed $\rho$, with
$r\sim\epsilon\log T$ and $n\sim C_*T^2\log T/\rho^2$,
$M^2/\sqrt n=O(\log^{3/2}T/T)\to0$.
Thus (LC261) applies for all sufficiently large $T$.
The interval lies inside $|t-c|\le T\rho/64$ eventually, since
$\sigma\eta/(\sqrt M T\rho)=\eta/\sqrt{\nu M}\to0$.
Meanwhile (LC252) gives
$|\mathcal D_P|/|\sigma^{r-1}\operatorname{He}_r'(0)|\to\infty$
at least exponentially in $r$.
The same source therefore has a strict actual-node positive margin
even while its tangent-normalized derivative error grows exponentially.
This does not weaken the earlier obstruction: it answers a different,
stronger node question with a different independently nonzero amplitude.

The restricted nonnegative coefficients in one odd congruence class
are the load-bearing source structure. They have not been established
for the original $\Xi$ factor. Its mixed parity and opposite-congruence
contributions, infinite remainder and complete source tails still need
joint signed control, with a nonzero shared response amplitude and
coverage of every actual node in the full moving band.
Local $B,K$ bounds alone do not supply those properties.
This finite-model application certifies neither original-source local
realness at every height, global Jensen hyperbolicity, RH nor strict
Robin for every integer $H>5040$.


## Retain absolute exterior-zero mass from the original source count

The local logarithmic curvature in (LC204)--(LC205) is a signed
complex sum. It need not measure the exterior zeros' total influence.
The complete fixed-source count in (LC180) supplies an additional
initial estimate without assuming that the exterior zeros are real.
This is a source-specific application of the existing count and
canonical-product suppliers, not a new zero-count theorem. The
estimates below are ordinary analysis without Lean or originality
certification; their propagation to actual finite nodes remains open.

Retain $T\ge32$, $L=\log(T+2)$, $0<\rho\le1/8$, $c=T^2$,
$R=T\rho/4$, a positive integer $n$, $\sigma=c/\sqrt n$ and
$\nu=n\rho^2/T^2$. Use the same conditional local premise as (LC204): every source zero
in the closed radius-$4\rho$ disc about $1/2+iT$ is critical, and
$Q$ removes all of them with their full multiplicities. Set $A=F/Q$.
Every sum below counts multiplicities and includes every exterior
zero of the unchanged entire source $F$.

### Use the full count before taking an absolute value

Represent a zero $\zeta$ of $F$ by $\zeta=t_\zeta^2$, where
$t_\zeta=\gamma+i\eta$, $\gamma>0$ and $|\eta|<1/2$.
This selects the positive-ordinate source zero once, rather than
counting both square-root signs. On $|z-c|\le R$ take the local
square root $t_z$ with positive real part. Then

$$
|t_z-T|\le\rho/4,\qquad
|z-\zeta|=|t_z-t_\zeta|\,|t_z+t_\zeta|,
\qquad |t_z+t_\zeta|\ge T-\rho/4+\gamma.
\tag{LC262}
$$

Every unremoved source zero has $|t_\zeta-T|>4\rho$, hence its
distance from this working $z$ disc is at least $3T\rho$.
The upper-count argument of (LC180) applies at every height
$u\ge32$: it uses the Euler-anchored normalization at $2+iu$,
not the conditional existence of an off-line zero. It gives
$O(\log(u+2))$ zeros in each fixed unit-height window. Fixed low
heights contribute a finite constant. Summing those same window
counts also gives $N(U)=O(U\log(U+2))$.

For $|\gamma-T|\le2$, the complete count is $O(L)$ and the
clearance just obtained gives $CL/(T^2\rho^2)$. For comparable
heights $T/2\le\gamma\le2T$ outside that near window, (LC262)
gives $|z-\zeta|\ge c_1T|\gamma-T|$; the unit windows sum to
$CLT^{-2}\sum_{k\ge1}k^{-2}$. Zeros below $T/2$ cost
$O(L/T^3)$, using $N(T/2)=O(TL)$ and distance $\gg T^2$.
Those above $2T$ cost the same order by summing
$O(\log(k+2))k^{-4}$ over $k\ge2T$. Consequently

$$
\mathcal K_{\rm abs}:=
\sup_{|z-c|\le R}
\sum_{\zeta\in Z(F)\setminus Z(Q)}\frac1{|z-\zeta|^2}
\le \frac{C_{\rm abs}L}{T^2\rho^2},\qquad
\sigma^2\mathcal K_{\rm abs}\le C_{\rm abs}\frac L\nu.
\tag{LC263}
$$

The constants depend on the fixed original source and windows,
not on $n$, $\rho$, the selected multiplicities or their spacings.
All exterior-zero sums are absolute. In particular, at
$\nu\sim C_*L$, their scaled mass has limsup at most
$C_{\rm abs}/C_*$; it can be made small by choosing a sufficiently
large fixed degree constant. This is an initial-source estimate, not an evolving-zero
or extracted-response estimate.

### What this mass supplies to every higher logarithmic jet

The source's order-$1/2$ square shadow is already recorded in
[the Jensen supplier](../Zeros/osullivan2021modifiedjensen.md).
Reuse the classical genus-zero canonical product; no new
factorization theorem is asserted. Removing the finite factor $Q$
leaves the exterior-zero product. The finite partial-fraction and
central-moment identities are already present in
`D5/S3/Analytic/FiniteGenusZeroMomentExpansion`; they are not new
formalization targets. The infinite convergence and source estimate
here are ordinary analytical obligations. With $D=3T\rho$,
$b=A'(c)/A(c)$ and $\kappa_c=\sum_{\rm ext}|c-\zeta|^{-2}$,
termwise logarithmic differentiation gives

$$
\left|(\log A)^{(k)}(c)\right|
\le (k-1)!\frac{\kappa_c}{D^{k-2}}
\quad(k\ge2),\qquad \kappa_c\le\mathcal K_{\rm abs}.
\tag{LC264}
$$

Indeed the exact derivative is
$(-1)^{k-1}(k-1)!\sum_{\rm ext}(c-\zeta)^{-k}$.
The canonical product converges locally, and these differentiated
sums converge absolutely. In the disc $|w|<D$, use the analytic
logarithm equal to zero at $w=0$. The same exterior factors yield

$$
\begin{aligned}
\log\frac{A(c+w)}{A(c)}-bw
 &=\sum_{\rm ext}\left[
 \log\left(1+\frac{w}{c-\zeta}\right)
                   -\frac{w}{c-\zeta}\right],\\
\left|\log\frac{A(c+w)}{A(c)}-bw\right|
 &\le \frac{\kappa_c|w|^2}{2(1-|w|/D)}.
\end{aligned}
\tag{LC265}
$$

This retains absolute zero mass as well as signed jets. It does
not make the logarithmic remainder uniformly small on the cluster
scale $|w|\asymp\sigma\sqrt r$. When $|w|/D\le q<1$ with fixed
$q$, its upper order there is $r\sigma^2\mathcal K_{\rm abs}$,
which can grow with $r$; without that restriction retain the full
denominator in (LC265).

### Small absolute mass still does not repair tangent normalization

The already analysed quartic family (LC250) makes this distinction
explicit without constructing another model. Its $4r$ exterior
zeros all have distance $D_0=16T\rho$ from $c$. Thus

$$
\sigma^2\kappa_{*,c}=\frac r{64\nu},\qquad
\sigma^2\mathcal K_{*,\rm abs}
\le\frac r{64\nu}\left(\frac{64}{63}\right)^2.
\tag{LC266}
$$

Here the supremum uses the same radius $R=D_0/64$.
For $r/L\to\epsilon>0$ and $\nu\sim C_*L$, this mass can be
made smaller than any prescribed positive constant by a large
fixed $C_*$. Nevertheless, for each such fixed $C_*$ the signed
derivative ratio in (LC252) still diverges, since its lower bound is
$[1+r^2/(16^4\nu^2)]^r$. The complete finite responses and the
actual central-node conclusion keep the distinct scopes established
in (LC255)--(LC261). This observation excludes an inference from
small absolute mass to small tangent-relative derivative error;
it does not refute actual-node positivity or identify this model
with the original $\Xi$.

### Published local dynamics leave a propagation obligation

Polymath, [arXiv:1904.12438v2](https://arxiv.org/html/1904.12438v2),
Proposition 3.1 supplies the instantaneous simple-zero velocity
and Hermite splitting of a repeated zero for its original-variable
heat flow. Its repeated-zero error may depend on the multiplicity;
Proposition 3.3 additionally requires initial, terminal and whole-time
zero-free barriers. These are published suppliers, not a uniform
continuation theorem under just (LC263). Squaring the original
variable also changes the heat generator.

Höfert--Jalowy--Kabluchko,
[arXiv:2512.17808v2](https://arxiv.org/html/2512.17808v2),
Lemma 3.12 and Remark 3.13 allow complex initial roots, but their
finite heat localization radius depends on the entire polynomial
degree. It cannot be replaced by the selected local count $r$ or
applied to an infinite source by discarding its distant zeros.
Hall--Ho--Jalowy--Kabluchko's order-less-than-one instantaneous
root-velocity supplier likewise does not identify the heat operation
with $\mathscr T_n$.

The remaining task is to propagate the same original source's
absolute exterior mass and complete tails to a nonvanishing response
amplitude or direct actual-node estimate, uniformly for growing
selected multiplicity. A heat route must also pay the evolving
barriers and the finite-extraction comparison. Equations (LC263)--
(LC265) provide initial data for that task, not its solution.

## Conditional exterior nonvanishing at sufficiently large finite degree

Under the local critical-zero and complete-removal premises in (LC263),
its original-source mass bound and the drift bound in (LC205) supply a
zero-free certificate for the finite extraction of the complete exterior
factor at the sufficiently large degree specified in (LC270). This is a repo-derived
analytical application of the existing genus-zero product, coefficient
circle (LC176) and exponential tilt (LC202). These suppliers are reused,
not new factorization or depoissonization theorems. The certificate is
for $\mathscr T_nA$, not $\mathscr T_n(AQ)$; it carries neither Lean
certification nor an originality claim.

The real transport chart and empty-selection real-node exclusion were
already documented in (LC236)--(LC246). The additional application here
is the complete exterior-product estimate on the full coefficient circle
and nonvanishing throughout the actual complex target disc.

Retain every hypothesis and parameter of (LC263), in particular the
conditional critical-line premise for every zero in the closed selected
source disc and its complete removal in $Q$. Put $D=T\rho$, so the
working disc in (LC263) has radius $D/4$. The $D$ here is not the
clearance $3T\rho$ used in (LC264). All exterior zeros and their
multiplicities remain in $A=F/Q$.
For an entire function $H(z)=\sum_{k\ge0}h_kz^k$, the same finite
extraction is $\mathscr T_nH(z)=\sum_{k=0}^n(n)_{\underline k}n^{-k}h_kz^k$.
This extends the existing coefficient definition, without changing the
operator or introducing a coefficient shift.

### A global remainder pays the full coefficient circle

For $A(a)\ne0$ write
$b_a=A'(a)/A(a)$, $K_a=\sum_{\zeta\in Z(A)}|a-\zeta|^{-2}$ and
$g_a(z)=A(z)/(A(a)e^{b_a(z-a)})$.
The order-less-than-one canonical product used in (LC264) gives
$g_a(a+w)=\prod_{\zeta\in Z(A)}E(w/(a-\zeta))$, where
$E(u)=(1+u)e^{-u}$. Reuse its absolute convergence; no finite-tail
replacement is made. The elementary inequalities
$|E(u)|\le e^{|u|^2/2}$ and
$E(u)-1=-u^2\int_0^1s e^{-su}\,ds$ give

$$
|g_a(a+w)-1|
\le (\sqrt e-1)K_a|w|^2e^{K_a|w|^2/2}
\quad(w\in\mathbb C).
\tag{LC267}
$$

Indeed $s|u|\le(|u|^2+s^2)/2$ bounds the scalar remainder by
$(\sqrt e-1)|u|^2e^{|u|^2/2}$. Telescope finite products using the
bound on $|E|$, and then take their locally uniform limit.
Unlike the logarithm in (LC265), this estimate is valid even beyond
the initial zero-free disc, and so pays every arc of the exact circle.

For a positive integer $n$, put $k_a=|a|^2K_a/n$ and suppose $k_a<1$.
Apply (LC176) to the entire function $g_a$ and subtract its application
to $1$. With $c_n=n!e^n/n^n$ the complete circle gives

$$
\begin{aligned}
|\mathscr T_ng_a(a)-1|
&\le \frac{(\sqrt e-1)|a|^2K_ac_n}{\pi}
 \int_{-\pi}^{\pi}(1-\cos\theta)
 e^{-n(1-k_a)(1-\cos\theta)}\,d\theta\\
&\le C_{\rm fin}\frac{k_a}{(1-k_a)^{3/2}},\qquad
C_{\rm fin}=\frac{\pi^3(\sqrt e-1)e^{1/12}}8<3.
\end{aligned}
\tag{LC268}
$$

The last step uses
$2\theta^2/\pi^2\le1-\cos\theta\le\theta^2/2$ on this circle,
the classical Stirling upper bound $c_n\le\sqrt{2\pi n}e^{1/12}$,
and the full real Gaussian second moment. In particular $k_a\le1/16$
makes the error strictly less than $1/4$. The conclusion is uniform
for complex $a$ and retains the infinite original exterior product.

### Keep the exact drift and its nonzero amplitude

Set $d_n(a)=1-ab_a/n$ and $\Theta_n(a)=a/d_n(a)$ when $d_n(a)\ne0$.
The exponential-tilt identity (LC202), with the fixed scalar $b_a$
and entire remainder $g_a$ in place of its polynomial input, yields

$$
\mathscr T_nA(\Theta_n(a))
=A(a)e^{-ab_a}d_n(a)^{-n}(1+\epsilon_n(a)),\qquad
|\epsilon_n(a)|\le3\frac{k_a}{(1-k_a)^{3/2}}.
\tag{LC269}
$$

This substitution is an application of the same coefficient identity;
$b_a$ is held fixed inside each extraction. The large exponential
amplitude is retained exactly. For real $a$, $d_n(a)>0$ and
$k_a\le1/16$, the displayed ratio lies in $(3/4,5/4)$.
This is not a tangent-relative derivative comparison for the full source.

### Cover the actual target disc rather than only transported points

Let $C_b$ be a fixed original-source constant for
$|b_c|\le C_bL/D$ in (LC205), and let $C_{\rm abs}$ be the fixed
constant in (LC263). Take
$S=C_{\rm abs}+C_b+1$ and $C_*=32S$.
For every positive integer $n$ with $\nu\ge C_*L$, the consequence is

$$
\mathscr T_nA(t)\ne0\quad(|t-c|\le D/8),\qquad
\operatorname{sgn}\mathscr T_nA(t)=\operatorname{sgn}A(c)
\quad(t\in\mathbb R,\ |t-c|\le D/8).
\tag{LC270}
$$

Here is the source correspondence and coverage proof. On
$U=\{a:|a-c|\le D/4\}$, (LC263) gives
$K_a\le C_{\rm abs}L/D^2$. The complete differentiated product gives
$|b'_a|\le K_a$, and integration from $c$ shows
$|b_a|\le BL/D$ with $B=C_b+C_{\rm abs}/4\le S$.
With $e_0=D/(4c)=\rho/(4T)\le1/1024$, these imply

$$
k_a\le(1+e_0)^2\frac{C_{\rm abs}L}{\nu}<1/16,
\qquad
q:=\sup_U|ab_a/n|
\le\frac{(1+e_0)D}{32c}<1/4096,
\qquad
|\Theta_n(a)-a|
\le\frac{(1+e_0)^2B}{32S(1-q)}D<D/16.
\tag{LC271}
$$

The exterior clearance makes $A$ zero-free in a neighborhood of $U$;
the bound on $q$ does the same for $d_n$. Thus $\Theta_n$ is holomorphic
there, and (LC269) is nonzero at every image point.
For any actual target $|t-c|\le D/8$, on $\partial U$ one has
$|a-t|\ge D/8>|\Theta_n(a)-a|$. The classical Rouché theorem applied
to $(a-t)+(\Theta_n(a)-a)$ supplies exactly one preimage in the
interior of $U$, counting multiplicity. This proves the first part of
(LC270) at the actual target. For real $t$, reality of $A$ and uniqueness
make the preimage real. Its $d_n(a)>0$, and $A(a)$ has the sign of
$A(c)$ throughout the real diameter. The ratio following (LC269)
proves the sign assertion.

The degree condition is $n\ge C_*T^2\log(T+2)/\rho^2$, with constants
from the unchanged original source. It has no denominator involving
the initial spacing or any selected zero's derivative. The empty
selection $Q=1$ is also allowed: if the entire selected source disc
is zero-free, (LC270) certifies that $J=\mathscr T_nF$ is zero-free
on the actual smaller target disc.
The pole-removal bounds in (LC204)--(LC205) also hold for selections of
degree zero or one: their degree-at-least-two proviso concerns the
preceding cluster model, not the analytic pole-removal argument.

For a nonempty selection, (LC270) instead certifies only the extracted
complete exterior factor. Finite extraction does not commute with
factorization: $\mathscr T_n(AQ)$ is generally different from
$(\mathscr T_nA)(\mathscr T_nQ)$. Consequently this certificate alone
does not control the coupled selected roots, their actual-node responses
$J'(t)G(t)$ or the evolving exterior divisor of a heat flow. The
unpaid task is the joint finite extraction of that same $A$ and $Q$,
with all growing-multiplicity coupling terms retained. The local
critical-line premise also remains conditional. Original-source
all-node signs remain unresolved.

## Complete exterior dual responses and the exact coupled recurrence

Retain the unchanged original source, every local critical-zero and
complete-removal premise of (LC263), and every parameter of
(LC267)--(LC271). Write $S=C_{\rm abs}+C_b+1$. The following is a
repo-derived analytical extension of the existing exterior certificate.
The canonical product, finite coefficient circle and exponential tilt
are reused. No global exterior real-root assumption, Lean verification
or originality certification is supplied.

### Two derivative operations remain distinct

For the complete centered product in (LC267), differentiation of finite
products and locally uniform convergence give

$$
|g_a'(a+w)|\le\sqrt e\,K_a|w|e^{K_a|w|^2/2}.
\tag{LC272}
$$

Indeed $E'(u)=-ue^{-u}$ and
$e^{-\Re u}\le\sqrt e\,e^{|u|^2/2}$. Each differentiated term is
bounded by $\sqrt e\,|w|\,|a-\zeta|^{-2}$ times the same complete
Gaussian product majorant. Summing the absolutely convergent mass
proves the estimate without a logarithmic derivative pole at a zero.

Use the same exact coefficient circle (LC176). Its elementary Stirling
bound gives $|\mathcal K_n(\theta)|\le e\sqrt n\,
 e^{-n(1-\cos\theta)}/(2\pi)$. Put
$\sigma_a=|a|/\sqrt n$ and $k_a=\sigma_a^2K_a<1$. The first and third
absolute Gaussian moments, with (LC272) and (LC267), respectively give

$$
\begin{aligned}
|\mathscr T_n(g_a')(a)|
 &\le\frac{4K_a\sigma_a}{1-k_a},\\
|(\mathscr T_ng_a)'(a)|
 &\le\frac{7K_a\sigma_a}{(1-k_a)^2}.
\end{aligned}
\tag{LC273}
$$

For the second line use the exact integration-by-parts identity

$$
(\mathscr T_ng_a)'(a)=\frac na
\int_{-\pi}^{\pi}\mathcal K_n(\theta)(1-e^{i\theta})
\bigl(g_a(ae^{i\theta})-1\bigr)\,d\theta.
$$

The constant function contribution vanishes. The Gaussian constants
are $e\pi\sqrt e/4<4$ and
$e\pi^3(\sqrt e-1)/8<7$. All points $a$ in the source disc are nonzero.
These are two different extraction responses, not a commutation of
$\mathscr T_n$ with differentiation.

Set
$H=\mathscr T_nA$, $V=\mathscr T_nA'$,
$\ell=H'/H$, $s=V/H$ and $v(t)=t^2/n$ wherever $H\ne0$.
For a fixed $a$, keep $b_a$ fixed inside the tilt, and let
$d_a=1-ab_a/n$, $t=\Theta_n(a)$ and
$\epsilon_a=\mathscr T_ng_a(a)-1$. The exact tilt gives

$$
\begin{aligned}
s(t)&=b_a+\frac{\mathscr T_n(g_a')(a)}{1+\epsilon_a},\\
\ell(t)&=d_ab_a+d_a^2
\frac{(\mathscr T_ng_a)'(a)}{1+\epsilon_a}.
\end{aligned}
\tag{LC274}
$$

The second line differentiates the fixed-tilt identity, whose argument
is $t/(1+b_at/n)$ and whose amplitude is $(1+b_at/n)^n$.
It does not differentiate a freely moving source normalization.
For $k_a\le1/16$, (LC268) makes $|\epsilon_a|<1/4$, so

$$
|s(t)-b_a|\le6K_a\sigma_a,\quad
|\ell(t)-d_ab_a|\le12|d_a|^2K_a\sigma_a,\quad
|\chi(t)-a|\le12K_a\sigma_a^3,
\qquad \chi(t)=t-v(t)\ell(t).
\tag{LC275}
$$

For the last bound, $t-v(t)d_ab_a=a$ and
$v(t)d_a^2=a^2/n$ cancel exactly. This retains the complete amplitude
and strengthens the transported-coordinate error to
$O(DL/\nu^{3/2})$ under the existing source mass bound.

### An explicit linear budget controls both local coefficients

For $\nu\ge32SL$, reuse the complex coverage in (LC270)--(LC271).
It supplies a source preimage $|a-c|<D/4$ for every
$|t-c|\le D/8$, with $k_a<1/16$, $|d_a|<2$,
$|b_a|\le(C_b+C_{\rm abs}/4)L/D$ and
$\sigma_a\le2D/\sqrt\nu$.
With the loose explicit constant $C_1=128S$, (LC274)--(LC275) imply

$$
\begin{aligned}
|\ell(t)|+|s(t)|&\le C_1L/D
&&(|t-c|\le D/8),\\
|\ell^{(m)}(t)|+|s^{(m)}(t)|
&\le C_1m!16^mL/D^{m+1}
&&(|t-c|\le D/16,\ m\ge0).
\end{aligned}
\tag{LC276}
$$

The functions are holomorphic because $H$ is nonzero on the outer
disc. Apply the Cauchy estimate to each function on a circle of radius
$D/16$; their combined bound is the displayed one.
These constants do not depend on selected degree or initial spacing.

Put $\eta(t)=1-v(t)s'(t)$ and increase the threshold to
$\nu\ge256C_1L=32768SL$. Since $|t|\le2c$ on the inner disc,
$v(t)\le4D^2/\nu$ on its real diameter. Equation (LC276) gives
$|\chi'-1|\le68C_1L/\nu$ and
$|\eta-1|\le64C_1L/\nu$. Consequently

$$
\frac12<\chi'(t)<\frac32,\qquad
\frac12<\eta(t)<\frac32,\qquad
|\chi(t)-t|\le4C_1DL/\nu
\quad(t\in\mathbb R,\ |t-c|\le D/16).
\tag{LC277}
$$

The degree requirement is the explicit conditional threshold
$n\ge32768S\,T^2\log(T+2)/\rho^2$. It retains the source constants;
no numerical instantiation of $C_{\rm abs}$ or $C_b$ is asserted.

### The full source remains a coupled, noncommutative problem

Absorb a nonzero real scalar into $A$ and write
$Q(z)=\prod_{j=1}^r(z-\alpha_j)$, with every multiplicity retained.
The coefficient rule
$(n)_{\underline{k+1}}n^{-k-1}=(1-k/n)(n)_{\underline k}n^{-k}$
gives the exact multiplication operator
$\mathfrak L_n=t-(t^2/n)\partial_t$. Thus, for the original full source,

$$
J=\mathscr T_n(AQ)=Q(\mathfrak L_n)H,\qquad
G=\mathscr T_n((AQ)')=Q'(\mathfrak L_n)H+Q(\mathfrak L_n)V.
$$

Here $G$ extracts the source derivative; it differs from $J'$.
Conjugating $\mathfrak L_n$ by $H$ gives
$\mathcal Bf=\chi f-vf'$. Starting from $P_0=1$, $S_0=0$, define

$$
\begin{aligned}
P_j&=(\mathcal B-\alpha_j)P_{j-1},\\
S_j&=(\mathcal B-\alpha_j)S_{j-1}+\eta P_{j-1}.
\end{aligned}
\qquad
J=HP_r,\quad G=H(sP_r+S_r).
\tag{LC278}
$$

To verify the second recursion, first set $R_0=s$ and
$R_j=P_{j-1}+(\mathcal B-\alpha_j)R_{j-1}$. Source differentiation
and exact multiplication give $G=HR_r$. Then $S_j=R_j-sP_j$ and
$[\mathcal B,M_s]=-vM_{s'}$ give precisely (LC278).
This algebra is an application of the unchanged multiplier, not a new
general convolution-preservation theorem.

At every real actual node in the $H$-nonvanishing disc,
$J(t)=0$ is equivalent to $P_r(t)=0$, and

$$
J'(t)G(t)=H(t)^2P_r'(t)S_r(t).
\tag{LC279}
$$

No simplicity is assumed in this identity. At a multiple node the
right-hand side vanishes; strict positivity would also have to exclude
that case. The positive coefficients in (LC277) do not prove positivity
of $P_r'S_r$ after all $r\le C_0L$ steps. Already
$S_1=\eta$ and
$S_2=\eta(2\chi-\alpha_1-\alpha_2)-v\eta'$ expose a derivative term
with unpaid sign and slope comparison. Higher steps retain further
noncommuting derivatives.

There is also a boundary obligation: the selected source zeros have
$\alpha_j=(T+\delta_j)^2$, $|\delta_j|\le4\rho$, so only
$|\alpha_j-c|\le8D+16\rho^2$ follows. They need not all lie in the
$D/8$ exterior nonvanishing disc. A complete interlacing root chain
inside the smaller interval cannot be assumed. What remains missing
is a uniform high-order sign and boundary estimate for this exact
coupled recurrence on the actual original source. The local
all-critical premise, all-height exclusion remain unresolved.
