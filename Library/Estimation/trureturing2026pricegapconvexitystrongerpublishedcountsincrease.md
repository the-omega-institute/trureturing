---
bibkey: trureturing2026pricegapconvexitystrongerpublishedcountsincrease
authors: trureturing research synthesis
year: 2026
title: "Stronger published counts increase the ceiling-free lag payment"
doi: null
url: https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Estimation/trureturing2026pricegapconvexity.md#stronger-published-counts-increase-the-ceiling-free-lag-payment
claim: "Repository applications beginning with stronger published counts increase the ceiling-free lag payment. Each result uses the hypotheses stated in its section."
strata_touched: []
license: Apache-2.0
triage: anchor
---

# Research notes

The [source note](trureturing2026pricegapconvexity.md) carries the bibliography and statement of scope. The [earlier version](https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Estimation/trureturing2026pricegapconvexity.md#stronger-published-counts-increase-the-ceiling-free-lag-payment) records these sections in their original setting.

## Stronger published counts increase the ceiling-free lag payment

Retain BV4--BV5 and LC1--LC4's original source, complete horizon,
all full windows and every maximizing tie. The count-to-inventory
transfer below reuses LS6a's BHP lower envelope and SI2's admitted
blocks; the scalar optimization and fractional-credit rule are
exactly those already used in LC. The added consumer is a larger
lag payment in the same upper account, rather than JM7's localized
lower-margin calculation. This is a paper application of published
results, without a new prime theorem, originality claim or Lean
verification.

### Retain the incomplete block until after scalar optimization

Fix a lower coefficient $b_*>0$ and a block exponent
$1/2<\vartheta<99/100$ admitted by one of these existing suppliers:

| Published input | Fixed lower coefficient | Strict exponent condition |
|---|---|---|
| [BHP 1997, Theorem 3(I), $q=1$](../Scale/bakerharmanpintz1997goldbach.md) | $b_*<0.99$ | $\vartheta>11/20$ |
| [Guth--Maynard, Corollary 1.3, arXiv:2405.20552v2](../Analytic/guthmaynard2024largevalues.md#the-short-interval-input) | $b_*<1$ | $\vartheta>17/30$ |

The BHP statement requires one fixed sufficiently small positive
$\varepsilon$. Choose it with $11/20+\varepsilon\le\vartheta$;
blocks of length $x^\vartheta$ then satisfy its lower length bound
and eventually its upper bound $x/\log x$. For Guth--Maynard take
fixed $\varepsilon=\vartheta-17/30>0$ and forward block length
$(2B)^\vartheta$. Its centres lie in $[B,2B]$, so this length is
between the required $x^\vartheta$ and $x^{99/100}$ eventually.
No upper restriction on the complete lag $t$ by either block-length
ceiling is imposed.

At any original selected real branch, retain only primes in
$(B,A-1]$, where $A=B+t$. Their first-layer activation clocks obey
$B<p<a_{p,1}<p+1\le A$, so all their $\log p$ masses belong to
$\Delta(A)=K(A)-K(B)$. Strict endpoints and simultaneous higher
layers are preserved; every higher-layer contribution is nonnegative.
Complete backward BHP blocks, or forward Guth--Maynard blocks, cover
this prime interval except for length $O(B^\vartheta)+O(1)$.
All centres are $B(1+o_X(1))$. Each prime keeps its own logarithmic
weight, and the fixed slack below $0.99$ or $1$ pays the conversion
from the published count. The shorter-than-one-block case is covered
by $\Delta(A)\ge0$. Thus one fixed $c=c_{\vartheta,b_*}\ge1$ and
one common start give, on every original branch and tie,

$$
\Delta(A)\ge b_*[t-c(1+B^\vartheta)].
\tag{LC5}
$$

The constant and start can depend on the fixed supplier parameters;
they do not depend on an individual core or its size relative to $X$.
No $\Theta<1$ premise or global core-clock ceiling enters LC5.

Combine LC5 with $\Delta(A)\ge0$ before using LC1's scalar identity.
With $p_\vartheta=1-1/(2\vartheta)>0$, it gives

$$
\frac{t-\Delta(A)/b_*}{\sqrt B}
\le\frac{c}{\sqrt B}+c^{1/(2\vartheta)}t^{p_\vartheta}.
$$

Define the nonnegative allowance

$$
\mathsf E_X^{\vartheta,b_*}
=\frac{c^{1/(2\vartheta)}}{1+p_\vartheta}
 (t_m^{1+p_\vartheta}-t_0^{1+p_\vartheta})
+c\int_{t_0}^{t_m}\frac{dt}{\sqrt{B(t)}}.
$$

The same exact occupation identity used in LC2 yields

$$
\boxed{V_X^K\ge
 b_*[\mathsf L_X-\mathsf E_X^{\vartheta,b_*}].}
\tag{LC6}
$$

This is an additive allowance. It does not replace an uncontrolled
$o(1)\mathsf L_X$ or assume that $V_X^K/(M_XL_X)$ is bounded.

### The original scale pays the allowance on stricter parameter ranges

Substitute the unchanged $t_m\le(d/4)M_X\sqrt X$ and
$M_X=X^{1/2-\eta}\log X$ into the preceding allowance. Uniform
$B_{\min,X}\to\infty$ gives

$$
\boxed{
\frac{\mathsf E_X^{\vartheta,b_*}}{M_XL_X}
\ll_{\vartheta,b_*,d}
 X^{1/2-(1-\eta)/(2\vartheta)}
 (\log X)^{-1/(2\vartheta)}+o(M_X^{-1}).}
\tag{LC7}
$$

Consequently the allowance is $o(1)$ when the fixed exponent satisfies
$\vartheta\le1-\eta$, including equality by the negative logarithmic
power. Choose the fixed precision and exponent before taking the common
source start. The available payments are:

| Original supplied $\eta$ | Admissible fixed lower coefficient |
|---|---|
| $\eta<13/30$ | Any $0<b_*<1$ |
| $13/30\le\eta<9/20$ | Any $0<b_*<0.99$ |
| $9/20\le\eta\le19/40$ | LC1--LC4's existing $b_0=9/100$ |

Every row retains the original $1-\Theta<\eta<1/2$, including
$\Theta=1$ where allowed. The first two rows use only that same
supplied $\eta$; they do not reselect an oscillation exponent.
Neither $\eta=13/30$ in the Guth--Maynard branch nor $\eta=9/20$
in the BHP 1997 branch passes its strict supplier cut. Coefficient
$b_*=1$, coefficient $b_*=0.99$ in the BHP branch, a moving
precision $b_*(X)$ and a numerical common start are not asserted.
For $\eta>19/40$ the existing explicit allowances remain available
but are not declared negligible.

### Spend the stronger coefficient in the unchanged upper account

Keep LC3's $h_X=a-\epsilon-(800/9)\rho_X>0$ and its complete
$\mathsf T_X^\circ$, $\mathsf C_X$ and $\mathcal R_X$.
For every fixed $z\in[0,1]$, apply LC6 to only the $z$ fraction of
the same inventory credit. This gives

$$
\boxed{
\mathcal R_X\le
\frac{(c_{\rm win}-zb_*h_X)\mathsf L_X
 +\mathsf T_X^\circ-\mathsf C_X-(1-z)h_XV_X^K}{M_XL_X}
+\frac{zb_*h_X\mathsf E_X^{\vartheta,b_*}}{M_XL_X}.}
\tag{LC8}
$$

On the first two table ranges, the paid lag coefficient is therefore
exactly $zb_*h_X$, with an $o(1)$ additive error from LC7. The
$\rho_XV_X^K$ correction remains inside $h_X$; the unspent credit
is still $(1-z)h_XV_X^K$. No credit is counted twice.

Since $c_{\rm win}>1$, $b_*<1$ and $h_X<a<5/8$, the remaining
lag coefficient stays greater than $1-a>0$. The full anchored
exterior, its finite terminal remainder and the rest of the original
joint comparison remain. A larger paid coefficient does not establish
the strict upper bound below the same-source JM margin, all-integer
Robin inequality or RH.

### A separately qualified preprint count branch

The [adopted-supplier note](../Scale/bakerharmanpintz2001primegaps.md#a-newer-preprint-statement-and-the-adopted-supplier)
already records Runbo Li's versioned preprint and the absence of an
independent audit of its numerical sieve proof and integral certificates.
If the lower counts in [arXiv:2308.04458v8, Theorem 2, printed p.2](https://arxiv.org/pdf/2308.04458v8)
are taken as premises, the same LC5--LC8 consumer has the following
additional parameter branches. These are supplier-relative consequences;
they do not replace the established BHP/Guth--Maynard inputs above or
certify the preprint's proof.

| Fixed preprint parameter $s$ | Displayed lower constant $LB(s)>$ | Conservative fixed $b_*$ | Original supplied $\eta$ |
|---|---|---|---|
| $0.525$ | $0.249$ | $0<b_*<0.249$ | $\eta<0.475$ |
| $0.524$ | $0.209$ | $0<b_*<0.209$ | $\eta<0.476$ |
| $0.523$ | $0.169$ | $0<b_*<0.169$ | $\eta<0.477$ |
| $0.522$ | $0.134$ | $0<b_*<0.134$ | $\eta<0.478$ |
| $0.521$ | $0.075$ | $0<b_*<0.075$ | $\eta<0.479$ |
| $0.520$ | $0.004$ | $0<b_*<0.004$ | $\eta<0.480$ |

The source supplies counts at exponent $\vartheta=s+\delta$ for
fixed sufficiently small $\delta>0$, at sufficiently large integer
centres. First fix a table row and $b_*$, then choose such a fixed
$\delta$ with $s+\delta\le1-\eta$. This is possible in the displayed
strict $\eta$ range; no exact exponent $s$ is substituted into
Theorem 2.

Here the integer-centre restriction can be handled without assuming a
new all-real count. Start at $n_0=\lfloor A-1\rfloor$ and use complete
backward blocks with

$$
n_{j+1}=\lfloor n_j-n_j^\vartheta\rfloor\ge B.
$$

Since primes are integers,
$\pi(n_j-n_j^\vartheta)=\pi(n_{j+1})$. Thus the source counts the
disjoint prime blocks $(n_{j+1},n_j]$ exactly, with no missing or
twice-counted endpoint prime. Their geometric lengths belong to
$[n_j^\vartheta,n_j^\vartheta+1)$. The fixed slack below the displayed
lower constant pays both this length rounding and the conversion to
each prime's own $\log p$ mass: uniformly over these blocks,
$\log(n_j-n_j^\vartheta)/\log n_j\to1$ and
$n_j^\vartheta/(n_j-n_{j+1})\to1$.

Discard only the final incomplete block and the less-than-two unit
allowance between $n_0$ and $A$. They cost $O(1+B^\vartheta)$,
because $A/B\to1$. Every retained prime still obeys
$B<p<a_{p,1}<p+1\le A$. If no block fits, use $\Delta(A)\ge0$.
Consequently LC5 holds with one fixed enlarged $c$ on every original
branch and tie, and LC6--LC8 apply unchanged. LC7 makes its allowance
$o(1)$ in each displayed range, without a core-clock ceiling or a
bounded normalized lag or credit.

Under this separately stated supplier premise, choosing
$9/100<b_*<0.249$ in the first row increases the payment on
$9/20\le\eta<19/40$, while the remaining rows
provide positive payments beyond $19/40$ up to the strict cut
$\eta<12/25$. The original $1-\Theta<\eta<1/2$ remains, including
$\Theta=1$ where allowed. The established stronger counts already
dominate these coefficients on their shorter ranges. All exterior and
unspent-credit terms in LC8 remain, so neither this conditional branch
nor the preprint count alone supplies the missing strict signed bound
or a proof of RH.

## Local pole cancellation exceeds the small absolute-norm allowance

Retain WT1--WT3 and MR5's actual smoothed test, original full windows
and every maximizing tie. Set $F_X(x)=\widetilde f_X(e^x)$ and use
$\widehat F_X(z)=\int_{\mathbb R}F_X(x)e^{-izx}dx$. This is the same
real even compact smooth test as MT5, which gives

$$
\widehat F_X(i/2)=\widehat F_X(-i/2)
=\frac{\mathsf P_X^{\rm Weil}}2,\qquad
\mathsf P_X^{\rm Weil}=\mathsf P_X
+O_\chi\!\left(L_X\frac{\log b_X}{\sqrt{b_X}}\right),
$$

where $b_X=\min_t\mathcal B_X(t)$. Fix $0<r_*<\log2$, and let
$c_X\in L^1(\mathbb R)$ be real and even, supported in $[-r_*,r_*]$.
It changes no prime-power evaluation of $F_X$. For either
$\epsilon\in\{1,-1\}$, suppose $H_X=\epsilon F_X+c_X$ satisfies
$\widehat H_X(i/2)=\widehat H_X(-i/2)=0$. Evenness then gives

$$
\int_{\mathbb R}c_X(x)\cosh(x/2)dx
=-\epsilon\frac{\mathsf P_X^{\rm Weil}}2,\qquad
\boxed{\|c_X\|_1\ge
\frac{\mathsf P_X^{\rm Weil}}{2\cosh(r_*/2)}.}
\tag{WT4}
$$

The inequality is the usual bounded-weight integral estimate; no new
generic norm theorem is asserted. Its actual-source scale follows
without redoing the continuum account. The
[whole-horizon growth comparison](trureturing2026pricegapconvexitycorescalesmoothingpreserves.md#the-whole-horizon-growth-hypothesis-fails)
already supplies $\mathsf P_X/S_X\to\infty$ for
$S_X=\int_{t_0}^{t_m}\sqrt{B(t)}\log B(t)dt$.
Since $S_X\ge L_X\sqrt{b_X}\log b_X$, the displayed MT5 error is
negligible relative to $\mathsf P_X$. Reuse CR17's
$b_X/\ell_X\to\infty$ and the original scales:

$$
\frac{\sqrt{\ell_X}}{M_X}
=\sqrt{\frac d8}\,
\frac{X^{\eta/2}}{\sqrt{\log X}}\longrightarrow\infty,
\qquad
\boxed{\frac{\|c_X\|_1}{M_XL_X}\longrightarrow\infty.}
\tag{WT5}
$$

Here the unchanged $1-\Theta<\eta<1/2$ and $\Theta\le1$ imply
$\eta>0$, including $\Theta=1$. No upper bound on $b_X/X$ or
bounded normalized lag is used.

Thus a prime-free local correction cannot both cancel these pole
moments and satisfy the sufficient absolute allowance
$\|c_X\|_1=o(M_XL_X)$. For general corrections this does not force a large full signed
pole-minus-archimedean contribution: cancellation between large terms
remains outside this absolute-norm estimate. An integrable
correction suffices for WT4; an explicit-formula application still
requires its own smoothness and domain conditions.

In the [adopted Connes--Consani theorem](../Weil/connesconsani2021archimedean.md),
the vanishing condition is on the factor $g$. If $H=g*g^*$ and
$\widehat g(-i/2)=0$, both pole moments of $H$ vanish; their vanishing
alone supplies neither a factor nor positivity. Also a local correction
leaves $\epsilon F_X$ unchanged outside $[-r_*,r_*]$, so its growing
support still violates that theorem's fixed support contract. WT4--WT5
are a paper application boundary, without Lean verification or a new
Robin upper estimate. The required signed comparison remains unproved.

## A smooth paid completion narrows the signed local-correction boundary

Keep the same MR5 test $F=F_X$, full windows, all endpoint ties and
common horizon $U$ from MT1--MT6. Put
$C=B^{\rm end}_{\max,X}$, $Q=Q_X$, $Y=\mathsf Y_X$, $L=L_X$ and
$D=2+\sqrt C/Q$. The following is an actual-source paper application;
the smooth spectral factorization and small-support spectral floor are
reused from the sources cited below. No generic positivity theorem,
Lean verification or improvement of the original Robin upper is asserted.

### Complete the actual test without losing smoothness

MR1 and MR5 give $\|F\|_\infty+\|F\|_1+\|F'\|_1\ll L$.
For the second derivative, use MT1 with weight $r^{3/2}$ rather than
MT2's $r^2$. Its four terms cost respectively

$$
O_{\rho,a}(\sqrt B/Q),\qquad O_{\rho,a}(1),\qquad
O_{\rho,a}(1),\qquad
s_B\int_B^U O_\rho(v^{3/2}|k'(v)|)dv=O_\rho(1).
$$

The third term is the remote $U$ endpoint; it is retained. The final
bound follows from MT1's displayed $k'$ and $s_B=\sqrt B\log B$,
without a ceiling on $U/B$. In the additive coordinate,

$$
(r\partial_r)^2(\sqrt r\,w)
=\tfrac14\sqrt r\,w+2r^{3/2}w'+r^{5/2}w''.
$$

Integrate with $dx=dr/r$, then against the actual residence. The fixed
MR5 calibration contributes $O_\chi(L)$. Consequently

$$
\|F''\|_1\ll LD,\qquad
|\widehat F(\xi)|\ll
L\min(1,|\xi|^{-1},D|\xi|^{-2})\quad(\xi\ne0).
\tag{WT6}
$$

Fix $0<\tau<\log2$. Choose a fixed nonnegative real even smooth $u$
with sufficiently narrow compact support in $(-\tau/2,\tau/2)$.
For $u^*(x)=\overline{u(-x)}$, put $\psi=u*u^*$. Then $\psi\ge0$,
$\widehat\psi\ge0$, its support is compactly contained in
$(-\tau,\tau)$, and the choice can ensure
$\widehat\psi\ge m>0$ on $[-2,2]$.
Let $I_0=[-2,2]$ and
$I_j=\{\xi:2^j\le|\xi|\le2^{j+1}\}$ for $j\ge1$. Define

$$
a_j=m^{-1}2^j\sup_{\xi\in I_j}|\widehat F(\xi)|,
\qquad c_X(x)=\sum_{j\ge0}a_j\psi(2^jx).
\tag{WT7}
$$

These bands cover the real axis. At each frequency in $I_j$, the
$j$th Fourier summand alone is at least $|\widehat F|$; every other
summand is nonnegative. WT6 gives

$$
a_0\ll L,\qquad a_j\ll L\min(1,D2^{-j})\ (j\ge1),\qquad
\sum_j2^{-j}a_j\ll L,\qquad
\sum_j(1+j)a_j\ll L(1+\log D)^2.
$$

There is no smoothing after taking this majorant. For each fixed $X$,
the actual $F$ is compact smooth, so for every $N$ one also has
$a_j\ll_{X,N}2^{-j(N-1)}$. Taking $N>k+1$ proves uniform convergence
of the $k$th derivative series for every $k$. All supports lie in one
fixed compact subinterval of $(-\tau,\tau)$; hence
$c_X\in C_c^\infty(-\tau,\tau)$ is real, even and nonnegative.
The $L^1$ summability permits Fourier interchange and proves
$\widehat c_X\ge|\widehat F|$. Thus both $c_X-F$ and $c_X+F$ are
positive definite. No change to $F$ or its prime evaluations is needed.

### Pay the full correction, including all complex zeros

For an additive test $H$, use MT5's exact normalization

$$
G_H(s)=\int_{\mathbb R}H(x)e^{(s-1/2)x}dx,\qquad
\mathcal P(H)=G_H(0)+G_H(1)
=\int_{\mathbb R}2\cosh(x/2)H(x)dx,
$$

and $\mathscr W(H)=\mathcal P(H)+\mathcal A(H)-\Pi(H)$, where
$\mathcal A(H)=-\mathcal W_{\mathbb R}(r^{-1/2}H(\log r))$
and $\Pi$ is the complete finite-prime term. This is the full Weil
functional, not the archimedean part alone.
For $\psi_j(x)=\psi(2^jx)$, the full archimedean integral satisfies
$|\mathcal A(\psi_j)|\ll_\tau1+j$: near zero use smooth evenness,
between scales $2^{-j}$ and $1$ integrate the subtraction against
$dx/x$, and retain its exponential tail beyond the support. The same
bound holds for the absolute integral, so the weighted summability
above justifies Fubini, including the $c_X(0)$ subtraction.
Also $|\mathcal P(c_X)|\ll_\tau\|c_X\|_1\ll_\tau L$.

For every nontrivial zero $\varrho=\beta+i\gamma$, two integrations
by parts on the shrinking bump give, uniformly in $0\le\beta\le1$,

$$
|G_{\psi_j}(\varrho)|\ll_\tau
\min(2^{-j},2^j/\gamma^2)\quad(\gamma\ne0).
$$

Use MT3's full multiplicity count and reciprocal-square tail, split at
$\max(4,2^j)$, keeping both ordinate signs and all low zeros. They give
$\sum_\varrho m_\varrho|G_{\psi_j}(\varrho)|\ll_\tau1+j$.
Thus the correction's complete account is

$$
\boxed{
|\mathcal P(c_X)|+|\mathcal A(c_X)|
+\sum_\varrho m_\varrho|G_{c_X}(\varrho)|
\ll_\tau L(1+\log D)^2
\ll_\tau LY^2=o(M_XL_X).}
\tag{WT8}
$$

Its prime term is zero by $\tau<\log2$. Absolute convergence justifies
all correction interchanges. The last two ways of accounting for the
same explicit formula do not create two independent reserves.
The final scale uses only $Q\ge1$, $C\le e^Y$ and the original
$Y^2/M_X\to0$; no bounded clock ratio, changed window or restriction
excluding $\Theta=1$ is introduced.

### A restricted local replacement has a large signed debit

Now fix $\tau$ sufficiently small that the existing
[Suzuki small-window floor](../Weil/frankliebseiringer2006hardy.md#reuse-the-stronger-small-window-spectral-floor)
has $\lambda^W_{\tau/2}>0$, in addition to $\tau<\log2$.
Suppose a real even $c_X^\flat\in C_c^\infty(-\tau,\tau)$ satisfies

$$
c_X^\flat-F_X\text{ is positive definite},\qquad
\widehat{c_X^\flat-F_X}(i/2)
=\widehat{c_X^\flat-F_X}(-i/2)=0.
\tag{WT9}
$$

No existence of such replacements is asserted. Their pole condition
implies $\mathcal P(c_X^\flat)=\mathsf P_X^{\rm Weil}$.
Set $Z=c_X^\flat+c_X$. This is compact smooth with the same small
support, and it is positive definite since it is the sum of
$c_X^\flat-F_X$ and $F_X+c_X$. Reuse the smooth Boas--Kac
factorization in [Connes--Consani, Proposition 3.2, manuscript p.17](../Weil/connesconsani2021archimedean.md):
$Z=v*v^*$ with smooth $v$ supported in $[-\tau/2,\tau/2]$.
The factor may be complex and need not be even; Suzuki's stated domain
covers it. Therefore
$\mathscr W(Z)\ge\lambda^W_{\tau/2}\|v\|_2^2
=\lambda^W_{\tau/2}Z(0)$.

Positive definiteness gives $|Z(x)|\le Z(0)$. Separately, $c_X\ge0$
gives $\mathcal P(Z)\ge\mathsf P_X^{\rm Weil}$. Together,

$$
\mathsf P_X^{\rm Weil}\le\mathcal P(Z)
\le8\sinh(\tau/2)Z(0),\qquad
\boxed{\mathscr W(c_X^\flat)\ge
\frac{\lambda^W_{\tau/2}}{8\sinh(\tau/2)}
\mathsf P_X^{\rm Weil}-O_\tau(L_XY^2).}
\tag{WT10}
$$

WT4--WT5's actual-source comparison gives
$\mathsf P_X^{\rm Weil}/(M_XL_X)\to\infty$. Consequently WT10
forces $\mathscr W(c_X^\flat)/(M_XL_X)\to+\infty$ along any cofinal
family satisfying WT9. Unlike the absolute-norm obstruction, this
excludes even a signed $O(M_XL_X)$ upper allowance for this restricted
class. The argument uses WT9's upper-oriented positive-definite
comparison and vanishing pole moments; arbitrary local corrections and
wider supports are not covered.

WT7--WT8 do not supply those vanishing moments: their pole mass is
only $O_\tau(L_X)$, whereas the actual test's pole mass is larger than
$M_XL_X$. Moreover, $c_X-F_X$ retains the original growing support.
Real-axis Fourier order does not determine the sign of the full Weil
functional at the complex zero arguments. Deriving the strict Robin
upper bound by this method still requires the same-source signed
comparison on this growing-support test. This continuation retains
an application of existing source results, not a literature-priority
claim or a new formalized theorem.

## A remote completion cancels the actual poles at small signed cost

Keep WT6--WT8's actual $F_X$, $c_X$ and $H_X=c_X-F_X$, with all
original windows, maximizing ties, layers and common horizon. This
application reuses the complete explicit formula and the
[Johnston--Yang cumulative prime-power error](../Weil/johnstonyang2022pnt.md).
The autocorrelation construction and the all-support constrained Weil
criterion in [Connes--Consani, Appendix C, Proposition C.1](../Weil/connesconsani2021archimedean.md#vanishing-constraints-and-the-remaining-semilocal-comparison)
are existing tools. The additional interface here is an explicit
pole-null completion of this same test, with its support and signed
cost paid on the original scales. No generic criterion, literature
priority or Lean verification is asserted.

### Add positive-definite mass far beyond the original support

Write $A_X=\log\mathsf V_X$ for MR5's original additive support
ceiling for $F_X$; FH1 gives $A_X=O((\log X)^4)$. To distinguish that width from
the pole deficit, put

$$
N_X=-\mathcal P(H_X)
=\mathsf P_X^{\rm Weil}-\mathcal P(c_X)>0.
$$

The inequality holds cofinally: WT4--WT5 give
$\mathsf P_X^{\rm Weil}/(M_XL_X)\to\infty$, whereas WT8 gives
$\mathcal P(c_X)=O_\tau(L_X)$ and $M_X\to\infty$.
The support bound and WT6--WT8's $L^1$ estimate also give
$N_X\ll_\tau L_Xe^{A_X/2}$.
Use the same fixed nonzero even nonnegative autocorrelation $\psi$
as WT7. For $R>A_X+2\tau+\log2$, define

$$
q_R(x)=2\psi(x)+\psi(x-R)+\psi(x+R),\qquad
\widehat q_R(\xi)=2(1+\cos R\xi)\widehat\psi(\xi)\ge0.
$$

This is the usual autocorrelation identity applied to
$u+u(\cdot-R)$, not a new positivity theorem.
Evenness gives the exact moment and completion

$$
\mathcal P(q_R)=2(1+\cosh(R/2))\mathcal P(\psi),\qquad
e_X=\varepsilon_Xq_{R_X},\qquad
\varepsilon_X=\frac{N_X}{\mathcal P(q_{R_X})}>0,
\qquad H_X'=H_X+e_X.
\tag{WT11}
$$

Thus $H_X'$ remains real, even, compact smooth and positive definite.
Since $\mathcal P(H_X')=0$ and it is even, both individual pole
moments $G_{H_X'}(0)$ and $G_{H_X'}(1)$ vanish. Also
$c_X'=c_X+e_X$ still satisfies $\widehat c_X'\ge|\widehat F_X|$.
The auxiliary completion is supported in
$[-R_X-\tau,R_X+\tau]$; the original $F_X$ and its arithmetic
evaluations have not changed.

### Retain every remote prime power in the signed account

For $R>\tau+\log2$, the central bump has no prime-power term and
the negative translated bump does not meet $\log n$ for $n\ge2$.
Consequently the complete prime term is

$$
\Pi(q_R)=2\sum_{n\ge2}\Lambda(n)n^{-1/2}\psi(\log n-R).
$$

Set
$\eta_\tau(R)=\sup_{|v-R|\le\tau}9.39v^{1.515}
e^{-0.8274\sqrt v}$, with $R-\tau\ge\log2$.
Apply the cited cumulative bound for $\Psi(t)-t$ to the compact
weight $w_R(t)=2t^{-1/2}\psi(\log t-R)$. Its endpoint terms vanish
and
$w_R'(t)=2t^{-3/2}[\psi'(\log t-R)-\psi(\log t-R)/2]$.
Stieltjes integration therefore gives

$$
\Pi(q_R)=e^{R/2}\mathcal P(\psi)
+O_\psi(e^{R/2}\eta_\tau(R)).
$$

Here the main term is exactly $\int w_R(t)dt$, using evenness of
$\psi$. The sum includes all prime powers in the added band
$|\log n-R|<\tau$; it is not replaced by a prime-free correction.
The full Gamma convention in MT5 gives for the translated pair

$$
\mathcal A\bigl(\psi(\cdot-R)+\psi(\cdot+R)\bigr)
=-2\int_0^\infty
\frac{e^{-x/2}\psi(x-R)}{1-e^{-2x}}\,dx
=O_\psi(e^{-R/2}).
$$

Its value at zero is zero, so it has no Gamma subtraction term.
The central term retains its whole contribution $2\mathcal A(\psi)$,
including the subtraction outside the support. Since
$\mathcal P(q_R)=(2+e^{R/2}+e^{-R/2})\mathcal P(\psi)$,
the same test's pole and prime main terms cancel. Thus

$$
|\mathscr W(q_R)|\ll_\psi1+e^{R/2}\eta_\tau(R),\qquad
\boxed{|\mathscr W(e_X)|\ll_\psi
N_X\bigl(e^{-R_X/2}+\eta_\tau(R_X)\bigr).}
\tag{WT12}
$$

This pays the full signed functional, not the sum of the absolute
pole and prime contributions. Indeed $\mathcal P(e_X)=N_X$ and
$\Pi(e_X)=N_X+O_\psi(N_X[e^{-R_X/2}+\eta_\tau(R_X)])$ are both
large on the original scale. No absolute complex-zero-sum estimate
for $e_X$ is inferred.

### Choose a sufficient radius and transfer the original target

Take $Z_X=1+A_X+\log X$ and one fixed $K$ with
$0.8274\sqrt K>3$. Put $R_X=KZ_X^2$. It eventually satisfies the
separation required above, and the polynomial factor in
$\eta_\tau(R_X)$ is absorbed by the strict exponential slack:

$$
\eta_\tau(R_X)=O_\tau(e^{-3Z_X}),\qquad
N_X(e^{-R_X/2}+\eta_\tau(R_X))=o(L_X),\qquad
R_X=O((\log X)^8).
\tag{WT13}
$$

This uses the already owned square-root-logarithm PNT error; a sharper
PNT supplier is unnecessary for this payment. For each fixed $k$,
$\|e_X^{(k)}\|_1\le4\varepsilon_X\|\psi^{(k)}\|_1$ and
$\varepsilon_X\ll_\psi N_Xe^{-R_X/2}$, so its small ordinary norms
do not express the large exponentially weighted pole mass.
Linearity and WT8 now give

$$
\mathscr W(H_X')=\mathscr W(H_X)+o(L_X),\qquad
\mathscr W(c_X')=O_\tau(L_XY_X^2)=o(M_XL_X).
\tag{WT14}
$$

A lower bound for $\mathscr W(H_X')$ with a fixed strict margin on
the original $M_XL_X$ scale would therefore transfer to $H_X$ with
the same margin and an $o(M_XL_X)$ allowance. This does not reselect
a window, discard a tie or impose a bounded normalized clock, and it
includes $\Theta=1$ on its original parameter range.

WT10's obstruction concerns a fixed small-support replacement, so it
does not apply to this remote completion. Conversely, the added support
does not satisfy the fixed prime-free support contract of the
archimedean positivity theorem. The all-support constrained criterion
still needs its positivity estimate. The added remote prime powers
must also be present in any semilocal comparison. The semilocal note
now supplies a separate bound for the added term,
[\(\operatorname{Tr}(D_{S_X}(h_{e_X})P_{S_X})=o(L_X)\)](../Weil/connesconsanimoscovici2024semilocal.md#the-remote-pole-null-completion-has-a-negligible-semilocal-trace),
using its actual orthogonal projection and the prescribed family
$S_X=\{\infty\}\cup\{p:p\le\mathsf V_X\}$ for the original test's
support scale. This family need not contain every prime through the
remote completion's enlarged support. On the enlarged
all-primes-through-completed-support family, the same added term has
[trace at least a constant times \(N_X/R_X^7\)](../Weil/connesconsanimoscovici2024semilocal.md#the-enlarged-support-family-retains-a-large-remote-trace),
which exceeds $M_XL_X$ along the original qualifying cofinal family.
Its full signed arithmetic cost remains $o(L_X)$, so a negligible
arithmetic--trace transfer fails for this enlarged family and specified
completion. A joint signed comparison using this unmodified Sonin trace
must retain the growing correction together with the added remote
prime powers and original $H_X$ trace. Such a comparison is not excluded
by this lower bound.

The [exact pole-compensated negative cutoff comparison](../Weil/connesconsanimoscovici2024semilocal.md#exact-pole-compensation-pays-the-remote-negative-cutoff-overlap)
gives a separate quantitative payment on the same enlarged place set:
$\widetilde n_{R_X+\sigma}(e_X)=o(L_X)$ and
$\|\mathsf R T_{e_X}\mathsf P\|_{\mathcal S_1}=o(L_X)$.
These are nonnegative operator allowances beyond WT12's signed
arithmetic cost. Consequently the completed test $H_X+e_X$ and
$H_X$ differ by $o(L_X)$ in the entire negative-overlap plus boundary
allowance of that same compensated lower comparison. This uses the
existing pole-compensating unitary and weighted Hankel estimate,
retains WT13's original radius, and is a paper application without
Lean certification. The negative cutoff overlap of $H_X$ itself
remains uncontrolled; the large unmodified positive Sonin trace is
unchanged. The original strict signed upper remains unproved.

### The same original test has a paid boundary remainder

For WT7's actual $H_X=c_X-F_X$, reuse the
[complete boundary application](../Weil/connesconsanimoscovici2024semilocal.md#the-original-test-pays-its-complete-boundary-remainder)
of positive-convolution localization, Plancherel and the standard
Hilbert--Schmidt product estimate. It uses the existing
$c_X(0)\ll_\tau L_X\mathsf Y_X^2$ and
$\|F_X\|_\infty\ll L_X$, with the unchanged support ceiling
$A_X=\log\mathsf V_X$. Under the original FH1 choices, including
$\Theta=1$, it gives

$$
\boxed{
\|\mathsf R T_{H_X}\mathsf P\|_{\mathcal S_1}
\ll_\tau(1+A_X)L_X\mathsf Y_X^2
=o(M_XL_X),\qquad
\|\mathsf R T_{H_X+e_X}\mathsf P\|_{\mathcal S_1}
=o(M_XL_X).}
\tag{WT15}
$$

The second estimate also uses (48)'s already paid boundary cost of
$e_X$ in that semilocal application. Thus the source's complete boundary remainder is below the
original budget on the same compensated operator. The positive-minus-negative
bulk remains uncontrolled; this paper application supplies neither
its signed estimate nor the Robin upper or RH. It introduces no new
operator theorem or Lean verification.


## Half-isolated zeros pay an additional part of the original compensated head

Keep the original source windows, every maximizing tie, the fixed compensation $a$,
all outgoing weights $\delta_i>0$ with sum $L_X$, and all original legal heights
$\tau_i\asymp\sqrt{B_i}$. Assume the originally supplied $1/2<\Theta<1$ and
$1-\Theta<\eta<1/2$; neither parameter is reselected. Put
$M=M_X=X^{1/2-\eta}\log X$ and retain the complete original coefficient
$c_{B,a}(\rho)=s_BF_B(\rho)-aB^{\rho-1/2}/\rho$.
This `repo-derived` paper application uses the
[Maynard--Pratt half-isolated zero count](../Zeros/maynardpratt2023halfisolated.md),
not their finite-vertical-line Hypothesis $\mathcal F$. It adds no general density
theorem, literature-priority claim or Lean certification.

### The actual submultiset and its budget-dependent lower cut

Let $\mathcal H$ be the actual upper-half-plane zeros that are half-isolated in
Definitions 8--9 of [Maynard--Pratt, author v2](https://arxiv.org/pdf/2206.11729v2).
Every occurrence has its actual multiplicity $m_\rho$. For the same original core,
define only a cut inside its existing head:

$$
H_{B,X}=\max\{51,\sqrt B/M^{19/10}\},
\qquad
\mathcal R_X^{\rm hi}
=2\sum_{i<m}\delta_i
\sum_{\substack{\rho\in\mathcal H,\ H_{B_i,X}<\gamma\le\tau_i\\
                 3/5\le\beta\le3/4}}
m_\rho|c_{B_i,a}(\rho)|.
\tag{SIH1}
$$

Then there is a constant depending only on the fixed original suppliers and
parameters such that, at one common source start,

$$
\boxed{\mathcal R_X^{\rm hi}\ll M_X^{39/40}L_X=o(M_XL_X).}
\tag{SIH2}
$$

This is an absolute estimate for the specified submultiset of the original complete
coefficients. It is not a count of all zeros, and its complement is retained.

### Apply the existing count at finitely many fixed real parts

Write $\mu=1/2-\eta>0$ and choose a fixed
$D>\eta/[(1-\Theta)\mu]$. SC2 supplies $B_i\le M^D$ for all original cores
beyond one common start. Corollary 5 of the cited author version gives, for each
fixed $\sigma>1/2$ and every fixed $\epsilon>0$, a dyadic half-isolated count
$O_{\sigma,\epsilon}(T^{2(1-\sigma)+\epsilon})$.
If the count is read without multiplicities, the existing local zero count bounds
each multiplicity by $O(\log T)$; start with $\epsilon/2$ and absorb this factor
into the other $\epsilon/2$. No simplicity hypothesis is used.

Partition $[3/5,3/4]$ into finitely many disjoint half-open bins, closing the final
right endpoint. Let their endpoints be $\sigma_j,\sigma_{j+1}$ and their maximum
width be $\omega$. Fix $\epsilon<1/10$ and $\omega>0$ small enough that
$D(\omega+\epsilon/2)<1/40$. All these choices are independent of $X$, the core,
the tie and the height assignment. The density exponent is less than one at every
left endpoint. The existing dyadic reciprocal-height argument therefore gives,
for every $H\ge51$,

$$
\sum_{\substack{\rho\in\mathcal H,\ \gamma>H\\\beta\ge\sigma_j}}
\frac{m_\rho}{\gamma}
\ll_{\sigma_j,\epsilon}H^{1-2\sigma_j+\epsilon}.
\tag{SIH3}
$$

The constants cover the bounded initial range as well. No estimate uniform over a
moving real-part parameter, or over $\Theta\uparrow1$, is asserted.

DH3's existing full-coefficient bound
$|c_{B,a}(\rho)|\le(a+2)B^{\beta-1/2}/\gamma$ now bounds a bin by
$C B^{\sigma_{j+1}-1/2}H_{B,X}^{1-2\sigma_j+\epsilon}$.
If $H_{B,X}=\sqrt B/M^{19/10}\ge51$, this is at most

$$
C M^{(19/10)(2\sigma_j-1-\epsilon)}
 B^{\sigma_{j+1}-\sigma_j+\epsilon/2}
\le C M^{19/20+D(\omega+\epsilon/2)}
\le C M^{39/40}.
$$

If instead $H_{B,X}=51$, then $B\le51^2M^{19/5}$ and the same bin is at most
$C B^{1/4}\le C M^{19/20}$. Summing the fixed bins and the original positive
weights proves SIH2. Extending the positive sum beyond $\tau_i$ was only an upper
bound; the original individual upper masks and full subtraction remain unchanged.

### Relation to the previously paid upper slice

The lower endpoint of BH1's auxiliary interval is
$T^0_{B,X}=\sqrt B\,\mathsf Y_X^2/M$, with $\mathsf Y_X\to\infty$.
The original source gives $\sqrt{b_X}/M\to\infty$, where $b_X=\min_i B_i$.
Consequently

$$
\sup_i\frac{H_{B_i,X}}{T^0_{B_i,X}}
\le\frac{51M}{\sqrt{b_X}\,\mathsf Y_X^2}
   +\frac{M^{-9/10}}{\mathsf Y_X^2}\longrightarrow0.
\tag{SIH4}
$$

Thus SIH2 pays the specified half-isolated contribution also between this lower cut
and the already paid auxiliary cuts. $H_{B,X}$ is not declared a CHJ-admissible
height, and no explicit formula is reapplied there.

For comparison of certified power ranges, the allowed fixed parameters
$(\Theta,\eta)=(3/4,7/20)$ have $M=X^{3/20+o(1)}$ and SC2 permits the power
envelope $B=X^{7/5+o(1)}$. At that envelope the SIH1 cut is $X^{83/200+o(1)}$.
At $\beta=3/4$, the Guth--Maynard exponent $g(3/4)=5/9$ would give the existing
all-zero reciprocal-height majorant the power
$7/20-(4/9)(83/200)=149/900>3/20$; that majorant would need a lower cut with
power greater than $9/20$. The half-isolated count has exponent $1/2$ and gives
$7/20-(1/2)(83/200)=57/400<3/20$ before the fixed-bin losses paid above.
This comparison exhibits an additional certified parameter range; it asserts
neither attainment of the clock envelope nor existence of zeros in that cell,
and an unsuccessful upper majorant is not a lower bound on the actual sum.

Deleting exactly SIH1's submultiset changes the original weighted real head by at
most SIH2. All non-half-isolated zeros, real parts outside $[3/5,3/4]$, and the
remaining low frequencies stay in the exact complementary head, with their own
original masks. No reflection closure of $\mathcal H$ is required for this direct
absolute comparison. The full signed head and original joint Robin estimate remain unproved.

At $\Theta=1$, CP1 gives only $\log B=O((\log X)^2)$ for this argument; the
unspecified $T^{o(1)}$ loss in Corollary 5 cannot be replaced by $M^{o(1)}$ on that
range. SIH2 is not asserted there. Nor does the result supply a sign or a budget
for the complete half-isolated head below $H_{B,X}$.


## An all-scale half-isolated sector is paid also at supremum one

Keep CP1, BH1--BH3 and the original complete coefficients, windows, all ties,
weights and legal upper masks. This application permits the original
$1/2<\Theta\le1$, with its unchanged $1-\Theta<\eta<1/2$.
Write $M=M_X=X^{1/2-\eta}\log X$ and retain
$\log B_i\le\mathsf Y_X=O((\log X)^2)$.
The argument localizes a hypothesis in
[Maynard--Pratt's flexible detector proof](../Zeros/maynardpratt2023halfisolated.md).
It assumes no finite-vertical-line hypothesis for the full zero set and gives no
estimate for its unselected complement. This is a `repo-derived` paper application,
with no new general zero-density theorem, priority or Lean-certification claim.

### The stronger local property is imposed on each selected zero

For a dyadic $T$ and an upper-half-plane zero $\rho_0$ with $T\le\gamma_0<2T$,
let $\mathcal H_\ast(T)$ consist of those actual zeros that are
$Y$-half-isolated in the cited Definition 8 for **every**
$\exp((\log\log T)^3)\le Y\le T$.
The definition is used above a fixed sufficiently large absolute $T_\ast$.
Dyadic bins below $T_\ast$ are left outside this selected submultiset.
This all-scale property is stronger than Definition 9's existential property;
it is not asserted for every half-isolated zero or for every zero.
Every selected zero has its original multiplicity.

Use the same source cut $H_{B,X}=\max\{51,\sqrt B/M^{19/10}\}$.
For each zero, let $T_\rho=2^{\lfloor\log_2\gamma\rfloor}$ and define

$$
\mathcal R_X^\ast
=2\sum_{i<m}\delta_i
\sum_{\substack{H_{B_i,X}<\gamma\le\tau_i,\ 3/5\le\beta\le3/4\\
T_\rho\ge T_\ast,\ \rho\in\mathcal H_\ast(T_\rho)}}
m_\rho|c_{B_i,a}(\rho)|.
\tag{SAH1}
$$

Then, uniformly in all original windows, ties and legal height assignments,

$$
\boxed{\mathcal R_X^\ast\ll M_X^{39/40}L_X=o(M_XL_X).}
\tag{SAH2}
$$

The constant and common source start depend only on the fixed original suppliers
and parameters. In particular this assertion includes $\Theta=1$.

### Localize the published flexible-detector argument

The first step of the proof of Lemma 35 uses Hypothesis $\mathcal F$ to infer that
its zero is $Y$-half-isolated at every scale in the preceding range.
For $\mathcal H_\ast(T)$ this conclusion is the explicit local membership condition.
The rest of that proof uses Proposition 16 at residual scales only.
At target length $A=T$, set $A_1=A$, choose
$U_j\in[\sqrt{A_j},A_j]$ by Proposition 16, replace $A_{j+1}=A_j/U_j$,
and stop when $A_{j+1}\le\exp((\log\log T)^4)$.
Every required isolation parameter $\sqrt{A_j}$ is inside the declared range
for sufficiently large $T$. The published construction therefore uses
$O(\log\log T)$ factors and yields a common family of detectors $P$ with

$$
\#\mathscr D_T\le\exp(C(\log\log T)^3),\qquad
|P(\rho_0)|\ge\exp(-C(\log\log T)^3),
$$

$$
P(s)=\sum_n b_P(n)n^{-s},\quad
|b_P(n)|\le\exp(C(\log\log T)^3),\quad
n\in[T\exp(-C(\log\log T)^4),\ T\exp(C(\log\log T)^2)].
\tag{SAH3}
$$

The family is independent of $\rho_0$; the point selects a detector from it.
These bounds are the existing product construction and its coefficient/family
counts, with the use of $\mathcal F$ replaced by its precise local consequence.
No use is made of Proposition 21's additional global cluster assumptions.

Apply the discrete-to-continuous inequality of the cited Lemma 27 and the classical
mean-square theorem for Dirichlet polynomials. The existing local zero count
bounds the total multiplicity in each smoothing interval of length $O((\log T)^2)$
by $O((\log T)^3)$. Real-part transport is elementary: for $\sigma\le\beta\le1$,

$$
|P(\beta+i\gamma)|^2
\le2|P(\sigma+i\gamma)|^2
 +2\int_\sigma^1|P'(u+i\gamma)|^2du.
$$

The derivative adds at most $O((\log T)^2)$ to the coefficient-square norm.
Consequently the same mean-square bound, uniformly for $3/5\le\sigma\le3/4$,
is at most a fixed logarithmic factor times
$(T+N_T)\sum_n|b_P(n)|^2n^{-2\sigma}$, where
$N_T=T\exp(C(\log\log T)^2)$.
The support and coefficient bounds in SAH3 make this
$T^{2(1-\sigma)}\exp(C'(\log\log T)^4)$.
Summing over the common detector family and paying its lower detection threshold
gives the quantitative bound

$$
\sum_{\substack{\rho\in\mathcal H_\ast(T)\\\beta\ge\sigma}}m_\rho
\ll T^{2(1-\sigma)}\exp(C_\ast(\log\log T)^4),
\qquad 3/5\le\sigma\le3/4.
\tag{SAH4}
$$

All constants are uniform on this compact real-part interval. This derivation
retains the quantitative loss; Corollary 5's unspecified $T^{o(1)}$ has not been
substituted for it.

### Spend the quantitative loss at the actual source clocks

For one actual core, split only SAH1's finite masked ordinates into dyadic bins.
Every participating $T$ satisfies $T\ge H_{B,X}/2$ and $T\ll\sqrt B$.
Thus $\sqrt B/T\le2M^{19/10}$.
For the real-part weight use the exact positive representation

$$
B^{\beta-1/2}
=B^{1/10}+(\log B)\int_{3/5}^{\beta}B^{\sigma-1/2}d\sigma.
$$

On each dyadic bin, SAH4 and DH3's complete coefficient bound therefore bound
its contribution by

$$
C_a\exp(C_\ast(\log\log T)^4)
(1+\log B)M^{19/20}.
$$

Indeed $B^{\sigma-1/2}T^{1-2\sigma}=(\sqrt B/T)^{2\sigma-1}$ and
$1/5\le2\sigma-1\le1/2$; its maximum is at most a constant times $M^{19/20}$,
including the case $\sqrt B/T<1$.
There are $O(1+\log B)$ bins. CP1 gives, uniformly in the original cores,

$$
\exp(C_\ast(\log\log T)^4)(1+\log B)^2
\le\exp(O((\log\log X)^4))=M^{o(1)}.
$$

Since the original $\eta<1/2$ is fixed, this factor is at most $M^{1/40}$
at one common source start. Sum the original weights to prove SAH2.
No polynomial core-clock ceiling or restriction $\Theta<1$ is used.

As in SIH4, this lower cut lies uniformly below BH1's auxiliary cuts.
SAH2 therefore pays an actual submultiset also below the previously paid upper
slice. The full subtraction, all original masks and all multiplicities are retained.
Low dyadic bins below $T_\ast$, low frequencies below $H_{B,X}$, real parts outside
the chosen band, and zeros failing the all-scale condition remain in the exact
complement. No assertion of membership, nonempty occupancy or favorable phase is
inferred from the existence of this estimate. The full signed Robin joint comparison
remains unproved.

## One local isolation scale suffices under the sharper original clock ceiling

Keep SIH1 and SAH1's original complete coefficients, positive outgoing weights,
every source window and maximizing tie, all multiplicities, and the individual legal
upper heights. This `repo-derived` paper application uses the already retained VC2
clock ceiling. It includes the original $\Theta=1$ case and replaces the preceding
all-scale local isolation condition by an existential condition in a specified range.
It does not estimate the whole ordinary half-isolated class or its complement.
The analytical methods and detector are existing tools, without a priority or
Lean-certification claim.

### Keep the scale of the published detector quantitative

For a sufficiently large dyadic $T$, put

$$
v_T=\sqrt{(\log T)(\log\log T)}.
$$

Let $\mathcal H_\circ(T)$ be the actual zeros with $\beta\ge1/2$ and
$T\le\gamma<2T$ that are
$Y$-half-isolated in Maynard--Pratt's Definition 8 for at least one $Y$ satisfying

$$
\tfrac12v_T\le\log Y\le2v_T.
\tag{OSH1}
$$

Both ends lie inside Definition 9's allowed range at one sufficiently large fixed
start, uniformly for these ordinates. Count every selected zero with its actual
multiplicity. The [published Proposition 16](../Zeros/maynardpratt2023halfisolated.md)
gives a common grid of at most $(\log T)^{152}$ values of $U$, with
$Y\le U\le Y^2$, such that one of the polynomials

$$
P_U(s)=\sum_n\Lambda(n)w_0(n/U)n^{-s}
$$

satisfies $|P_U(\rho)|\ge c_0(\log T)^{-100}$ for each selected zero.
The chosen detector lies in the restricted common grid

$$
\mathscr U_\circ(T)=\mathscr U(T)\cap
 [\exp(v_T/2),\exp(4v_T)],
$$

where $\mathscr U(T)$ is Proposition 16's grid. Thus
$v_T/2\le\log U\le4v_T$ for every grid value used below.
This uses the unconditional single-scale proposition; neither
Hypothesis $\mathcal F$ nor Lemma 35 is needed.

For each $U\in\mathscr U_\circ(T)$ set

$$
k=\left\lfloor\frac{\log T}{\log(2U)}\right\rfloor,
\quad Q_U=P_U^k=\sum_n b_U(n)n^{-s},
\quad N=(2U)^k,\quad D=(U/2)^k.
$$

At the fixed start $k\ge1$, and

$$
\frac{T}{2U}<N\le T,\qquad
D=N4^{-k}>\frac{T}{2U}4^{-k},\qquad
k\log\log T\ll v_T.
\tag{OSH2}
$$

The coefficients vanish outside $[D,N]$. To bound them without a growing-order
divisor-square loss, directly use the classical identity
$\sum_{d\mid n}\Lambda(d)=\log n$. Induction gives
$\Lambda^{*k}(n)\le(\log n)^k$, where $*$ here is Dirichlet convolution.
With $C_w=\max\{1,\|w_0\|_\infty\}$, this yields

$$
|b_U(n)|\le C_w^k\Lambda^{*k}(n)
\le(C_w\log T)^k\quad(n\le N).
$$

The detection threshold for $Q_U$ is at least $\exp(-C v_T)$.
Its coefficients, and their real-part derivatives' coefficients, are bounded by a
fixed power of $N$ at the common start, because $\log N\sim\log T$ and
$k\log\log T=O(v_T)=o(\log T)$.

Apply the same published Lemma 27, multiplicity-aware local zero count,
real-part transport and classical polynomial mean-square inequality already used
in SAH4. The smoothing intervals have overlap $O((\log T)^3)$, including
multiplicity. The real-part derivative adds a logarithmic factor only.
The negligible error in Lemma 27 is smaller than half the detection threshold.
Uniformly for $3/5\le\sigma\le3/4$, the mean square is bounded by a fixed
logarithmic factor times

$$
(T+N)\sum_{n\ge D}|b_U(n)|^2n^{-2\sigma}
\ll T(C_w\log T)^{2k}D^{1-2\sigma}
\le T^{2(1-\sigma)}
 \exp\!\bigl(C(\log U+k\log\log T)\bigr).
$$

The convergent sum $\sum_{n\ge D}n^{-2\sigma}\ll D^{1-2\sigma}$ is uniform on
the displayed compact interval. OSH2, the detection threshold and the polynomial
number of grid values therefore give the quantitative subset count

$$
\boxed{
N_\circ(\sigma;T,2T)
:=\sum_{\substack{\rho\in\mathcal H_\circ(T)\\\beta\ge\sigma}}m_\rho
\ll T^{2(1-\sigma)}\exp(C_\circ v_T),
\qquad 3/5\le\sigma\le3/4.}
\tag{OSH3}
$$

This is a parameter application of the short detector and the existing mean-square
argument. It is not attributed to Corollary 5 as a quantitative statement for every
ordinary half-isolated zero.

### Spend that loss using VC2 on the same actual cores

Choose one fixed sufficiently large $T_\circ$ for the preceding application.
With the unchanged $H_{B,X}=\max\{51,\sqrt B/M^{19/10}\}$ and
$T_\rho=2^{\lfloor\log_2\gamma\rfloor}$, define

$$
\mathcal R_X^\circ
=2\sum_{i<m}\delta_i
\sum_{\substack{H_{B_i,X}<\gamma\le\tau_i,\ 3/5\le\beta\le3/4\\
T_\rho\ge T_\circ,\ \rho\in\mathcal H_\circ(T_\rho)}}
m_\rho|c_{B_i,a}(\rho)|.
\tag{OSH4}
$$

Reuse the positive integral representation of $B^{\beta-1/2}$ in the payment
following SAH4, and
the complete original bound $|c_{B,a}(\rho)|\le(a+2)B^{\beta-1/2}/\gamma$.
OSH3 then bounds one participating dyadic bin by
$C_a\exp(C_\circ v_T)(1+\log B)M^{19/20}$.
Indeed $T\ge H_{B,X}/2$ and $T\ll\sqrt B$, so the same maximum of
$(\sqrt B/T)^{2\sigma-1}$ is at most $C M^{19/20}$.
There are $O(1+\log B)$ bins, all finite at the original individual upper mask.

The necessary loss payment uses the already retained stronger VC2, not CP1 alone:

$$
\log B_{\max,X}^{\rm end}
\le K(\log X)^{5/3}(\log\log X)^{1/3},\qquad
v_T\ll_K(\log X)^{5/6}(\log\log X)^{2/3}.
$$

Since the original $\eta<1/2$ is fixed,

$$
\exp(C_\circ v_T)(1+\log B)^2=M_X^{o(1)}.
$$

At one common source start this factor is at most $M_X^{1/40}$. Summing the
original positive weights proves, including $\Theta=1$,

$$
\boxed{\mathcal R_X^\circ\ll M_X^{39/40}L_X=o(M_XL_X).}
\tag{OSH5}
$$

After choosing a common fixed dyadic start, every SAH1 all-scale zero satisfies
OSH1, so this pays at least that submultiset under VC2. OSH1 requires only one
local scale, rather than isolation at all the residual scales used in SAH3.
SIH2 already covers this class for fixed $\Theta<1$; the added application is the
weaker local condition at $\Theta=1$. No occurrence of an extra actual zero is
asserted. SAH2 remains independently valid under CP1's weaker clock ceiling.

The cut remains below the already paid BH1 auxiliary slice as in SIH4. All zeros
without a witness in OSH1's range, the low dyadic bins, lower frequencies and real
parts outside the displayed band remain in the exact complement. Overlapping
subsets do not produce additive reserves. The whole ordinary half-isolated class
at $\Theta=1$ and the original signed joint Robin comparison remain unproved.

## The ordinary half-isolated subhead has a source-relative allowance at supremum one

Keep JM1--JM7's original conditional source, its fixed
$\Theta\in(1/2,1]$, $1-\Theta<\eta<1/2$, $d>0$ and
$0<a<5\kappa/8$. Keep every original full window, maximizing tie,
positive outgoing weight and admissible individual height. Use exactly
SIH1's actual ordinary half-isolated zeros, real-part interval
$[3/5,3/4]$ and lower cut
$H_{B,X}=\max\{51,\sqrt B/M_X^{19/10}\}$; no extra isolation-scale
condition is imposed. This application uses the existing count SIH3,
full coefficient bound, unabridged height JM1 and HC1--HC2. It does not
assert SIH2's uniform absolute $o(M_XL_X)$ allowance at $\Theta=1$.

### Keep the small power of the actual core before spending its height

Write $M=M_X$, $\mu=1/2-\eta>0$, and, at one original core, put

$$
\begin{aligned}
r_X^{\rm hi}(B,\tau)
&=2\!\sum_{\substack{\rho\in\mathcal H,\ H_{B,X}<\gamma\le\tau\\
                      3/5\le\beta\le3/4}}
   m_\rho|c_{B,a}(\rho)|,\\
h_X(B)&=\frac d2X^{-\eta}\sqrt B\log B,\qquad
\mathscr H_X=\sum_{i<m}\delta_i h_X(B_i).
\end{aligned}
$$

For every fixed $r>0$, SIH3 and the coefficient bound already used
in SIH2 give, after a common source start,

$$
\boxed{r_X^{\rm hi}(B,\tau)\ll_{r,a} M^{19/20}B^r.}
\tag{HIA1}
$$

Here it suffices to take $r<1/10$. Choose a fixed finite real-part
partition with maximum width $\omega$ and a fixed count loss
$\epsilon>0$ such that $\omega+\epsilon/2\le r$ and $\epsilon<1/10$.
For $H_{B,X}=\sqrt B/M^{19/10}\ge51$, the pre-SC2 bound in SIH2 is

$$
C M^{(19/10)(2\sigma_j-1-\epsilon)}
 B^{\sigma_{j+1}-\sigma_j+\epsilon/2}
\le C M^{19/20}B^r.
$$

If $H_{B,X}=51$, its other already used bound is
$C B^{1/4}\le C M^{19/20}$. Constants cover the bounded initial
zero range. Multiplicities are retained as in SIH3. The positive sum
may be extended past $\tau$ only for this upper estimate; the actual
upper mask is unchanged. No moving-real-part density theorem,
polynomial ceiling SC2 or logarithmic ceiling CP1/VC2 is used.

Now fix $r=\mu/160$. Split the estimate at $B=X^2$, keeping both
parts of the original source. If $B\le X^2$, HIA1 gives

$$
\frac{r_X^{\rm hi}(B,\tau)}M
\ll X^{-3\mu/80}(\log X)^{-1/20}.
$$

If $B>X^2$, use $r<1/2$ and $\log B\ge2\log X$ to obtain

$$
\begin{aligned}
\frac{r_X^{\rm hi}(B,\tau)}{h_X(B)}
&\ll_{\eta,d,a}M^{19/20}X^\eta
  \frac{B^{r-1/2}}{\log B}\\
&\ll_{\eta,d,a}
 X^{-1/2-3\mu/80}(\log X)^{-1/20}.
\end{aligned}
$$

Consequently one fixed constant gives
$e_X=C_{\eta,d,a}X^{-3\mu/80}(\log X)^{-1/20}\to0$, with

$$
\boxed{r_X^{\rm hi}(B,\tau)\le e_X\bigl(M_X+h_X(B)\bigr),\qquad
\mathcal R_X^{\rm hi}
\le e_X\bigl(M_XL_X+\mathscr H_X\bigr).}
\tag{HIA2}
$$

These are uniform over all original cores, ties and legal heights,
including $\Theta=1$. The allowance depends on the same source's
retained positive height. No bound $\mathscr H_X=O(M_XL_X)$ is assumed,
and HIA2 is not reported as an absolute $o(M_XL_X)$ estimate.

### Remove exactly this subhead while retaining the full lower margin

Choose one fixed $C>8/5$ with $aC<1$. JM1 and its uniform
$\chi_{p,u}\to1$ give, beyond a common source start,

$$
G_a(B)\ge h_X(B)-aH_C,\qquad
\mathscr H_X\le\mathcal G_X+aH_CL_X.
\tag{HIA3}
$$

The remaining lag coefficient in JM1 is nonnegative at that start.
Thus the height is spent only within the original joint response;
it is not counted as another independent reserve.

Define the removed real contribution using the same actual terms:

$$
q_X^{\rm hi}(B,\tau)
=2\operatorname{Re}
 \!\sum_{\substack{\rho\in\mathcal H,\ H_{B,X}<\gamma\le\tau\\
                      3/5\le\beta\le3/4}}
 m_\rho c_{B,a}(\rho),\qquad
S_X^{\rm rem}(\boldsymbol\tau)
=S_X(\boldsymbol\tau)-\sum_{i<m}\delta_iq_X^{\rm hi}(B_i,\tau_i).
$$

In particular $|q_X^{\rm hi}|\le r_X^{\rm hi}$. HIA2--HIA3 and the
unchanged HC2 error give directly

$$
\begin{aligned}
S_X^{\rm rem}(\boldsymbol\tau)
&\ge\mathcal G_X-O_a(L_X)-\mathcal R_X^{\rm hi}\\
&\ge(1-e_X)\mathcal G_X-e_XM_XL_X-O_a(L_X).
\end{aligned}
\tag{HIA4}
$$

The fixed constants in the last line may also depend on the original
capacity supplier. Since $1-e_X>0$ eventually, JM7 can now be applied
with its direction preserved. For every fixed requested
$\varepsilon>0$, one common source start supplies

$$
\boxed{S_X^{\rm rem}(\boldsymbol\tau)
\ge(R_\eta-\varepsilon)M_XL_X}
\tag{HIA5}
$$

on every original qualifying full window, for every maximizing-tie
assignment and every admissible individual height assignment. In fact
JM7 also gives $\mathcal G_X\ge(R_\eta/2)M_XL_X$ eventually, so
HIA2--HIA3 imply $\mathcal R_X^{\rm hi}/\mathcal G_X=O(e_X)$.
The full ordinary half-isolated contribution in this high-frequency
mask is a vanishing fraction of the same complete source response,
even where its uniform absolute $o(M_XL_X)$ bound was not supplied.

An upper estimate for this exact remaining head with any fixed
constant below $R_\eta$, on the original cofinal full windows and with
all original tie and height quantifiers, would contradict HIA5. No
such estimate or favorable window is constructed here. All non-half-
isolated zeros, frequencies below $H_{B,X}$ and real parts outside
$[3/5,3/4]$ remain, with their original coefficients and masks.
SIH2, SAH and OSH remain their separate absolute allowances; overlapping
payments are not added as reserves. This is a source application of
existing estimates, not a new density theorem, a literature-priority
claim, a Lean verification or a proof of Robin or RH.


## The retained source height pays every zero in the same frequency mask

Keep JM1--JM7's original conditional source, all full windows, maximizing
ties, positive outgoing weights, actual zero multiplicities and individual
legal upper heights. In this application the originally supplied parameters
must satisfy

$$
\Theta\in(1/2,1],\qquad 1-\Theta<\eta<\frac9{28},\qquad
\mu=\frac12-\eta>\frac5{28}.
$$

The original restrictions on $d,\kappa,a$ are unchanged. This is a
restriction on the supplied $\eta$, not permission to reselect it. In
particular the application includes $\Theta=1$ on this range. Retain
SIH1's same lower cut

$$
H_{B,X}=\max\{51,\sqrt B/M_X^{19/10}\},\qquad
M_X=X^\mu\log X,
$$

and its same real-part interval $[3/5,3/4]$. Here the sum includes
**all** actual zeros in that mask, without any half-isolation assumption:

$$
\begin{aligned}
r_X^{\rm all}(B,\tau)
&=2\!\sum_{\substack{H_{B,X}<\gamma\le\tau\\
                       3/5\le\beta\le3/4}}
 m_\rho|c_{B,a}(\rho)|,\\
\mathcal R_X^{\rm all}
&=\sum_{i<m}\delta_i r_X^{\rm all}(B_i,\tau_i).
\end{aligned}
$$

The complete coefficient is still
$c_{B,a}(\rho)=s_BF_B(\rho)-aB^{\rho-1/2}/\rho$.
The result is a source application of the existing general density
estimates and the same retained positive height. No new density theorem
is asserted.

### Match the general density loss to the original positive height

Reuse IH3's Ingham input for $3/5\le\sigma\le7/10$ and DH3's
[Guth--Maynard input](../Analytic/guthmaynard2024largevalues.md#the-zero-density-input-for-cumulative-contributions)
for $7/10\le\sigma\le3/4$. Write

$$
D(\sigma)=
\begin{cases}
3(1-\sigma)/(2-\sigma),&3/5\le\sigma\le7/10,\\
15(1-\sigma)/(3+5\sigma),&7/10\le\sigma\le3/4,
\end{cases}
\qquad
U(\sigma)=\frac{19}{10}[1-D(\sigma)],\quad
E(\sigma)=\sigma-1+\frac{D(\sigma)}2.
$$

The two density exponents agree at $7/10$. Both published estimates
count actual zeros with multiplicity. Their existing fixed-parameter
reciprocal-height consequence is
$\sum_{\gamma>H,\,\beta\ge\sigma}m_\rho/\gamma
\ll_{\sigma,\epsilon}H^{D(\sigma)-1+\epsilon}$ for $H\ge51$.
Only finitely many fixed real-part parameters are used below.

On the first segment, direct substitution gives

$$
\frac{E(\sigma)}{1-U(\sigma)}
=\frac{5(1-\sigma)(2\sigma-1)}{39-48\sigma}
\le\frac19.
$$

The denominator is positive, and the last inequality is equivalent to
$90(\sigma-7/10)(\sigma-4/3)\ge0$. On the second segment,

$$
\frac{E(\sigma)}{1-U(\sigma)}
=\frac{5(1-\sigma)(9-10\sigma)}{6(43-55\sigma)}
\le\frac5{28}.
$$

Its denominator is positive; after clearing it, the last inequality is
$280(3/4-\sigma)(\sigma+1/35)\ge0$. Also $D$ is decreasing on
both segments, so $1-U\ge7/45$ throughout this interval. Consequently,
with one fixed positive parameter

$$
q=\frac7{90}\left(\mu-\frac5{28}\right)>0,
\qquad
(1-U(\sigma))\mu-E(\sigma)\ge2q.
\tag{AHA1}
$$

Use disjoint half-open bins with $7/10$ as an endpoint, closing the
final bin at $3/4$. Choose their maximum width $\omega>0$ and one
fixed $\epsilon>0$ so that $\omega+\epsilon/2\le q$ and
$D(\sigma_j)+\epsilon<1$ at every left endpoint. DH3's existing full
coefficient bound and reciprocal-height sum bound a bin by

$$
C B^{\sigma_{j+1}-1/2}H_{B,X}^{D(\sigma_j)-1+\epsilon}
\le C M_X^{U(\sigma_j)}B^{E(\sigma_j)+q}.
\tag{AHA2}
$$

Indeed, $H_{B,X}\ge\sqrt B/M_X^{19/10}$ and the height exponent
is negative. This also covers the branch $H_{B,X}=51$; bounded initial
heights are in the existing constant. The favorable factor
$M_X^{-19\epsilon/10}$ has only been discarded. Extending each
positive sum above $\tau$ is an upper estimate; no actual upper mask
is changed.

Let $r_{X,j}^{\rm all}$ denote the contribution of one bin, and write
$h_X(B)=(d/2)X^{-\eta}\sqrt B\log B$, as in HIA2. For
$B\le X$, divide each bound in AHA2 by $M_X$ and use AHA1 to get

$$
\frac{r_X^{\rm all}(B,\tau)}{M_X}
\ll X^{-q}(\log X)^{-7/45}.
$$

For $B>X$, $E(\sigma_j)+q<1/2$, so division by $h_X(B)$ gives

$$
\begin{aligned}
\frac{r_{X,j}^{\rm all}(B,\tau)}{h_X(B)}
&\ll X^\eta M_X^{U(\sigma_j)}
 \frac{B^{E(\sigma_j)+q-1/2}}{\log B}\\
&\ll X^{-(1-U(\sigma_j))\mu+E(\sigma_j)+q}
 (\log X)^{U(\sigma_j)-1}\\
&\ll X^{-q}(\log X)^{-7/45}.
\end{aligned}
$$

The displayed binwise estimates are summed over a fixed finite
partition. Here $0<E(\sigma)\le1/4$ and $q<7/180$ ensure the
negative power of $B$ used in the second case. This splits only the
estimate, retaining both parts of the original source. In particular,
no upper clock ceiling and no assumption $B\asymp X$ is used.

Thus, for one constant depending on the fixed original parameters
and suppliers,

$$
\boxed{
\begin{aligned}
e_X^{\rm all}&=C X^{-q}(\log X)^{-7/45}\longrightarrow0,\\
r_X^{\rm all}(B,\tau)&\le e_X^{\rm all}[M_X+h_X(B)],\\
\mathcal R_X^{\rm all}
&\le e_X^{\rm all}[M_XL_X+\mathscr H_X].
\end{aligned}}
\tag{AHA3}
$$

The estimates are uniform on all original windows, ties and legal
individual height assignments on the stated original exponent range,
including $\Theta=1$. As in HIA2, $\mathscr H_X$ need not be
$O(M_XL_X)$; AHA3 is not an absolute $o(M_XL_X)$ assertion.

### Remove the whole masked class in the unchanged signed account

Apply HIA3's already established
$\mathscr H_X\le\mathcal G_X+O_a(L_X)$ and HIA4--HIA5's same
comparison, now with AHA3's actual all-zero allowance. If
$S_X^{\rm rem,all}(\boldsymbol\tau)$ deletes precisely the real
contribution of the zeros in this same mask from the original full
head, then

$$
\begin{aligned}
S_X^{\rm rem,all}(\boldsymbol\tau)
&\ge(1-e_X^{\rm all})\mathcal G_X
 -e_X^{\rm all}M_XL_X-O_a(L_X),\\
S_X^{\rm rem,all}(\boldsymbol\tau)
&\ge(R_\eta-\varepsilon)M_XL_X
\quad\text{eventually for every fixed }\varepsilon>0,\\
\mathcal R_X^{\rm all}/\mathcal G_X&=O(e_X^{\rm all})\longrightarrow0.
\end{aligned}
\tag{AHA4}
$$

All original full-window, maximizing-tie and legal-height quantifiers
are retained. The positive height is used only inside the same
complete response. This controls non-half-isolated zeros in the mask
as well as the half-isolated zeros already covered by HIA1--HIA5.
It leaves that earlier result's wider $\eta<1/2$ scope intact.
The fact that the estimate covers a larger class does not assert that
any added zeros actually exist or carry a positive fraction of the
original response.

The whole masked class is removed, but frequencies below $H_{B,X}$,
real parts outside $[3/5,3/4]$, and their original complete signed
contributions remain. No favorable cofinal full window or sufficient
upper bound for this remaining head is supplied. Overlapping allowances
are not added as independent reserves. This is a paper application of
existing general density and source inequalities, with no new density
theorem, literature-priority claim, Lean verification, all-integer Robin
inequality or RH proof.


## The original height pays the complete lower real-part head

Keep JM1--JM7's original conditional source, fixed
$\Theta\in(1/2,1]$, $1-\Theta<\eta<1/2$, $d>0$ and the original
$0<a<5\kappa/8$. Keep every full window, maximizing tie, positive
outgoing weight, actual zero multiplicity and legal individual upper
height. No stronger restriction on the supplied $\eta$ is imposed.
Put

$$
\mu=\frac12-\eta>0,\qquad
\sigma_0=1-\eta=\frac12+\mu,\qquad
\sigma_* =\frac12+\frac\mu2.
$$

At the original upper height, define the entire inclusive lower
real-part contribution, without a lower frequency cut:

$$
\begin{aligned}
r_X^{\rm low}(B,\tau)
&=2\!\sum_{\substack{0<\gamma\le\tau\\\beta\le1-\eta}}
 m_\rho|c_{B,a}(\rho)|,\\
\mathcal R_X^{\rm low}
&=\sum_{i<m}\delta_i r_X^{\rm low}(B_i,\tau_i),\qquad
c_{B,a}(\rho)=s_BF_B(\rho)-aB^{\rho-1/2}/\rho.
\end{aligned}
$$

This includes all actual zeros in the stated region, including low
frequencies and the boundary $\beta=1-\eta$. It uses neither
half-isolation nor an upper clock ceiling.

### Reuse reciprocal-height summability away from the critical line

Reuse the general fixed-parameter Ingham input already recorded in
IH1--IH4, [Chourasiya--Simonič, Corollary 1 and Table 1](https://arxiv.org/html/2507.15184v2).
Since $\sigma_*>1/2$, its density exponent
$d_I(\sigma_*)=3(1-\sigma_*)/(2-\sigma_*)$ is strictly less than
one. DH3's existing reciprocal-height consequence, with a fixed
positive loss smaller than $1-d_I(\sigma_*)$, therefore supplies

$$
\sum_{\substack{\gamma>0\\\beta\ge\sigma_*}}
\frac{m_\rho}{|\rho|}<\infty.
$$

Bounded initial ordinates are included in the constant. This is the
standard density summation already used in DH3 and IH3, not a new
summation theorem. SR1 also already uses the complete sums
$\sum_{\gamma>0}m_\rho/\gamma^2<\infty$ and
$\sum_{0<\gamma\le\tau}m_\rho/|\rho|\ll1+\log^2(2+\tau)$,
with actual multiplicities.

Apply these existing bounds to the two parts
$\beta<\sigma_*$ and $\sigma_*\le\beta\le\sigma_0$.
SR1's original degree-two and degree-one coefficient bounds give,
uniformly at every original $\tau\asymp\sqrt B$,

$$
\begin{aligned}
r_X^{\rm low}(B,\tau)
&\ll_{a,\eta}
 B^{\mu/2}(1+\log^2 B)+B^\mu\\
&\ll_{a,\eta} B^\mu
\quad\text{beyond one fixed core start}.
\end{aligned}
\tag{LHA1}
$$

The first term is absorbed because $\mu>0$ is fixed. The original
subtraction remains inside each coefficient. No infinite
reciprocal-height sum over the critical-line zeros is asserted.

### Pay the inclusive endpoint with the same source height

Keep $M_X=X^\mu\log X$ and the original
$h_X(B)=(d/2)X^{-\eta}\sqrt B\log B$ from HIA2.
For $B\le X$, LHA1 gives
$r_X^{\rm low}(B,\tau)/M_X\ll1/\log X$. For $B>X$, it gives

$$
\frac{r_X^{\rm low}(B,\tau)}{h_X(B)}
\ll_{a,\eta,d}\frac{X^\eta B^{-\eta}}{\log B}
\le\frac{C_{a,\eta,d}}{\log X}.
$$

Here $\eta>0$. Both parts of the original source remain; the split
is used only in the estimate. All original core clocks escape to
infinity uniformly, so LHA1's core start can be included in one common
source start. Summing the unchanged positive outgoing weights gives

$$
\boxed{
\mathcal R_X^{\rm low}
\le\frac{C_{a,\eta,d}}{\log X}
 [M_XL_X+\mathscr H_X],\qquad
\frac{\mathcal R_X^{\rm low}}{\mathcal G_X}
=O_{a,\eta,d}\!\left(\frac1{\log X}\right)\longrightarrow0.}
\tag{LHA2}
$$

The second statement reuses HIA3's
$\mathscr H_X\le\mathcal G_X+O_a(L_X)$ and JM7's
$\mathcal G_X\ge(R_\eta/2)M_XL_X$ eventually. The height is spent
only inside that same complete response. No assumption
$\mathscr H_X=O(M_XL_X)$ or absolute $o(M_XL_X)$ conclusion is made.

Let $S_X^{\rm rem,low}(\boldsymbol\tau)$ be the original head after
deleting precisely the real contribution of this entire lower
real-part class. HC2 and the already used HIA4--HIA5 comparison apply
with LHA2's allowance. Thus, for every fixed $\varepsilon>0$,

$$
\boxed{S_X^{\rm rem,low}(\boldsymbol\tau)
\ge(R_\eta-\varepsilon)M_XL_X\quad\text{eventually}.}
\tag{LHA3}
$$

This holds on every original qualifying full window, for every
maximizing-tie assignment and every admissible individual height
assignment, throughout the original parameter range including
$\Theta=1$. It pays a full fixed-width lower real-part head, including
its low frequencies, beyond SR3's ceiling-dependent cut and CP3's
shrinking band. The earlier absolute and source-relative estimates
remain valid under their own hypotheses; overlapping contributions
are not counted twice.

The original source still has $1-\eta<\Theta$. In particular MB3's
fixed-zero obstruction is not removed: its cut satisfies
$\beta_c-(1-\eta)=\mu(\Theta+\eta-1)/(1-\eta)>0$.
The exact remaining head has $\beta>1-\eta$ and its original upper
masks and complete coefficients. No sufficient signed upper bound
for that head, favorable cofinal full window, all-integer Robin
inequality or RH proof is supplied. This is a paper source application
of existing density, coefficient and joint-height estimates, with no
new density theorem, literature-priority claim or Lean verification.


## A uniform near-one density input pays a lower high-frequency cut

Keep JM1--JM7's original conditional source, its fixed
$\Theta\in(1/2,1]$, $1-\Theta<\eta<1/2$, $d>0$ and
$0<a<5\kappa/8$. Keep every full window, maximizing tie, positive
outgoing weight, actual zero multiplicity and legal individual upper
height. Write $M=M_X=X^{1/2-\eta}\log X$, $L=L_X$ and
$b_X=\min_{i<m}B_i$. The original source already gives
$\sqrt{b_X}/M\to\infty$, as used in BH1 and SIH4. Put

$$
\sigma_\circ=\frac{9999}{10000},\qquad
H_{B,X}=\max\{51,\sqrt B/M\}.
$$

At one common source start, $H_{B,X}=\sqrt B/M\to\infty$
uniformly over all original cores and is below every original legal
upper height $\tau\asymp\sqrt B$. Define the actual complete-coefficient
allowance

$$
\begin{aligned}
r_X^{\rm edge}(B,\tau)
&=2\!\sum_{\substack{H_{B,X}<\gamma\le\tau\\\beta\ge\sigma_\circ}}
 m_\rho|c_{B,a}(\rho)|,\\
\mathcal R_X^{\rm edge}
&=\sum_{i<m}\delta_i r_X^{\rm edge}(B_i,\tau_i),\qquad
c_{B,a}(\rho)=s_BF_B(\rho)-aB^{\rho-1/2}/\rho.
\end{aligned}
$$

There is no fixed upper real-part endpoint below one and no
half-isolation requirement.

### Reuse Ford's uniform near-unity bound and the zero-free region

Kevin Ford, *Vinogradov's integral and bounds for the Riemann zeta
function*, [arXiv:1910.08209v1](https://arxiv.org/pdf/1910.08209v1),
printed p.2, consequence (iii) of Theorem 1, records

$$
N(\sigma,T)\ll T^{58.05(1-\sigma)^{3/2}}\log^{15}T
\qquad(9/10\le\sigma\le1).
\tag{NE1}
$$

The source count uses $\sigma\le\Re\rho\le1$ and
$|\Im\rho|\le T$, so it bounds the positive-height count used here,
with multiplicities. This uniform estimate is distinct from
HR1's finitely many fixed-$\sigma$ bounds with $T^\varepsilon$ loss.
For $\sigma_\circ\le\sigma<1$,
$58.05\sqrt{1-\sigma}\le0.5805<1$, hence the same input implies

$$
N(\sigma,T)\ll T^{1-\sigma}\log^{15}T
\quad\text{uniformly for }\sigma_\circ\le\sigma<1.
$$

The standard dyadic reciprocal-height argument already used in DH3
therefore gives, uniformly in that entire real-part interval,

$$
A(\sigma,H):=
\sum_{\substack{\gamma>H\\\beta\ge\sigma}}
 \frac{m_\rho}{\gamma}
\ll H^{-\sigma}(\log H)^{15}
\qquad(H\ge51).
\tag{NE2}
$$

Indeed, the dyadic terms have ratios bounded away from one because
$\sigma\ge\sigma_\circ>0$; their polynomial logarithmic factors
have a common summable majorant. No moving $T^\varepsilon$ loss or
moving implicit constant is introduced.

The same primary, printed pp.1--2, records the classical
Vinogradov--Korobov zero-free region
$1-\beta\gg(\log\gamma)^{-2/3}(\log\log\gamma)^{-1/3}$
for $\gamma\ge3$, with an absolute positive constant. Since the
actual mask has $51<\gamma\le\tau<\sqrt B$, all its actual zeros
satisfy, after decreasing a fixed positive constant if necessary,

$$
\beta\le1-\nu_B,\qquad
\nu_B=\frac{c_0}{(\log B)^{2/3}(\log\log B)^{1/3}}.
\tag{NE3}
$$

These analytic results remain external inputs; their proofs are not
reproved or Lean-certified here. In particular NE3 is a cap only on
the finite actual mask. It is not imposed on the zeros above $\tau$
when NE2 is used as a positive upper bound.

### Bound the actual finite layer integral before summing windows

Reuse DH3's full-coefficient estimate
$|c_{B,a}(\rho)|\le(a+2)B^{\beta-1/2}/\gamma$ for $\gamma\ge1$.
If $1-\nu_B<\sigma_\circ$, the selected class is empty.
Otherwise the positive layer identity for $B^{\beta-1/2}$ gives

$$
\begin{aligned}
r_X^{\rm edge}(B,\tau)\ll_a{}&
 B^{\sigma_\circ-1/2}A(\sigma_\circ,H_{B,X})\\
 &+\log B\int_{\sigma_\circ}^{1-\nu_B}
       B^{\sigma-1/2}A(\sigma,H_{B,X})\,d\sigma.
\end{aligned}
\tag{NE4}
$$

Every reciprocal-height tail on the right is an upper bound for the
same finite masked layer. Their extension to infinite heights is
used only for that positive upper estimate. For
$\sigma_\circ\le\sigma\le1-\nu_B$, NE2 and
$H_{B,X}=\sqrt B/M$ give

$$
\begin{aligned}
B^{\sigma-1/2}H_{B,X}^{-\sigma}
&=M^{\sigma}B^{-(1-\sigma)/2}\\
&\le M\exp[-\nu_B\log B/2],
\qquad \log H_{B,X}\le\tfrac12\log B.
\end{aligned}
$$

Consequently

$$
\boxed{r_X^{\rm edge}(B,\tau)
\ll_a M(\log B)^{16}
 \exp\!\left[-\frac{c_0}{2}
      \left(\frac{\log B}{\log\log B}\right)^{1/3}\right].}
\tag{NE5}
$$

The function multiplying $M$ tends to zero as $B\to\infty$.
Since all original cores satisfy $B_i\ge b_X\to\infty$ and
$\sum_i\delta_i=L$, NE5 proves the uniform absolute allowance

$$
\boxed{\mathcal R_X^{\rm edge}=o(M_XL_X).}
\tag{NE6}
$$

All constants and source starts retain the original fixed parameters;
no uniformity as $\eta\downarrow0$ is asserted. No upper clock ceiling,
restriction $\Theta<1$, or reselection of the supplied $\eta$ is used.
Thus the estimate includes the original $\Theta=1$ case.

BH1's already paid auxiliary interval starts at
$T^0_{B,X}=\sqrt B\,\mathsf Y_X^2/M$, with
$\mathsf Y_X\to\infty$. Here
$H_{B,X}/T^0_{B,X}=\mathsf Y_X^{-2}\to0$ uniformly.
NE6 therefore also controls the stated near-one class below those
auxiliary cuts. This cut is only a mask for an absolute estimate;
no new CHJ explicit formula or height-admissibility claim is made.
It extends HR3's compact-band control to real parts approaching one,
with its own stated lower cut.

Deleting exactly this actual class changes the original weighted real
head by $o(M_XL_X)$. HC2 and JM7 then retain its original lower margin,
up to an arbitrarily small fixed loss, on every original full window,
tie and admissible height assignment. If it is combined with LHA3,
use disjoint deletion masks: retain only $\beta>1-\eta$ in this
additional deletion, so overlaps are not paid twice. The resulting
remaining head has $\beta>1-\eta$ and either
$\beta<\sigma_\circ$ or $\gamma\le H_{B,X}$.
Every fixed actual zero still eventually lies below $H_{B,X}$.
No signed upper bound for that remaining head, favorable cofinal
window, full Robin inequality or RH proof is supplied. This is an
application of classical density and zero-free inputs to the same
source, without a new density theorem or literature-priority claim.


## The retained response pays all real parts above the same local cut

Keep JM1--JM7's original conditional source, all full windows,
maximizing ties, positive outgoing weights, actual multiplicities and
legal individual upper heights. Impose the additional restriction on
the originally supplied exponent

$$
\boxed{\eta<\eta_D(\Theta):=
\frac{2-\min\{\Theta,7/10\}}3.}
\tag{FHA1}
$$

For $\Theta\ge7/10$, including $\Theta=1$, this reads
$\eta<13/30$. For $\Theta<7/10$, it reads
$\eta<(2-\Theta)/3$. The original condition $1-\Theta<\eta<1/2$
is retained; no supplied parameter is reselected. This is a
`repo-derived` paper application of the existing Ingham and
[Guth--Maynard fixed-real-part density inputs](../Analytic/guthmaynard2024largevalues.md#the-zero-density-input-for-cumulative-contributions),
the retained positive source height, LHA2 and NE6. It introduces no
new density theorem, literature-priority claim or Lean verification.

Write $M=M_X=X^\mu\log X$, $\mu=1/2-\eta$, $L=L_X$ and retain
NE1--NE6's same lower cut

$$
H_{B,X}=\max\{51,\sqrt B/M\}.
$$

The original source gives $\sqrt{b_X}/M\to\infty$, so uniformly
over all actual cores this equals $\sqrt B/M$ eventually and is
below every original legal $\tau\asymp\sqrt B$. No upper clock
ceiling is used. Define the entire actual high-frequency allowance

$$
\mathcal R_X^{\rm high}
=2\sum_{i<m}\delta_i
 \sum_{H_{B_i,X}<\gamma\le\tau_i}
 m_\rho|c_{B_i,a}(\rho)|,
\qquad
c_{B,a}(\rho)=s_BF_B(\rho)-aB^{\rho-1/2}/\rho.
$$

There is no restriction on the real part in this definition. The
complete coefficient and original upper masks remain unchanged.

### The compact middle class has a strict source-height exponent gap

Set $u=1-\eta$ and $v=\min\{\Theta,\sigma_\circ\}$, with NE1's
$\sigma_\circ=9999/10000$. The actual middle class is
$u<\beta<\sigma_\circ$; its upper endpoint also respects
$\beta\le\Theta$. If $u\ge v$, that class is empty and its allowance
is zero. Otherwise work on the fixed compact interval $[u,v]$.

Reuse the published density exponents, with their existing
reciprocal-height consequence at finitely many fixed real parts:

$$
D(\sigma)=
\begin{cases}
3(1-\sigma)/(2-\sigma),&\sigma\le7/10,\\
15(1-\sigma)/(3+5\sigma),&\sigma\ge7/10,
\end{cases}
\qquad E(\sigma)=\sigma-1+\frac{D(\sigma)}2.
$$

The two exponents agree at $7/10$, and $0<D<1$ on $[u,v]$.
Moreover

$$
\frac{1-\sigma}{D(\sigma)}=
\begin{cases}
(2-\sigma)/3,&\sigma\le7/10,\\
(3+5\sigma)/15,&\sigma\ge7/10.
\end{cases}
$$

FHA1 therefore gives
$\mu D(\sigma)-E(\sigma)=1-\sigma-\eta D(\sigma)>0$ throughout
this interval. Since also $\mu D>0$, compactness gives a fixed
positive gap

$$
r_0:=\min_{\sigma\in[u,v]}
 \{\mu D(\sigma)-\max(E(\sigma),0)\}>0.
\tag{FHA2}
$$

Choose a fixed $q>0$ with $4q\le r_0$ and
$\max_{[u,v]}E+q<1/2$. Use finitely many disjoint half-open bins,
closing the last endpoint when needed, with $7/10$ as an endpoint
whenever it lies inside the interval. Choose the maximum width
$\omega$ and one fixed density loss $\epsilon>0$ so that
$\omega+\epsilon/2\le q$ and
$D(\sigma_j)+\epsilon<1$ at every left endpoint. No uniformity of
a moving-real-part $o(1)$ is assumed.

Let $r_{X,j}^{\rm mid}(B,\tau)$ be twice the absolute complete
coefficient sum in one actual middle-class bin. Write
$D_j=D(\sigma_j)$ and $E_j=E(\sigma_j)$. DH3's existing bound
$|c_{B,a}(\rho)|\le(a+2)B^{\beta-1/2}/\gamma$ and the existing
reciprocal-height estimate give

$$
\begin{aligned}
r_{X,j}^{\rm mid}(B,\tau)
&\ll B^{\sigma_{j+1}-1/2}
 H_{B,X}^{D_j-1+\epsilon}\\
&\le M^{1-D_j}B^{E_j+q}.
\end{aligned}
$$

The favorable $M^{-\epsilon}$ is discarded only after the exact
substitution $H_{B,X}=\sqrt B/M$. Extending the positive
reciprocal-height sum above $\tau$ is an upper bound for the same
finite mask; it changes no original height assignment.

For $B\le X$, use
$B^{E_j+q}\le X^{\max(E_j,0)+q}$, giving

$$
\frac{r_{X,j}^{\rm mid}(B,\tau)}M
\ll X^{-\mu D_j+\max(E_j,0)+q}(\log X)^{-D_j}
\ll X^{-3q}.
$$

Here $E_j$ can be negative near one; replacing $B^{E_j}$ by
$X^{E_j}$ would have the wrong direction. For $B>X$, retain
$h_X(B)=(d/2)X^{-\eta}\sqrt B\log B$ from HIA2. Since
$E_j+q<1/2$,

$$
\begin{aligned}
\frac{r_{X,j}^{\rm mid}(B,\tau)}{h_X(B)}
&\ll X^\eta M^{1-D_j}
 \frac{B^{E_j+q-1/2}}{\log B}\\
&\ll X^{-\mu D_j+E_j+q}(\log X)^{-D_j}
\ll X^{-3q}.
\end{aligned}
$$

Both parts of the original core source are retained. Summing the
fixed finite bins and actual positive outgoing weights proves, with
$\mathscr H_X=\sum_{i<m}\delta_i h_X(B_i)$,

$$
\boxed{\mathcal R_X^{\rm mid}
\le C X^{-q}[M_XL_X+\mathscr H_X].}
\tag{FHA3}
$$

An empty middle class satisfies this with zero allowance.

### Combine disjoint actual classes inside the same complete response

Partition the high-frequency mask into
$\beta\le1-\eta$, $1-\eta<\beta<\sigma_\circ$, and
$\beta>1-\eta$, $\beta\ge\sigma_\circ$. Bound these by LHA2's
entire lower-real-part allowance, FHA3 and NE6, respectively. The
actual classes are disjoint even when $1-\eta\ge\sigma_\circ$;
that case has no middle class. Consequently

$$
\boxed{
\begin{aligned}
\mathcal R_X^{\rm high}
&\le\left(\frac C{\log X}+CX^{-q}\right)
 [M_XL_X+\mathscr H_X]+o(M_XL_X),\\
\frac{\mathcal R_X^{\rm high}}{\mathcal G_X}&\longrightarrow0.
\end{aligned}}
\tag{FHA4}
$$

The second line spends only HIA3's already retained
$\mathscr H_X\le\mathcal G_X+O_a(L_X)$ and JM7's
$\mathcal G_X\ge(R_\eta/2)M_XL_X$ eventually. It does not assume
$\mathscr H_X=O(M_XL_X)$ or assert an absolute $o(M_XL_X)$ bound
for the whole high-frequency allowance.

Deleting precisely this full high-frequency real contribution from
the original head retains its lower margin, up to any fixed
positive loss, by HC2 and FHA4. If the entire LHA lower-real-part
class is deleted as well, charge it once and add only the disjoint
middle and near-one high-frequency classes. The exact remaining head
then has mask

$$
\boxed{\beta>1-\eta,\qquad
0<\gamma\le H_{B_i,X},\qquad
S_X^{\rm rem}(\boldsymbol\tau)
\ge(R_\eta-\varepsilon_0)M_XL_X\quad\text{eventually}}
\tag{FHA5}
$$

for every fixed $\varepsilon_0>0$, on every original qualifying full
window, maximizing-tie assignment and legal individual height
assignment satisfying FHA1. This removes the middle high-frequency
class left after LHA3 and NE6 at the same lower cut. AHA4 retains its
own smaller cut $\sqrt B/M_X^{19/10}$ on its narrower real-part band
and supplied-parameter range; it is not replaced by a stronger claim
at that smaller cut.

Every fixed actual zero with $\beta>1-\eta$ still eventually lies
in FHA5's remaining low-frequency mask. No sufficient signed upper
estimate for that head or favorable cofinal window is supplied.
The bounds are not claimed
uniform as FHA1 approaches equality or the supplied parameters vary.


## One common polynomial-height raw head retains the original response

Keep FHA1's restriction on the originally supplied exponent and all of
JM1--JM7's original conditional source:

$$
1-\Theta<\eta<\min\{1/2,\eta_D(\Theta)\},\qquad
\eta_D(\Theta)=\frac{2-\min\{\Theta,7/10\}}3.
$$

Every original full window, maximizing tie, positive outgoing weight
$\delta_i$, actual zero multiplicity and complete coefficient
$c_{B_i,a}(\rho)$ remains. Write $M=M_X=X^\mu\log X$,
$\mu=1/2-\eta>0$, $L=L_X$, $u=1-\eta$ and
$h_X(B)=(d/2)X^{-\eta}\sqrt B\log B$,
$\mathscr H_X=\sum_{i<m}\delta_i h_X(B_i)$.
Define one common summation cut and the finite raw head

$$
\begin{aligned}
T_X&=\max\{51,X^\eta\},\\
\mathcal P_X
&=2\operatorname{Re}
 \sum_{\substack{0<\gamma\le T_X\\\beta>u}}
 m_\rho\sum_{i<m}\delta_i c_{B_i,a}(\rho).
\end{aligned}
\tag{CPH1}
$$

The original legal $\tau_i\asymp\sqrt{B_i}$ are retained in the
explicit formulas. The cut $T_X$ need not be below every $\tau_i$;
it is not claimed CHJ-admissible. Both shortening and extension of
the original masks are paid below before exchanging the finite sums.

This is a `repo-derived` paper application of the same published
Ingham, Guth--Maynard and Ford density inputs, the
Vinogradov--Korobov zero-free region, and the existing coefficient
and source-height accounts. Their proofs are reused, not reproved.
There is no new density theorem, literature-priority claim or Lean
verification.

### Pay the right-part truncation at the common cut

For each original core and legal height put

$$
r_X^{\rm cut}(B,\tau)
=2\!\sum_{\substack{T_X<\gamma\le\tau\\\beta>u}}
 m_\rho|c_{B,a}(\rho)|.
$$

If $u<v:=\min\{\Theta,\sigma_\circ\}$, reuse FHA2's fixed
compact interval $[u,v]$, its density exponent $D(\sigma)$,
$E(\sigma)=\sigma-1+D(\sigma)/2$ and positive gap $r_0$.
The actual middle class has $u<\beta<\sigma_\circ$ and respects
$\beta\le\Theta$; if empty its allowance is zero. On this compact
interval,

$$
1-\sigma-\eta D(\sigma)\ge r_0,
\qquad
\mu-\max\{E(\sigma),0\}>r_0.
$$

The first follows from FHA2 since $\max(E,0)\ge E$; the second
uses $D<1$. Choose one fixed finite bin partition, respecting the
$7/10$ junction and actual endpoint masks, and a fixed density loss
$\epsilon>0$. Choose their maximum width $\omega$ and loss small
enough that $D_j+\epsilon<1$,
$\omega+\eta\epsilon<r_0/2$,
$\omega+\epsilon/2<r_0/2$ and $v+\omega<1$.
DH3's full-coefficient and reciprocal-height bounds then give

$$
r_{X,j}^{\rm cut}(B,\tau)
\ll B^{\sigma_j+\omega-1/2}
 X^{\eta(D_j-1+\epsilon)}.
$$

For $B\le X$, division by $M$ bounds this by
$C X^{\sigma_j-1+\eta D_j+\omega+\eta\epsilon}/\log X$.
For $B>X$, division by $h_X(B)$ gives the same upper bound,
since $\sigma_j+\omega-1<0$. Thus the fixed finite middle-bin
sum is at most $CX^{-q}[M+h_X(B)]$ for some fixed $q>0$.
No upper clock ceiling or $B\asymp X$ assumption is used.

For the remaining right-part class $\beta\ge\sigma_\circ$,
reuse NE2 and the finite actual-mask cap NE3. Its positive layer
bound is NE4 with $T_X$ in place of the lower cut. Only the
actual layers with $\sigma\le1-\nu_B$ occur. For $B\le X$,

$$
\frac{B^{\sigma-1/2}X^{-\eta\sigma}}M
=\frac{(B/X)^{\sigma-1/2}}
 {\log X}X^{-(1-\eta)(1-\sigma)}
\le\frac{\exp[-(1-\eta)\nu_X\log X]}{\log X}.
$$

Here $\nu_B\ge\nu_X$ beyond one common start. NE2's logarithmic
factor and the layer's $\log B$ cost are bounded by a fixed power
of $\log X$, which this exponential absorbs. For $B>X$,

$$
\frac{B^{\sigma-1/2}X^{-\eta\sigma}}{h_X(B)}
=\frac2{d\log B}
 \exp[-(1-\sigma)(\log B-\eta\log X)]
\le\frac2{d\log B}
 \exp[-(1-\eta)\nu_B\log B].
$$

Again the exponential absorbs the fixed logarithmic costs,
uniformly for $B\ge X$. An empty actual edge mask contributes
zero. This proves, with some $e_X\to0$ depending only on the
original fixed parameters,

$$
\sum_{i<m}\delta_i r_X^{\rm cut}(B_i,\tau_i)
\le e_X[M_XL_X+\mathscr H_X].
\tag{CPH2}
$$

The zero-free cap is used only for the actual finite mask below
$\tau_i$. Infinite reciprocal-height tails remain positive upper
bounds on its layers, without imposing that cap on other zeros.

### Pay extensions above smaller original legal heights

Define the disjoint extension allowance

$$
r_X^{\rm ext}(B,\tau)
=2\!\sum_{\substack{\tau<\gamma\le T_X\\\beta>u}}
 m_\rho|c_{B,a}(\rho)|.
$$

The original legal-height lower bound gives $\tau\ge\sqrt B/8$
eventually. Thus a nonempty extension requires
$B<64X^{2\eta}<X$ eventually. All original core clocks escape
uniformly, so the same lower-height and density starts apply.

On a nonempty compact middle class the same fixed bins give

$$
r_{X,j}^{\rm ext}(B,\tau)
\ll B^{\sigma_j+\omega-1/2}
       \tau^{D_j-1+\epsilon}
\ll B^{E_j+\omega+\epsilon/2}.
$$

Since $B\le X$, its ratio to $M$ is at most
$C X^{\max(E_j,0)+\omega+\epsilon/2-\mu}/\log X=o(1)$,
by the second compact gap above. This also keeps the correct
inequality direction when $E_j<0$.

For the near-one extension, use NE2 at $\tau$ and the full layer
integral only up to $1$. No finite-mask zero-free cap from the
old height is imposed on the newly added zeros. Uniformly in
$\sigma_\circ\le\sigma<1$,

$$
B^{\sigma-1/2}\tau^{-\sigma}
\le 8^\sigma B^{-(1-\sigma)/2}\le8.
$$

The boundary layer and integral therefore cost
$O_a((\log B)^{16})=O_a((\log X)^{16})=o(M)$, since $\mu>0$
is fixed. Consequently

$$
\sum_{i<m}\delta_i r_X^{\rm ext}(B_i,\tau_i)
=o(M_XL_X).
\tag{CPH3}
$$

This extension is a finite sum of the original complete
coefficients. It changes no explicit-formula height or error term.

### Aggregate the same actual zero set before taking its sign

LHA2 already pays the entire inclusive class $\beta\le u$ in
the original heads. The remaining right-part head differs from
CPH1 by precisely the cut and extension masks above. Each term is
charged once. Positivity of the unchanged weights, HC2, CPH2 and
CPH3 give

$$
|\mathcal P_X-\mathcal G_X|
\le\left(\frac C{\log X}+e_X\right)
 [M_XL_X+\mathscr H_X]+o(M_XL_X)+O_a(L_X).
$$

Reuse HIA3's $\mathscr H_X\le\mathcal G_X+O_a(L_X)$ and JM7's
$\mathcal G_X\ge(R_\eta/2)M_XL_X$ eventually. It follows that

$$
\boxed{
\frac{\mathcal P_X}{\mathcal G_X}\longrightarrow1,
\qquad
\forall\varepsilon_0>0\quad
\mathcal P_X\ge(R_\eta-\varepsilon_0)M_XL_X
\quad\text{eventually}.}
\tag{CPH4}
$$

Uniformity retains every original full window, maximizing tie and
admissible individual height assignment satisfying FHA1, including
$\Theta=1$. The common raw head itself no longer depends on the
height assignment. The error is source-relative; an absolute
$o(M_XL_X)$ error for the whole comparison is not asserted.

DH4's raw common head remains under its narrower DH1 hypotheses
and clock ceiling, with its own absolute error. MT7's common head
retains its smoothed coefficients and maximum-core-dependent cut.
CPH1--CPH4 instead provide one raw polynomial-height actual zero
set without a subunit zero-supremum or clock ceiling, paying the
extensions when the cut exceeds some original heights. They do not
replace DH4's stronger absolute comparison on its own scope.

Every fixed actual zero with $\beta>1-\eta$ eventually belongs
to this growing common set. The original outgoing weights and
complete complex coefficients must be aggregated on that same
set. No sufficient signed upper estimate for their aggregate,
favorable cofinal window, all-integer Robin bound or RH proof is
supplied. The remaining task is the signed common-head estimate,
not another high-frequency or lower-real-part payment.


## The complete response has a source-relative change from core to total clock

Keep JM1--JM7's original conditional RH-failure source and all its
full windows, maximizing ties and positive outgoing weights. Add only
the restriction on the originally supplied exponent

$$
\boxed{1-\Theta<\eta<13/30,\qquad \Theta\le1.}
\tag{WRC1}
$$

No supplied parameter is reselected. Keep $0<a<5\kappa/8$,
$M=M_X=X^{1/2-\eta}\log X$, $L=L_X$ and the complete response

$$
G_a(x)=s_x\int_x^\infty E(v)k(v)dv-\frac{aE(x)}{\sqrt x},
\quad s_x=\sqrt x\log x,\quad E=x-\psi.
$$

Both the full future integral and the original compensation remain.
For each original label write $A=B+t$, $t=\log p$ and
$u=N_A^{\rm str}$, so $K(A)=B$. Define
$\Delta=K(A)-K(B)=B-K(B)\ge0$ and $Q=K-\psi$ as before.
The same symbols $\Delta$ and $L$ here do not denote the
zero-supremum defect or the local $\log B$.

The following is a `repo-derived` paper application of AO1's exact
account, JM1's coercivity, the existing Guth--Maynard short-interval
input consumed in SI2 and JM6, and the already used quadrature.
There is no new prime-counting theorem, literature-priority claim
or Lean verification. In particular SI1's global clock ceiling is
not extended: the count is used only on bounded $B/X$, and the
remaining original cores are paid by their own positive height.

### Keep the full response in the exact recentering identity

Fix once $C>8/5$ with $aC<1$. CR43--CR44, JM1, JM7 and the
uniform $\chi_{p,u}\to1$ give fixed $c_1,c_2,c_3>0$ and $C_1$
with, at one common source start,

$$
\begin{aligned}
\Delta&\le Ct+C_1\sqrt B,\qquad |Q(v)|\le H_Q\sqrt v,\\
G_a(B)&\ge c_1h_X(B)+c_2\frac t{\sqrt B}-C_1,
\quad h_X(B)=\frac d2X^{-\eta}\sqrt B\log B,\\
G_a(B)&\ge c_3M.
\end{aligned}
\tag{WRC2}
$$

Thus $G_a(B)>0$ and
$h_X(B)+t/\sqrt B+1\ll G_a(B)$ uniformly. This consumes the
same complete response, not a second copy of its height or lag.
All original core clocks escape uniformly, and CR17 supplies
$\rho_X:=\sup t/B\to0$.

Put $q=s_B/s_A$ and $c=B\log B/(A\log A)$. AO1 gives exactly

$$
qG_a(A)-G_a(B)
=\frac a{\sqrt B}[\Delta-t+(1-c)t+Q(B)-cQ(A)]
 -I_{\rm past},
\qquad
I_{\rm past}=s_B\int_B^A E(v)k(v)dv.
\tag{WRC3}
$$

No sign or smallness has been assigned to the full recentering
error in obtaining this identity. In particular the local $E(B)$
term is not dropped before the subtraction.

For $B\le v\le A$, monotonicity of the strict inventory gives
$0\le v-K(v)\le t+\Delta$. WRC2 and $A\le2B$ therefore give
$|E(v)|\le C_2(t+\sqrt B)$. Since $s_Bk(B)\le2B^{-3/2}$,

$$
|I_{\rm past}|\le C_3\frac tB
 \left(\frac t{\sqrt B}+1\right)=o(G_a(B))
$$

uniformly over the original labels and ties. Also $q\to1$,
$0\le1-c\le2t/B$ and
$|Q(B)-cQ(A)|/\sqrt B=O(1)$. By WRC2, every term on WRC3's
right except $(\Delta-t)/\sqrt B$ is thus $o(G_a(B))$.
This controls the whole improper future account through an exact
identity; its absolute magnitude is not separately assumed small.

### Pay the remaining increment error on both parts of the original source

Fix a finite $R>1$. WRC1 permits a single fixed exponent
$17/30<r<\min\{1-\eta,99/100\}$. On all original cores
$B\le RX$, the unchanged floor
$t\ge\ell_X=(d/8)X^{1-\eta}\log X$ gives

$$
\frac{t}{B^r}\ge\frac{d}{8R^r}
 X^{1-\eta-r}\log X\longrightarrow\infty.
$$

Together with CR17's uniform $t/B\to0$, this is precisely the
length condition needed by SI2's already proved fixed-block
application of the published uniform prime-count asymptotic.
The complete endpoint correction $K-\theta_1=O(\sqrt x)$ remains.
Consequently, for this fixed $R$,

$$
\sup_{\substack{\text{original labels and ties}\\B\le RX}}
\frac{|\Delta-t|}{t}\longrightarrow0.
\tag{WRC4}
$$

The $O(\sqrt B)$ endpoint allowance is negligible because
$t/B^r\to\infty$ and $r>1/2$. Constants may depend on the fixed
$R$ and $r$; no count uniform in a growing $R$ is asserted.
Using WRC2 now pays $|\Delta-t|/\sqrt B=o(G_a(B))$ on this
bounded-ratio part.

For the retained part $B>RX$, use only WRC2's capacity and height.
Since $t\le2\ell_X$, $B>X$ and $\log B\ge\log X$,

$$
\begin{aligned}
\frac{|\Delta-t|}{\sqrt B\,G_a(B)}
&\ll\frac{t/\sqrt B+1}{G_a(B)}\\
&\ll\frac{t/\sqrt B}{h_X(B)}+\frac1M\\
&\ll\frac{X\log X}{B\log B}+\frac1M
\le\frac{C_4}{R}+\frac{C_5}{M}.
\end{aligned}
\tag{WRC5}
$$

To obtain a requested positive precision, first fix $R$ large
enough and then take the common start for WRC4 and WRC5. No
source configuration is removed or made comparable to $X$.
This proves $|\Delta-t|/\sqrt B=o(G_a(B))$ uniformly over
all original cores. WRC3, WRC2 and $q\to1$ therefore yield

$$
\boxed{\sup_{\text{original labels and ties}}
 \frac{|G_a(A)-G_a(B)|}{G_a(B)}\longrightarrow0.}
\tag{WRC6}
$$

There is no absolute $o(M)$ claim for the pointwise recentering
error, nor an assumption that $G_a(B)=O(M)$.

### The original weighted response equals its visited total-clock integral relatively

Define the original core sum and the total-clock sum with the same
tags and outgoing weights:

$$
\mathcal G_X=\sum_{i<m}\delta_iG_a(B_i),\qquad
\mathcal G_X^{A}=\sum_{i<m}\delta_iG_a(A_i).
$$

Positivity in WRC2 permits summing the pointwise absolute allowances
before using any sign. Thus
$|\mathcal G_X^A-\mathcal G_X|=o(\mathcal G_X)$ uniformly in all
tie assignments on each original full window.

Use AO5's existing bounded variation of the complete response,
AO6's same total-clock selector and the already used Dragomir
quadrature, now for $G_a$ itself rather than its clipped readout.
The mesh-times-variation error is at most

$$
C_a\varepsilon_X^{\rm lab}\sqrt{R_X}\log(eR_X)=o(1).
$$

All original endpoint tie tags are retained. PT10/PG9's exact
pushforward is supported on the actual visited set $D_X$, with
$|D_X|=L_X$; no skipped interval or independent sampling law is
inserted. It follows that

$$
\boxed{
\mathcal I_X^A:=\int_{D_X}G_a(v)dv,
\qquad
\frac{\mathcal G_X^A}{\mathcal G_X}\longrightarrow1,
\qquad
\frac{\mathcal I_X^A}{\mathcal G_X}\longrightarrow1.}
\tag{WRC7}
$$

These statements retain the original full windows and every
maximizing tie, and include $\Theta=1$ under WRC1. They pay the
full core-to-total-clock change that AO4--AO6 did not assert small;
CQ5 continues to describe the separate atomic core occupation.
The comparison is source-relative. It does not strengthen DH4's
absolute comparison or identify $D_X$ with its whole enclosing
interval.

WRC1 implies FHA1, so the existing raw common head also satisfies
$\mathcal P_X/\mathcal I_X^A\to1$ by CPH4 and WRC7. Neither this ratio nor WRC7 gives a signed upper bound for
$\mathcal I_X^A$. The remaining comparison is on the same selected
set, including its original omissions and full future response.
No favorable cofinal sequence, all-integer Robin bound or RH proof
is supplied. No uniformity as $\eta\uparrow13/30$ is asserted.

## The complete future integral has a full-range common head at the total clock

Keep CR17--CR20's original conditional RH-failure source, every
original full window, maximizing tie and positive outgoing weight,
and the originally supplied parameters

$$
1-\Theta<\eta<1/2,\qquad \Theta\le1,\qquad
M=X^{1/2-\eta}\log X,\qquad L=t_m-t_0.
\tag{FCT1}
$$

The original fixed positive compensation parameter $a$ is unchanged.
Use the already defined complete future account from AO1,

$$
\mathsf H(x)=s_x\int_x^\infty E(v)k(v)dv,
\qquad s_x=\sqrt x\log x,\qquad E=x-\psi,
\qquad \mathsf H(x)=G_a(x)+\frac{aE(x)}{\sqrt x}.
$$

This is the original uncompensated account from CR19--CR23 and
MB2, not a new RH criterion or a claim that the local compensation
is negligible. It retains all prime powers and the infinite endpoint.
The additional source application transports this account to the
actual total clock and pays a common raw finite zero mask throughout
FCT1. It reuses CR19, AO1--AO6, the original degree-two coefficient
and the classical zero count. No new PNT, zero-density theorem,
literature-priority or Lean verification is asserted.

### Transport the whole future account without a short-interval asymptotic

At each original label retain $A=B+t$, $u=N_A^{\rm str}$,
$K(A)=B$, $\Delta=B-K(B)$ and $Q=K-\psi$.
CR17--CR19 and CR43--CR44 give fixed positive constants with

$$
\begin{aligned}
\mathsf H(B)&\ge h_X(B)+\chi_{p,u}\frac t{\sqrt B},
&h_X(B)&=\frac d2X^{-\eta}\sqrt B\log B,
&\chi_{p,u}&\longrightarrow1,\\
0\le\Delta&\le Ct+C_1\sqrt B,
&|Q(v)|&\le H_Q\sqrt v,
&\rho_X:=\sup\frac tB&\longrightarrow0.
\end{aligned}
$$

The fixed capacity coefficient can be any original $C>8/5$.
JM2--JM3's scalar coercivity argument applies to the single
unabridged CR19 account: the height excludes $B/X\to\infty$ and
the lag excludes $B/X\to0$ for bounded $\mathsf H(B)/M$.
On a fixed compact positive range of $B/X$, $\log B/\log X\to1$.
For every fixed requested $\epsilon>0$, its same AM--GM calculation
therefore gives

$$
\mathsf H(B)\ge(d/2-\epsilon)M,
\qquad h_X(B)+t/\sqrt B+1\ll\mathsf H(B)
\tag{FCT2}
$$

eventually, uniformly in every original label and tie. No attained
minimizing core ratio or bounded normalized response is assumed.

Put $q=s_B/s_A$. Splitting the same full integral, as in AO1, gives
exactly

$$
q\mathsf H(A)-\mathsf H(B)
=-I_{\rm past},\qquad
I_{\rm past}=s_B\int_B^A E(v)k(v)dv.
$$

For $B\le v\le A$, monotonicity and $K(A)=B$ imply
$0\le v-K(v)\le t+\Delta$. Thus
$|E(v)|\ll t+\sqrt B$ and $s_Bk(B)\le2B^{-3/2}$ give

$$
|I_{\rm past}|\ll\frac tB\left(\frac t{\sqrt B}+1\right)
=o(\mathsf H(B)).
$$

Since $q\to1$, FCT2 yields the uniform full-range transport

$$
\boxed{\sup_{\text{original labels and ties}}
\frac{|\mathsf H(A)-\mathsf H(B)|}{\mathsf H(B)}\longrightarrow0.}
\tag{FCT3}
$$

Only the complete future account is transported in FCT3.
The term $(\Delta-t)/\sqrt B$ in WRC3 belongs to the retained
local compensation; FCT3 neither bounds it nor extends WRC6
for $G_a$ beyond its stated exponent range. No short-interval
asymptotic is used here.

### Retain the actual visited set and original quadrature

Write

$$
\mathcal H_X^B=\sum_{i<m}\delta_i\mathsf H(B_i),\qquad
\mathcal H_X^A=\sum_{i<m}\delta_i\mathsf H(A_i),\qquad
\mathcal I_X^H=\int_{D_X}\mathsf H(v)dv.
$$

FCT2--FCT3 and the original positive weights give
$\mathcal H_X^A/\mathcal H_X^B\to1$ and
$\mathcal H_X^B\ge(d/2-\epsilon)ML$ eventually.
AO5's complete-integral variation calculation, with the local
compensation absent from this readout, gives
$\operatorname{Var}\mathsf H\ll\sqrt{R_X}\log(eR_X)$ on the
same total-clock range. Use AO6's tagged monotone selector and
original label mesh, and PT10/PG9's exact pushforward onto $D_X$.
The existing quadrature allowance is
$O(\varepsilon_X^{\rm lab}\sqrt{R_X}\log(eR_X))=o(1)$.
Consequently

$$
\boxed{\frac{\mathcal I_X^H}{\mathcal H_X^B}\longrightarrow1,
\qquad \frac{\mathcal H_X^A}{\mathcal H_X^B}\longrightarrow1.}
\tag{FCT4}
$$

Here $D_X$ is exactly the original visited set, with every skipped
switch interval retained as an omission. AO5--AO6's coarse ceiling
and mesh are still used for quadrature. This does not make the atomic
core occupation Lebesgue measure or impose independent sampling.

### Pay both deleted zero sectors on one common raw height

Use the existing full original formula from MB2 and HC1 at $x=A_i$:

$$
\mathsf H(x)=2\operatorname{Re}\sum_{\gamma>0}
 m_\rho s_xF_x(\rho)+r_x,\qquad
|s_xF_x(\rho)|\le2x^{\beta-1/2}/\gamma^2,
\qquad r_x=O(x^{-1/2}).
$$

It is absolutely convergent for each actual $x$ and retains its
original elementary correction. In particular no conditionally
convergent compensated $1/\rho$ series is substituted. Set

$$
T_X=\max\{51,X^\eta\log X\},\qquad
\mu=1/2-\eta>0.
$$

The classical reciprocal-square zero count, used already in MB2
and BH3, pays the whole suffix, with all real parts and
multiplicities:

$$
2\sum_{\gamma>T_X}m_\rho|s_xF_x(\rho)|
\ll\frac{\sqrt x\log(eT_X)}{T_X}.
$$

At every actual $x=A_i$, FCT2--FCT3 imply
$h_X(x)\ll\mathsf H(x)$, $M\ll\mathsf H(x)$ and
$\log x\gg_\eta\log X$. Therefore the last bound, divided by
$\mathsf H(x)$, is $O_\eta(1/\log X)$.
For the disjoint lower-real-part class in the remaining finite head,

$$
2\sum_{\substack{0<\gamma\le T_X\\\beta\le1-\eta}}
 m_\rho|s_xF_x(\rho)|\ll x^\mu.
$$

If $x\le X$, divide by $\mathsf H(x)\gg M$; if $x>X$,
divide by $\mathsf H(x)\gg X^{-\eta}\sqrt x\log x$.
Both give $O_\eta(1/\log X)$. The elementary correction is
uniformly $o(\mathsf H(x))$ since all actual clocks escape and
$M\to\infty$. These are absolute payments for the two stated
sectors, relative to this same positive response.

Define the one common actual raw head

$$
\mathcal P_X^H=2\operatorname{Re}
\sum_{\substack{0<\gamma\le T_X\\\beta>1-\eta}}
m_\rho\sum_{i<m}\delta_i s_{A_i}F_{A_i}(\rho).
$$

Summing the paid positive absolute bounds with the unchanged weights
gives, throughout FCT1,

$$
\boxed{\frac{\mathcal P_X^H}{\mathcal H_X^B}\longrightarrow1,
\qquad \frac{\mathcal P_X^H}{\mathcal I_X^H}\longrightarrow1.}
\tag{FCT5}
$$

In particular every fixed requested $\epsilon>0$ has

$$
\boxed{\mathcal P_X^H\ge(d/2-\epsilon)M_XL_X
\quad\text{eventually on every original full window and tie}.}
\tag{FCT6}
$$

The common height is only a raw summation cut for the absolutely
convergent original degree-two formula. No CHJ admissibility or
common legal explicit-formula height is asserted. It includes
$\Theta=1$ on the entire originally supplied $\eta<1/2$ range,
without a clock-ratio ceiling or a prime-counting restriction.
The original coarse quadrature ceiling remains as specified above.

CR21's uncompensated account and its signed upper obligation were
already present. FCT3--FCT5 supply the additional full-range clock
transport, actual-visited-integral comparison and common finite-mask
payment; they do not reclassify those existing accounts as new.
The remaining low-frequency head has its actual phases, complete
$F_{A_i}$ coefficients, original weights and multiplicities. Every
fixed zero with $\beta>1-\eta$ eventually remains in it.
No strict signed upper on that head or $\mathcal I_X^H$, favorable
cofinal sequence, all-integer Robin bound or RH proof is supplied.
FCT3--FCT5 do not assert equality with the compensated sums, an
absolute $o(M_XL_X)$ transport error, or uniformity as $\eta\uparrow1/2$.
