---
bibkey: trureturing2026pricegapconvexitycorescalesmoothingpreserves
authors: trureturing research synthesis
year: 2026
title: "Core-scale smoothing preserves the reference and pays the actual prime change"
doi: null
url: https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Estimation/trureturing2026pricegapconvexity.md#core-scale-smoothing-preserves-the-reference-and-pays-the-actual-prime-change
claim: "Repository applications beginning with core-scale smoothing preserves the reference and pays the actual prime change. Each result uses the hypotheses stated in its section."
strata_touched: []
license: Apache-2.0
triage: anchor
---

# Research notes

The [source note](trureturing2026pricegapconvexity.md) carries the bibliography and statement of scope. The [earlier version](https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Estimation/trureturing2026pricegapconvexity.md#core-scale-smoothing-preserves-the-reference-and-pays-the-actual-prime-change) records these sections in their original setting.

## Core-scale smoothing preserves the reference and pays the actual prime change

Keep FH1--FH4, FP1--FP5 and WT1--WT3's original source, full windows,
actual residence, endpoint ties and fixed parameters. The smoothing
operation is ordinary convolution, as already used in the
[project's smooth-window construction](../Weil/frankliebseiringer2006hardy.md#a-smooth-realization-of-the-physical-windows).
No new convolution, bounded-variation or prime-distribution theorem is
asserted. This `repo-derived` paper application estimates its arithmetic
cost for the actual compensated weights and preserves their continuum
reference. It supplies no signed lower bound or Lean verification.

### Smooth each kernel while keeping the original residence

Use either FH1 common horizon, so eventually $16<B<\mathsf U_X$
for every original active clock. Let $b_X$ be the same all-tie least
clock as FP2, and define one common auxiliary scale

$$
Q_X=\min\left\{\sqrt{M_X/\mathsf Y_X},\ b_X^{1/4}\right\}.
$$

With VC2's stated polylogarithmic $\mathsf Y_X$, both entries tend
to infinity, while $Q_X\mathsf Y_X/M_X\to0$ and
$Q_X/\sqrt{b_X}\le b_X^{-1/4}\to0$. These are consequences of
the unchanged source and $\eta<1/2$, not new residence premises. Extend each FH3 single-core weight
onto the whole real line by

$$
w_B(r)=
\begin{cases}
 s_B\left[\dfrac1{\max(B,r)\log\max(B,r)}
 -\dfrac1{\mathsf U_X\log\mathsf U_X}\right]
 -\dfrac a{\sqrt B}\mathbf1_{\{r\le B\}},&r\le\mathsf U_X,\\
 0,&r>\mathsf U_X.
\end{cases}
$$

For negative $r$ the maximum is still the positive $B$. This weight
is constant to the left of $B$, is nonnegative eventually by FH3,
and vanishes continuously at $\mathsf U_X$. Its value at $B$ retains
the original weak endpoint. Its total-variation measure is exactly

$$
d|Dw_B|(v)=\frac a{\sqrt B}\,\boldsymbol\delta_B(dv)
+s_B\mathbf1_{(B,\mathsf U_X)}(v)k(v)\,dv.
\tag{MR1}
$$

Here the first term is the original positive right jump; the second
is the absolute value of the original continuous decrease.
There is no new endpoint atom at the common horizon.

Choose one fixed nonnegative even $\rho\in C_c^\infty(-1,1)$
with $\int\rho(z)dz=1$. Set $h_B=Q_X\sqrt B$ and

$$
\widetilde w_B(r)=\int_{-1}^1\rho(z)w_B(r-h_Bz)\,dz,
\qquad
\widetilde{\mathsf W}_X(r)=
\int_{t_0}^{t_m}\widetilde w_{\mathcal B_X(t)}(r)\,dt.
$$

The actual selector has finitely many cores, so the latter integral
is a finite residence-weighted sum of smooth functions. It is smooth,
nonnegative, and zero for
$r>\mathsf V_X:=\mathsf U_X+Q_X\sqrt{B^{\rm end}_{\max,X}}$.
Here $B^{\rm end}_{\max,X}$ is CP1/VC2's existing maximum over
all endpoint ties; N2 puts every intervening core below it. The
outgoing-label-only $B_{\max,X}$ is not used for this support.
Residence is not convolved or replaced by a new sampling law.
The finite sums below include all new evaluations between
$\mathsf U_X$ and $\mathsf V_X$.

### The continuum reference is preserved exactly

Let

$$
c_B=\frac{1-a}{\sqrt B}
-\frac{s_B}{\mathsf U_X\log\mathsf U_X}
$$

be the original constant plateau. Since $h_B<B$ and
$w_B(r)=c_B$ throughout $[-h_B,h_B]$, every $|q|\le h_B$
satisfies

$$
\int_0^\infty w_B(r-q)dr
=\int_0^\infty w_B(r)dr+q c_B.
$$

These integrals are finite on the half-line. The even mollifier has
zero first moment, so convolution and finite integration give

$$
\boxed{
\int_0^\infty\widetilde{\mathsf W}_X(r)dr
=\int_0^\infty\mathsf W_X(r)dr=\mathsf P_X.}
\tag{MR2}
$$

The last equality is the same finite Fubini account as FH3, with
its full low-clock plateau. No continuum baseline is fitted after
smoothing, and no prime below the least clock is dropped.

### Charge the discrete arithmetic change to the original variation

For $|q|\le h_B$, the variation measure in MR1 controls every
$|w_B(n-q)-w_B(n)|$ by its mass on the closed interval between
$n-q$ and $n$. Closed endpoints cover the retained weak value at $B$.
A fixed $v$ is charged by at most $2h_B+1$ integers with
$|n-v|\le h_B$, and all such $n\ge2$ have
$\log n\le\log(v+h_B)$. Thus the elementary
$0\le\Lambda(n)\le\log n$ gives

$$
\sum_{n\ge2}\Lambda(n)|w_B(n-q)-w_B(n)|
\le(2h_B+1)\int_B^{\mathsf U_X}
\log(v+h_B)\,d|Dw_B|(v).
$$

The integral includes the atom at $B$. The common start has $Q_X\ge1$ and $Q_X/\sqrt{b_X}<1/2$.
For every $B\ge b_X$, $v\ge B$ therefore gives $h_B\le v/2$, $\log(v+h_B)\le2\log v$ and
$(1+\log v)/\log v\le2$. Applying these directly to MR1 yields

$$
\begin{aligned}
\int_B^{\mathsf U_X}\log(v+h_B)d|Dw_B|(v)
&\le\frac{2a\log B}{\sqrt B}
 +4s_B\int_B^{\mathsf U_X}\frac{dv}{v^2}\\
&\le(2a+4)\frac{\log B}{\sqrt B}.
\end{aligned}
$$

As $2h_B+1\le3Q_X\sqrt B$ and the original $a<1$, every shift,
and then its nonnegative mollifier average, consequently has cost

$$
\sum_{n\ge2}\Lambda(n)
|\widetilde w_B(n)-w_B(n)|\le18Q_X\log B.
$$

Integrating against the actual residence, using
$\log B\le\mathsf Y_X$, proves the paid arithmetic comparison

$$
\boxed{
\begin{aligned}
\sum_{n\ge2}\Lambda(n)
|\widetilde{\mathsf W}_X(n)-\mathsf W_X(n)|
&\le18Q_X\mathsf Y_X L_X=o(M_XL_X),\\
\sum_p(\log p)
|\widetilde{\mathsf W}_X(p)-\mathsf W_X(p)|
&\le18Q_X\mathsf Y_X L_X=o(M_XL_X).
\end{aligned}}
\tag{MR3}
$$

All sums are finite. The second inequality restricts the same
nonnegative sum to first-power primes; it does not compare
independent extrema. For the little-$o$ statement choose VC2's
$\mathsf Y_X=K(\log X)^{5/3}(\log\log X)^{1/3}$,
which includes $\Theta=1$. The original fixed $\eta<1/2$ gives
$\mathsf Y_X/M_X\to0$. Neither a short-interval PNT, a new
prime-counting start nor RH is used in this arithmetic cost.

Combining MR2--MR3, FP5 is equivalent, with an arbitrarily small
fixed loss of its strict constant on the same cofinal original
windows, to

$$
\sum_{p\le\mathsf V_X}(\log p)\widetilde{\mathsf W}_X(p)
\ge\mathsf P_X-C_0M_XL_X,
\qquad C_0<d(1-\kappa)/16.
\tag{MR4}
$$

MR4 is unproved. The smoothing radii exceed $\sqrt B$ by the common growing factor
$Q_X$, while staying $o(B)$ uniformly. Their larger width is paid
by MR3, without a bandlimit or Fourier-cancellation assertion.
Smoothness does not imply a decreasing weight,
a favorable prime sign, fixed testing complexity or control of its
zero-frequency baseline. The difference estimate, rather than
unpaid endpoint deletion, pays the changed prime evaluations.

### A prime-free calibration gives a smooth compact multiplicative test

The original plateau also persists after smoothing:
$\widetilde{\mathsf W}_X(r)=m_X$ for
$r\le b_X-Q_X\sqrt{b_X}$, with the same positive $m_X$ as WT3.
At this fixed window, $B-Q_X\sqrt B$ increases for $B\ge b_X$,
since its derivative is $1-Q_X/(2\sqrt B)>0$. The plateau endpoint
tends to infinity because $Q_X/\sqrt{b_X}\to0$, so it eventually
contains $[1,2]$.

Take a fixed smooth even $0\le\chi\le1$, equal to one near zero
and supported in $|x|<(\log2)/2$. Define

$$
F_X(x)=\frac12(1-\chi(x))e^{|x|/2}
\widetilde{\mathsf W}_X(e^{|x|})
+\frac12\chi(x)m_X\cosh(x/2),
\qquad \widetilde f_X(e^x)=F_X(x).
\tag{MR5}
$$

The cutoff removes the cusp at $x=0$; away from zero the convolved
weight is smooth. Hence $\widetilde f_X$ is real,
inversion-symmetric and in $C_c^\infty(\mathbb R_+^*)$, with
support inside $[\mathsf V_X^{-1},\mathsf V_X]$.
No prime-power argument $|x|=k\log p\ge\log2$ lies in the
calibration support. The finite arithmetic part therefore remains
exactly

$$
\sum_pW_p(\widetilde f_X)=
\sum_{n\ge2}\Lambda(n)\widetilde{\mathsf W}_X(n)
$$

in WT2's adopted unitary normalization. The calibration changes no
prime evaluation; MR3 has already paid the convolution change.
The resulting test is a smooth compact input for the cited full
explicit-formula convention, with all pole and archimedean terms
still required. They are not identified with $\mathsf P_X$ by this
construction, and no Mellin vanishing condition is imposed.

WT3's previously established obstruction still applies, since
$\widetilde f_X(1)=m_X/2$ and
$\widetilde f_X(2)=\sqrt2m_X/2$. Thus admissible regularity does
not put this test into the convolution-square positivity class.
The paid comparison opens a smooth-testing interface for the same
arithmetic problem; the actual weighted first-prime lower bound,
original signed upper estimate remains unproved.

## The paid smoothing retains the original fixed Mellin readout

Keep MR1--MR5's actual kernels, common horizon, auxiliary factor,
residence and endpoint ties. The following `repo-derived` paper
application uses the [existing complete coefficient NH1](../ArithSums/nicolas2025comparison.md#absolute-full-weight-cost-at-a-fixed-negative-heat-time),
ordinary Taylor's formula and MR1's exact variation. It introduces
no new Mellin-transform or approximation theorem. Its consumer is
the original compensated kernel after the paid arithmetic smoothing;
it does not supply the signed first-prime bound or Lean verification.

Fix $s=\sigma+i\gamma$ with $0<\sigma<1$ before taking $X\to\infty$.
For each actual core define the one-sided coefficients

$$
H_B(s)=\int_0^\infty w_B(r)r^{s-1}\,dr,
\qquad
\widetilde H_B(s)=\int_0^\infty\widetilde w_B(r)r^{s-1}\,dr.
$$

Positive real powers use the real logarithm. These integrals are
finite: the weight is bounded near zero and has finite upper support.
They concern the arithmetic kernels, rather than the Fourier transform
of MR5's calibrated symmetric multiplicative test.

### The zero first moment pays a second-order coefficient change

Let $Dw_B$ be the signed distributional derivative from MR1, so

$$
Dw_B=\frac a{\sqrt B}\boldsymbol\delta_B
-s_B\mathbf1_{(B,\mathsf U_X)}k(v)\,dv.
$$

The retained weak value at $B$ is represented by
$w_B(r)=-\int\mathbf1_{\{r\le v\}}Dw_B(v)$.
Since $h_B<B/2$, every $v$ in this finite variation support has
$v+h_Bz>0$. Finite Fubini consequently gives the exact difference

$$
\widetilde H_B(s)-H_B(s)
=-\frac1s\int_B^{\mathsf U_X}
\left[\int_{-1}^1\rho(z)(v+h_Bz)^s\,dz-v^s\right]Dw_B(v).
\tag{MF1}
$$

The integral includes the original atom at $B$. Put
$\mu_2=\int z^2\rho(z)dz\le1$. The even mollifier's zero first
moment removes the linear Taylor term. For $|h_Bz|\le v/2$,
$|(t^s)''|=|s(s-1)|t^{\sigma-2}$ supplies

$$
\frac1{|s|}
\left|\int\rho(z)(v+h_Bz)^s dz-v^s\right|
\le2^{1-\sigma}|s-1|\mu_2h_B^2v^{\sigma-2}.
$$

MR1 and $\log B>1$ also give

$$
\begin{aligned}
\int_B^{\mathsf U_X}v^{\sigma-2}d|Dw_B|(v)
&\le aB^{\sigma-5/2}
 +2\sqrt B\int_B^\infty v^{\sigma-4}dv\\
&=\left(a+\frac2{3-\sigma}\right)B^{\sigma-5/2}.
\end{aligned}
$$

Here $\log B(1+\log v)/\log^2v\le2$ for $v\ge B$;
no prime-error bound or free residence law is used. Thus

$$
\boxed{
|\widetilde H_B(s)-H_B(s)|
\le C_{s,a,\rho}Q_X^2B^{\sigma-3/2},
\qquad
C_{s,a,\rho}=2^{1-\sigma}|s-1|\mu_2
\left(a+\frac2{3-\sigma}\right).}
\tag{MF2}
$$

The normalized coefficient change is at most
$C_{s,a,\rho}Q_X^2/B\le C_{s,a,\rho}b_X^{-1/2}\to0$,
uniformly over every original core and tie. This is a fixed-$s$
comparison, not a uniform estimate over an infinite zero family.

### Retain the complete coefficient and the finite horizon correction

Use NH1 with its lower endpoint equal to the core clock $B$ or
the common horizon $\mathsf U_X$:

$$
F_A(s)=\frac{A^{s-1}}{s\log A}
+\int_A^\infty\frac{r^{s-2}}{\log r}\,dr
=\frac{A^{s-1}}{s\log A}+E_1((1-s)\log A).
$$

The original finite cutoff and compensation give the exact application

$$
H_B(s)=s_B\bigl(F_B(s)-F_{\mathsf U_X}(s)\bigr)
-\frac a{s}B^{s-1/2}.
\tag{MF3}
$$

This reuses the complete NH1 coefficient; neither its plateau nor its
tail is omitted. Set

$$
K_a(s)=\frac1{s(1-s)}-\frac a{s}
=\frac{1-a+as}{s(1-s)},\qquad
\mathsf R_X^{\rm hor}=\frac{\mathsf U_X}{B^{\rm end}_{\max,X}}\longrightarrow\infty.
$$

For clarity, the quantitative remainder uses only the positive-half-line
NH1 integral. After $r=Bv$, the factor
$\log B/(\log B+\log v)$ differs from one by at most
$\log v/\log B$. The elementary integrals of
$v^{\sigma-2}$ and $v^{\sigma-2}\log v$ on $[1,\infty)$ therefore give,
for every original core,

$$
\left|B^{1/2-s}H_B(s)-K_a(s)\right|
\le\frac1{(1-\sigma)^2\log b_X}
+\left(\frac1{1-\sigma}+\frac1{|s|}\right)(\mathsf R_X^{\rm hor})^{\sigma-1}.
$$

The second term retains both the missing complete tail beyond
$\mathsf U_X$ and its finite constant cutoff. Combining with MF2,
put

$$
\epsilon_X(s)=\frac1{(1-\sigma)^2\log b_X}
+\left(\frac1{1-\sigma}+\frac1{|s|}\right)(\mathsf R_X^{\rm hor})^{\sigma-1}
+C_{s,a,\rho}\frac{Q_X^2}{b_X}\longrightarrow0.
$$

Then the same actual residence satisfies

$$
\boxed{
\left|\int_{t_0}^{t_m}\widetilde H_{\mathcal B_X(t)}(s)dt
-K_a(s)\int_{t_0}^{t_m}\mathcal B_X(t)^{s-1/2}dt\right|
\le\epsilon_X(s)\int_{t_0}^{t_m}\mathcal B_X(t)^{\sigma-1/2}dt.}
\tag{MF4}
$$

Since $a<1$, the numerator of $K_a(s)$ has positive real part
$1-a+a\sigma$; hence $K_a(s)\ne0$ throughout this fixed strip.
The paid smoothing preserves each core's nonzero leading coefficient
and leaves the original occupation's fixed Mellin readout in MF4.
It does not make that readout small or determine its phase.

The MF4 error is relative to the displayed occupation magnitude.
That magnitude has not been bounded by $M_XL_X$, so MF4 is not an
additional target-scale payment. No interchange with an infinite zero
sum, zero-frequency cancellation, full pole/archimedean identification
or bound uniform in growing $|\gamma|$ is asserted. MR3 pays the
arithmetic change; suppression of high frequencies alone does not
establish MR4. The actual original signed lower bound remains unproved.

## The smooth arithmetic test pays a common spectral tail and its full reference correction

Keep FH1--FH4, FP1--FP5, MR1--MR5 and MF1--MF4's original full
windows, actual selector residence, endpoint ties and fixed parameters.
The generic inputs are the existing full zero-count moments used in
SR1 and [the complete reciprocal-square tail](../ArithSums/nicolas2025comparison.md#pay-the-discrepancy-over-all-actual-zeros),
and [Connes--Consani arXiv:2006.13771v1](https://arxiv.org/pdf/2006.13771v1),
Appendix B, equations (147)--(150), in WT2's adopted normalization.
The source's linear explicit formula is used, with no convolution-square
positivity or Mellin-vanishing hypothesis. No new zero-count, explicit-
formula or transform-decay theorem is asserted. This `repo-derived`
paper application pays those inputs for the actual smoothed arithmetic
kernel, including its full pole and archimedean reference difference.
It supplies no signed head bound or Lean verification.

For this section put

$$
C=B^{\rm end}_{\max,X},\quad b=b_X,\quad U=\mathsf U_X,
\quad Q=Q_X,\quad Y=\mathsf Y_X,\quad L=L_X,
\qquad
\mathsf H_X^{\rm hor}=1+\log\frac{\log U}{\log b}.
$$

Every original residence core belongs to $[b,C]$. Use one common start
with $b>e^4$, $h_B=Q\sqrt B<B/2$ and the MR5 plateau containing $[1,2]$.
Define the one-sided actual coefficient

$$
\mathfrak M_X(s)=\int_0^\infty
\widetilde{\mathsf W}_X(r)r^{s-1}\,dr
=\int_{t_0}^{t_m}\widetilde H_{\mathcal B_X(t)}(s)\,dt,
\qquad \Re s>0.
$$

Finite Fubini gives the second equality. Constancy near zero and finite
upper support make these integrals finite. The notation is distinct
from the Mellin transform of the compact symmetric multiplicative test.

### Keep the remote derivative endpoint in the actual two-derivative budget

Write $\rho_h(x)=h^{-1}\rho(x/h)$. Differentiating MR1's signed
variation once more after convolution gives exactly

$$
\begin{aligned}
\widetilde w_B''(r)
={}&\frac a{\sqrt B}\rho_{h_B}'(r-B)
-s_Bk(B)\rho_{h_B}(r-B)\\
&+s_Bk(U)\rho_{h_B}(r-U)
-s_B\int_B^U k'(v)\rho_{h_B}(r-v)\,dv.
\end{aligned}
\tag{MT1}
$$

Although $Dw_B$ has no atom at $U$, the endpoint of its density
contributes to this second derivative. The same $h_B$ appears at $B$,
at $U$ and inside the $v$-integral; replacing it by $h_v$ would change
MR1--MR3's actual kernel.

For $v\ge B$, the convolution support has $r\le v+h_B\le3v/2$.
Thus the four terms in MT1 have weighted absolute integrals
$\int_0^\infty r^2|\cdot|dr$ bounded respectively by

$$
\frac{9a}{4}\|\rho'\|_1\frac BQ,
\qquad \frac92\sqrt B,
\qquad \frac92\sqrt B,
\qquad \frac94s_B\int_B^U v^2|k'(v)|\,dv.
$$

Direct differentiation of the original $k$ gives

$$
-k'(v)=\frac1{v^3}
\left(\frac2{\log v}+\frac3{\log^2v}+\frac2{\log^3v}\right),
$$

so its retained integral is at most
$2\log(\log U/\log B)+4/\log B$. Integrating these inequalities
against the same actual residence proves, with a fixed finite constant,

$$
\boxed{
\mathsf D_{2,X}:=\int_0^\infty
r^2|\widetilde{\mathsf W}_X''(r)|dr
\le C_{\rho,a}L
\left[\frac C Q+\sqrt C\,Y\,\mathsf H_X^{\rm hor}\right].}
\tag{MT2}
$$

In particular the budget is logarithmic in $\log U$, rather than
proportional to the remote support length $U$.

### A common cutoff pays the complete absolute zero tail

The ordinary integration-by-parts decay mechanism is the same one
used by the [existing closed-strip two-jet estimate](../../D5/S3/Weil/TestFunctions/FourierLaplaceClosedStripDecay.lean).
Here it is applied to the displayed one-sided arithmetic coefficient.
For $s=\sigma+i\gamma$, $0<\sigma<1$, twice integrating by parts gives

$$
\mathfrak M_X(s)=\frac1{s(s+1)}
\int_0^\infty\widetilde{\mathsf W}_X''(r)r^{s+1}\,dr.
$$

The first boundary term vanishes at zero because $\sigma>0$;
the derivative itself is zero near zero. Both upper boundary terms
vanish by smooth compact upper support. All derivative support lies
above $b/2>1$, so $r^{\sigma+1}\le r^2$ there. For every actual zero
$\varrho=\beta+i\gamma$ with $|\gamma|>T\ge4$, MT2 and the existing
multiplicity-weighted count consequently give

$$
\boxed{
\sum_{|\gamma|>T}m_\varrho|\mathfrak M_X(\varrho)|
\le C_{\rho,a}\frac{L\log(eT)}T
\left[\frac C Q+\sqrt C\,Y\,\mathsf H_X^{\rm hor}\right].}
\tag{MT3}
$$

The reused count is $N(T)\ll T\log(eT)$ and its complete consequence
$\sum_{|\gamma|>T}m_\varrho/\gamma^2\ll\log(eT)/T$.
Every actual multiplicity and both ordinate signs are retained. The
finite zero set below the stated start remains in the head.

Take the common, endpoint-inclusive cutoff

$$
\mathsf T_X=\frac C{Q^2}.
$$

Since $Q^2\le\sqrt b\le\sqrt C$, it has
$\mathsf T_X\ge\sqrt C\to\infty$ and $\log\mathsf T_X\le Y$.
Substitution in MT3 therefore proves

$$
\boxed{
\sum_{|\gamma|>\mathsf T_X}m_\varrho
|\mathfrak M_X(\varrho)|
\le C_{\rho,a}L
\left[QY+Y^2\mathsf H_X^{\rm hor}\right]
=o(M_XL_X).}
\tag{MT4}
$$

The first term is paid by MR3's $QY/M_X\to0$. Either FH1 common
horizon has $\log U=O((\log X)^4)$, hence
$\mathsf H_X^{\rm hor}=O(\log\log X)$. VC2's unchanged ceiling gives

$$
\frac{Y^2\mathsf H_X^{\rm hor}}{M_X}
\ll X^{-(1/2-\eta)}
(\log X)^{7/3}(\log\log X)^{5/3}\longrightarrow0.
$$

This covers $\Theta=1$ without DH1, a zero-density restriction or
separation of $\mathsf T_X$ from zero ordinates. The cutoff splits an
absolutely convergent zero sum; it is not a newly admissible CHJ height.
It is not asserted shorter than earlier conditional masked-head cuts.

### Use the full smooth explicit formula, retaining its reference difference

Use exactly MR5's $\widetilde f_X$ and set

$$
g_X(r)=r^{-1/2}\widetilde f_X(r),\qquad
G_X(s)=\int_0^\infty g_X(r)r^{s-1}dr,
\qquad g_X^\sharp(r)=r^{-1}g_X(r^{-1})=g_X(r).
$$

This is a compact smooth multiplicative test. The prime-free calibration
leaves $g_X(p^k)=\widetilde{\mathsf W}_X(p^k)/2$ and its sharp value
the same. The cited Appendix B formula thus applies directly as

$$
\sum_{n\ge2}\Lambda(n)\widetilde{\mathsf W}_X(n)
=\mathsf P_X^{\rm Weil}
-\sum_\varrho m_\varrho G_X(\varrho)
-\mathcal W_{\mathbb R}(g_X),
\qquad
\mathsf P_X^{\rm Weil}=G_X(0)+G_X(1).
\tag{MT5}
$$

The zero sum is over all actual nontrivial zeros. No positivity theorem
is substituted for this linear identity. Write $m=m_X$ and, on $r\ge1$,

$$
c_\chi(r)=\frac14\chi(\log r)(r^{-1}-1),\qquad
 g_X(r)=\frac12\widetilde{\mathsf W}_X(r)+m c_\chi(r).
$$

The equality uses the actual plateau on the calibration interval. The
sharp symmetry and MR2 give the exact pole reference

$$
\mathsf P_X^{\rm Weil}
=\mathsf P_X-m
+\int_1^\infty\frac{\widetilde{\mathsf W}_X(r)}rdr
+2m\int_1^{\sqrt2}c_\chi(r)(1+r^{-1})dr.
$$

Its difference from $\mathsf P_X$ is controlled as follows. The original
nonnegative weight is at most $B^{-1/2}$ everywhere. For $r\ge2B$,
$r-h_B\ge3r/4$ gives
$\widetilde w_B(r)\le(8/3)s_B/(r\log r)$. Consequently

$$
0\le m\le\frac L{\sqrt b},\qquad
\int_1^\infty\frac{\widetilde w_B(r)}rdr
\le\frac{\log(2B)+4/3}{\sqrt B},
\qquad
\int_1^\infty\frac{\widetilde{\mathsf W}_X(r)}rdr
\ll L\frac{\log b}{\sqrt b}.
$$

The last step uses monotonic decrease of
$(\log(2B)+4/3)/\sqrt B$ for $B\ge b>e^4$; the arithmetic weight
itself is not declared decreasing. Thus
$|\mathsf P_X^{\rm Weil}-\mathsf P_X|\ll_\chi L\log b/\sqrt b$.

Keep the source's entire archimedean distribution, including its
subtraction beyond the test's support:

$$
\mathcal W_{\mathbb R}(g_X)
=(\log4\pi+\gamma_E)g_X(1)
+\int_1^\infty
\frac{2g_X(r)-m/r}{r-r^{-1}}dr.
$$

On $[1,\sqrt2]$ the actual plateau makes the integrand exactly
$m(1-\chi(\log r)/2)/(r+1)$, removing the apparent singularity.
Above $\sqrt2$ its absolute value is at most
$2\widetilde{\mathsf W}_X(r)/r+2m/r^2$. The latter term also pays
its full range beyond the support. Hence
$|\mathcal W_{\mathbb R}(g_X)|\ll_\chi L\log b/\sqrt b$.

For $0<\Re s<1$, the exact passage to the one-sided coefficient is

$$
G_X(s)=\frac{\mathfrak M_X(s)+\mathfrak M_X(1-s)}2
+m r_\chi(s),
$$

where

$$
r_\chi(s)=\int_1^{\sqrt2}c_\chi(r)
(r^{s-1}+r^{-s})dr
-\frac12\left(\frac1s+\frac1{1-s}\right).
$$

Both endpoint values of $c_\chi$ vanish. Two integrations by parts
on this fixed interval bound its Mellin integral by
$O_\chi(|\gamma|^{-2})$ uniformly for $0\le\Re s\le1$ and
$|\gamma|\ge1$. The rational pair is kept together as
$1/[s(1-s)]$, with the same decay. The existing reciprocal-square
zero count therefore gives an absolutely convergent calibration sum;
its finite low-zero part is retained.

MT2--MT3 give absolute convergence for the one-sided zero sums, allowing
$\varrho\mapsto1-\varrho$ in the preceding identity. MT5 now yields

$$
\boxed{
\mathsf P_X-\sum_{n\ge2}\Lambda(n)\widetilde{\mathsf W}_X(n)
=\sum_\varrho m_\varrho\mathfrak M_X(\varrho)
+\mathsf E_X^{\rm Weil},}
\tag{MT6}
$$

with the exact retained correction

$$
\mathsf E_X^{\rm Weil}
=\mathsf P_X-\mathsf P_X^{\rm Weil}
+\mathcal W_{\mathbb R}(g_X)
+m_X\sum_\varrho m_\varrho r_\chi(\varrho),
\qquad
|\mathsf E_X^{\rm Weil}|\ll_\chi L\frac{\log b}{\sqrt b}=o(L_X).
$$

The poles are not defined equal to the continuum reference. The full
pole, archimedean and calibration discrepancy is instead explicitly
constructed and paid for this particular source.

### The unchanged first-prime deficit leaves one signed right-half head

Define

$$
\begin{aligned}
D_X^{(1)}&=\mathsf P_X-
 \sum_p(\log p)\mathsf W_X(p),\\
Z_X^{\rm right}(\mathsf T_X)
&=2\Re\sum_{\substack{0<\gamma\le\mathsf T_X\\\beta>1/2}}
m_\varrho\int_{t_0}^{t_m}
\widetilde H_{\mathcal B_X(t)}(\varrho)dt.
\end{aligned}
$$

The original unsmoothed weights remain in $D_X^{(1)}$; MR3 pays their
transport into the displayed smooth head. The same MF1 step-kernel
representation gives, for $0<\beta\le1/2$,

$$
\begin{aligned}
|\widetilde H_B(\varrho)|
&\le\frac{2^{\beta}}{|\varrho|}
\left[\frac a{\sqrt B}B^\beta
+s_B\int_B^U v^\beta k(v)dv\right]\\
&\le\frac{\sqrt2(a+4)}{|\varrho|}B^{\beta-1/2}
\le\frac{\sqrt2(a+4)}{|\varrho|}.
\end{aligned}
$$

Applying the already used SR1 zero-count moment to the same submultiset
pays that lower-half head by
$O_a(L(1+\log^2\mathsf T_X))=O_a(LY^2)=o(M_XL_X)$.
Conjugate pairing, MT4 and MT6 then retain precisely the right-half
head above. FP4 contributes the same positive higher-prime-power debit
$(2-a)L_X+o(L_X)$ when returning to first-power primes; it is charged
once, not reused as a second reserve. Combining these paid accounts
with MR3 gives

$$
\boxed{
|D_X^{(1)}-Z_X^{\rm right}(\mathsf T_X)|
\le C_{\rho,\chi,a}L
\left[QY+Y^2\mathsf H_X^{\rm hor}+1+
\frac{\log b}{\sqrt b}\right]+o(L_X)
=o(M_XL_X).}
\tag{MT7}
$$

All cores, phases and multiplicities in the head belong to the same
original residence. Uniformity includes every original tie and
$\Theta=1$. FP5's strict upper budget therefore transfers, with an
arbitrarily small fixed margin loss on the same cofinal full windows,
to the single requirement

$$
\boxed{
Z_X^{\rm right}(\mathsf T_X)\le C_1M_XL_X,
\qquad C_1<d(1-\kappa)/16.}
\tag{MT8}
$$

MT8 is unproved. The tail and reference payments do not supply a
favorable cofinal sequence or a sign for this growing head. Every fixed
actual zero eventually belongs to the common cutoff. MF2's already
established fixed-frequency comparison is reused; smoothness and
high-frequency suppression do not pay the original residence's
remaining phase relation. No independent sampling law, positive-
definite completion, infinite-family cancellation or RH conclusion
is inferred. The original first-prime bound and the full signed upper estimate remain unproved.

## The joint height account forces complete-response occupation at the total clock

Keep JM1--JM7's original RH-failure source, its fixed
$1-\Theta<\eta<1/2$, $d>0$, $0<\kappa<1$ and
$0<a<5\kappa/8$. Retain every original full window, prime label,
maximizing tie and outgoing weight. The complete response remains

$$
G_a(x)=s_x\int_x^\infty E(v)k(v)dv-\frac{aE(x)}{\sqrt x},
\qquad s_x=\sqrt x\log x,\quad E=x-\psi,
\quad k(x)=\frac{1+\log x}{x^2\log^2x}.
$$

The improper integral and all prime powers are retained. The generic
inputs are the already used finite centered-tail account, positive
weight estimates, bounded-variation quadrature and AM--GM inequality.
The new consumer is the same source's response at its total clock
$A=B+t$, followed by its unweighted real-center occupation. This
`repo-derived` paper application gives no upper estimate for the
original signed head, no new prime theorem and no Lean verification.

### Keep the local cancellation before bounding the past part

At an original label, PG1 gives $K(A)=B$. Put

$$
q=\frac{s_B}{s_A},\qquad
c=\frac{B\log B}{A\log A},\qquad
\mathsf H(x)=s_x\int_x^\infty E(v)k(v)dv.
$$

For sufficiently large source clocks, $0<q,c\le1$. Splitting the
same convergent integral, equivalently using the retained centered-tail
account, gives exactly

$$
\begin{aligned}
qG_a(A)
&=\mathsf H(B)-s_B\int_B^A E(v)k(v)dv
  -\frac{acE(A)}{\sqrt B},\\
E(A)&=t+Q(A),\qquad Q=K-\psi.
\end{aligned}
\tag{AO1}
$$

Thus the local $E(B)$ contribution cancels before its capacity is
estimated. No assumption about the size of the complete signed
difference $G_a(B)-G_a(A)$ is made. CR19's unabridged height and
removal gain supply

$$
\mathsf H(B)\ge
\frac d2\sqrt B\log B\,X^{-\eta}
+\chi_{p,u}\frac t{\sqrt B},\qquad
\chi_{p,u}\longrightarrow1
$$

uniformly in the original labels and ties. Both positive reserves
belong to that single original account.

Fix one capacity coefficient $C>8/5$. CR43--CR44 give, after one
common start,

$$
D_B:=B-K(B)=K(A)-K(B)\le Ct+H_C\sqrt B,
\qquad |Q(v)|\le H_Q\sqrt v.
$$

For every $v\in[B,A]$, monotonicity of the complete strict inventory
gives $K(v)\ge K(B)$. CR17 permits $A\le2B$. Consequently

$$
E(v)=v-K(v)+Q(v)
\le(C+1)t+(H_C+\sqrt2H_Q)\sqrt B.
$$

The original $k$ is positive and decreasing, and
$s_Bk(B)\le2B^{-3/2}$. Therefore a fixed constant $C_*$ supplies
the one-sided bound

$$
s_B\int_B^A E(v)k(v)dv
\le C_*\frac tB\frac t{\sqrt B}+C_*\frac tB.
\tag{AO2}
$$

Its direction is sufficient in AO1. The uniform $t/B\to0$ is
consumed on this retained past contribution, without converting
$o(V_X^{\rm lag})$ into $o(M_XL_X)$. Also
$acQ(A)/\sqrt B\le a\sqrt2H_Q$. Combining AO1--AO2, for every
fixed positive $\epsilon<1-a$, one common start gives

$$
qG_a(A)\ge
\frac d2\sqrt B\log B\,X^{-\eta}
+(1-a-\epsilon)\frac t{\sqrt B}-C_a.
\tag{AO3}
$$

All original choices are covered, including $\Theta=1$. The
normalization has been retained with its sign: the right side is
eventually positive uniformly, so $q\le1$ then permits
$G_a(A)\ge qG_a(A)$. No signed upper bound is divided by an
unpaid normalization factor.

### The same coercive calculation gives a total-clock margin

Set $M_X=X^{1/2-\eta}\log X$, $z=B/X$ and
$\ell_X=(d/8)X^{1-\eta}\log X$. Since every original
$t\ge\ell_X$, AO3 yields

$$
\frac{qG_a(A)}{M_X}\ge
\frac d2\sqrt z\frac{\log B}{\log X}
+\frac d8\frac{1-a-\epsilon}{\sqrt z}
-\frac{C_a}{M_X}.
$$

CR17 and the original floor give
$\log B/\log X\ge(1-\eta)/2$ beyond one common start.
The two positive terms exclude both $z\to0$ and $z\to\infty$
from any sequence of bounded normalized responses. On the remaining
fixed compact interval, $\log B/\log X\to1$ uniformly. Apply
JM2--JM3's already used AM--GM calculation there, first fixing
$\epsilon$ and then letting its fixed requested loss decrease.
This proves the same-source total-clock conclusion

$$
\boxed{
R_A:=\frac d2\sqrt{1-a},\qquad
\forall\delta>0\quad
G_a(A_i)\ge(R_A-\delta)M_X
\quad\text{for every original label and tie eventually}.}
\tag{AO4}
$$

It is a lower bound at $A_i$, with the full future integral and
original compensation. It does not assert an $o(M_XL_X)$
recentring difference or extend SI1's short-interval asymptotic.
The equality of $R_A$ with JM7's scalar margin when
$\eta<13/30$ does not identify their observations: AO4 concerns
$G_a(A_i)$ and holds for the entire original range $\eta<1/2$.
No attainment of the minimizing core ratio is asserted.

### Apply the existing total-clock quadrature to a clipped response

The already used complete-integral PNT estimate gives constants,
independent of $X$, with

$$
\int_2^\infty |E(v)|k(v)dv<\infty,
\qquad |E(v)|\le C_Ev\quad(v\ge2).
$$

On $[\ell_X,R_X]$, the ordinary derivative between prime-power
atoms is

$$
G_a'(v)=s_v'\int_v^\infty E(r)k(r)dr
-s_vE(v)k(v)-\frac a{\sqrt v}
+\frac{aE(v)}{2v^{3/2}},
\qquad s_v'=\frac{\log v+2}{2\sqrt v}.
$$

Each actual von Mangoldt atom contributes the retained positive
jump $a\Lambda(n)/\sqrt n$. The displayed density has absolute
integral $O_a(\sqrt{R_X}\log(eR_X))$. The elementary bound
$\Lambda(n)\le\log n$ gives
$\sum_{n\le R_X}\Lambda(n)/\sqrt n
\le2\sqrt{R_X}\log(eR_X)$. Thus the actual complete response has

$$
\operatorname{Var}_{[\ell_X,R_X]}G_a
\le C_a\sqrt{R_X}\log(eR_X).
\tag{AO5}
$$

No derivative of an infinite zero series or monotonicity of $G_a$
is used.

Fix $0<\tau<\tau'<R_A$, and define the bounded nonnegative readout

$$
F_X(v)=\min\left\{1,
\frac{(\tau'M_X-G_a(v))_+}{(\tau'-\tau)M_X}\right\}.
$$

AO4 makes every original left-tag value $F_X(A_i)$ zero beyond a
common start. Clipping is Lipschitz, so AO5 bounds its variation
by $C_a\sqrt{R_X}\log(eR_X)/[(\tau'-\tau)M_X]$.
Use the original least-core total clock $\mathcal A_X(t)$.
Assign $F_X(A_i)$ at the finitely many original tie tags. N2's
all-choice ordering leaves the tagged total-clock map nondecreasing;
composition cannot increase the readout's variation. Its integral
is unchanged by those finitely many assignments. The same Dragomir
arbitrary-partition bound already used in PT9 therefore gives

$$
0\le\int_{t_0}^{t_m}F_X(\mathcal A_X(t))dt
\le C_a\frac{\varepsilon_X^{\rm lab}
\sqrt{R_X}\log(eR_X)}{(\tau'-\tau)M_X}
=:\Delta_X=o(1/M_X).
$$

The unchanged label mesh is at most $e^{-5\ell_X/12}$ and
$\log R_X=o(\ell_X)$, which pay the last rate. Every original
outgoing weight, including the terminal one, is retained.

Now reuse PT10 and PG9 exactly. For the canonical visited set
$D_X=[\mathcal A_X(t_0),\mathcal A_X(t_m)]\setminus\bigcup_jG_j$,
they give $\mathcal A_{X\#}dt=\mathbf1_{D_X}dv$ up to
measure-zero endpoints and $|D_X|=L_X$. Since $F_X=1$ wherever
$G_a\le\tau M_X$,

$$
\boxed{
|D_X\cap\{G_a\le\tau M_X\}|\le\Delta_X,
\qquad
|D_X\cap\{G_a>\tau M_X\}|\ge L_X-\Delta_X.}
\tag{AO6}
$$

In particular the full real-center superlevel set in the selected
total-clock range has Lebesgue measure at least $L_X-o(1/M_X)$.
This is the original source's complete-response occupation; it is
not a replacement of its atomic $B$-occupation by Lebesgue measure.
Nonnegative clipping uses PT10's visited-set restriction and requires
no assigned sign for the skipped intervals.

### The remaining supplier is a complete-response large-value estimate

For a fixed $\tau<R_A$, an upper measure estimate below
$(1-\zeta)L_X$, with any fixed $\zeta>0$, on a common cofinal
sequence of these same original total-clock ranges would contradict
AO6 and hence exclude that RH-failure source. Such an estimate is
not supplied here. Its endpoints and threshold still come from the
same original windows.

Gafni--Tao's fixed-relative-error short-increment exceptional sets
are different observations. AO6 supplies a complete-response
superlevel requirement, not an inclusion in those short-increment
sets, a shrinking-tolerance theorem or an unconditional upper bound
for this new set. Fixed-anchor negative primitives and normal local
increments do not determine this complete future response.
The original signed upper estimate and MT8's actual-residence head remain open.
This application reuses its generic inequalities and existing
total-clock occupation identity; no new generic theorem,
literature-priority claim or kernel verification is made.


## Retain the compensation while controlling forward primitive excursions

Keep the original source and every full window, parameter and tie from
JM1--JM7, AO1--AO6 and MT8. In particular $0<a<5\kappa/8$,
$\eta<1/2$, $M_X=X^{1/2-\eta}\log X$ and
$C_*=d(1-\kappa)/16>0$ are unchanged. Write
$\mathcal J_X=\int_{t_0}^{t_m}G_a(\mathcal B_X(t))dt$ as in CQ5.
The source-specific consumer below keeps most of the original local
subtraction while moving the lower endpoint of its future integral
from $B$ to $A=B+t$. It then bounds that future by ordinary
real-center primitive excursions. This is a `repo-derived` paper
application; the resulting amplitude-weighted upper obligation is
unproved and is not a new prime theorem or Lean result.

### Absorb the finite past into the same local subtraction

At every intervening selected real clock, PG1 gives $K(A)=B$.
Put

$$
\Delta(A)=K(A)-K(K(A))=B-K(B)\ge0,
\qquad E(B)=\Delta(A)+Q(B).
$$

Nonnegativity follows from $B\le A$ and monotonicity of $K$.
All-choice ordering and CR17 extend the original uniform $t/B\to0$
to this entire real window: $t\le2\ell_X$ and its least core is at
least the original least left-endpoint core, whose ratio to
$\ell_X$ tends to infinity. The existing uniform
$|Q(v)|\le H_Q\sqrt v$ is retained.

Let $r=t/B$ and $c=B\log B/(A\log A)$. Monotonicity of the complete
$\psi$ gives $E(v)\le E(B)+v-B$ on $[B,A]$. The original decreasing
positive kernel, its exact integral, and $s_Bk(B)\le2B^{-3/2}$ give

$$
\begin{aligned}
I_{\rm past}:=s_B\int_B^A E(v)k(v)dv
&\le\frac{1-c}{\sqrt B}E(B)+\frac{t^2}{B^{3/2}}\\
&\le2r\frac{\Delta(A)}{\sqrt B}+2H_Qr
 +\frac{t^2}{B^{3/2}}.
\end{aligned}
\tag{PE1}
$$

Here $0\le1-c\le2r$ follows by integrating the derivative of
$v\log v$; no sign is assigned to $E(B)$.
If $t\le B^{3/4}$, the last term in PE1 is at most one.
If $t>B^{3/4}$, apply the existing LO1 with $u=B$, $v=A$.
Since $A/B\to1$ uniformly and $21/40<3/4$, it gives
$\Delta(A)\ge(9/200)t$ beyond one common start. Hence
$t^2/B^{3/2}\le(200/9)r\Delta(A)/\sqrt B$ in this second case.
For every fixed $0<\epsilon<a$, both cases therefore give

$$
I_{\rm past}\le\epsilon\frac{\Delta(A)}{\sqrt B}+2H_Q+1.
$$

Subtract the original $aE(B)/\sqrt B$ before discarding any term.
The remaining $Q(B)$ term is bounded by $aH_Q$, so

$$
\boxed{
G_a(B)\le s_B\int_A^\infty E(v)k(v)dv
 -(a-\epsilon)\frac{\Delta(A)}{\sqrt B}+C_\epsilon.}
\tag{PE2}
$$

The constant and start are uniform in the original labels and ties
and in their selected real interpolation. This uses no SI1,
$B\ge X$, $\Theta<1$ or bound on $V_X^{\rm lag}$.
CR24 already absorbs a quadratic lag into the positive removal gain;
PE2 instead absorbs it into the same actual local subtraction and
retains a nonnegative compensation credit for an upper comparison.
Neither the complete future integral nor the full recentering
error is declared small.

### Reuse the paid common horizon and bound its forward primitives

Use FH1's unchanged common horizon $\mathsf U_X$. It is eventually
beyond all original $A$ clocks as well as their cores, since
$A\le2B$ and $\log\mathsf U_X/\mathsf Y_X\to\infty$.
FH1 pays the integrated remote tail once at $o(L_X)$.
For any real center $x\ge b_X$, put $u_j=2^jx$ and
$v_j=\min(2u_j,\mathsf U_X)$. Define

$$
P_{X,j}(x)=u_j^{-3/2}
\sup_{u_j\le v\le v_j}\int_{u_j}^vE(w)dw
\quad(u_j<\mathsf U_X),
\qquad P_{X,j}(x)=0\quad(u_j\ge\mathsf U_X).
\tag{PE3}
$$

These are nonnegative continuous bounded readouts on each compact
center shell, using the actual complete $\psi$. The primitive is
continuous even at its prime-power atoms. Integrating each shell by
parts, with $F(v)=\int_{u_j}^vE(w)dw$, gives

$$
\int_{u_j}^{v_j}E(v)k(v)dv
=F(v_j)k(v_j)-\int_{u_j}^{v_j}F(v)k'(v)dv
\le u_j^{3/2}P_{X,j}(x)k(u_j).
$$

Consequently

$$
s_x\int_x^{\mathsf U_X}E(v)k(v)dv
\le\sum_j2^{-j/2}\frac{\log x}{\log(2^jx)}
\left(1+\frac1{\log(2^jx)}\right)P_{X,j}(x).
$$

All summands on the right are nonnegative. Thus multiplication by
$s_B/s_A\le1$ preserves this upper bound without dropping a signed
normalization factor. Set $c_X=1+1/\log b_X$ and
$N_X=\lceil\log_2(\mathsf U_X/b_X)\rceil$.
For the canonical visited set $D_X$ in PG9, define

$$
V_X^K=\int_{D_X}
\frac{K(x)-K(K(x))}{\sqrt{K(x)}}dx\ge0.
$$

Use PE2 and precisely PT10/PG9's existing total-clock change of
variables. Together with FH1 this gives

$$
\boxed{
\mathcal J_X\le c_X\sum_{j<N_X}2^{-j/2}
\int_{D_X}P_{X,j}(x)dx
 -(a-\epsilon)V_X^K+O_\epsilon(L_X)+o(L_X).}
\tag{PE4}
$$

No domination of atomic $B$-occupation or sign of skipped intervals
is assumed. The only new consumer of the occupation identity is
this nonnegative forward-primitive bound with its original credit.

### Count amplitudes on the same window, rather than only centers

Cover all possible $A$ centers by the dyadic shells
$S_r=[2^rb_X,2^{r+1}b_X)$, stopping after
$C_X+2\ell_X$, where $C_X$ is the original endpoint core ceiling.
There are $O(\mathsf Y_X)$ center shells. The existing refined FH1
horizon gives
$N_X=O(\mathsf Y_X^{5/3}(\log\mathsf Y_X)^{1/3})$, including
$\Theta=1$. Keep every future shell with its actual weight;
$\sum_{j<N_X}2^{-j/2}\le S:=2+\sqrt2$.

Put $L_{X,r}=|D_X\cap S_r|$, so $\sum_rL_{X,r}=L_X$, and define
ordinary unselected Lebesgue exceptional measures

$$
e_{X,r,j}(z)=|\{x\in S_r:P_{X,j}(x)>zM_X\}|.
$$

For fixed $\tau>0$ let

$$
\mathcal E_X(\tau)=\sum_{j<N_X}2^{-j/2}\sum_r
\int_\tau^\infty\min\{L_{X,r},e_{X,r,j}(z)\}dz.
\tag{PE5}
$$

The existing coarse PNT input $|E(v)|\le H_2v/\log^2v$ yields
$P_{X,j}(x)\le(3H_2/2)\sqrt{2^jx}/\log^2(2^jx)$ whenever the
shell is active. This supplies finite amplitude ceilings, not an
$M_X$-scale bound. Reuse the layer-cake formula inside the actual
consumer: the intersection at each level has measure at most both
$L_{X,r}$ and $e_{X,r,j}(z)$. Hence

$$
\sum_{j<N_X}2^{-j/2}\int_{D_X}P_{X,j}(x)dx
\le M_X[S\tau L_X+\mathcal E_X(\tau)].
$$

FH2--FH3, FP4, MR2--MR3 and MT7 already give
$\mathcal J_X-Z_X^{\rm right}(T_X)=o(M_XL_X)$.
Apply this paid transfer once, and use $M_X\to\infty$ in PE4:

$$
\boxed{
Z_X^{\rm right}(T_X)\le
c_XM_X[S\tau L_X+\mathcal E_X(\tau)]
 -(a-\epsilon)V_X^K+o(M_XL_X).}
\tag{PE6}
$$

The head, every actual zero and multiplicity, its prescribed cutoff,
all original ties and the single common cofinal sequence remain
unchanged. No smoothing loss is paid separately per shell.

A sufficient next supplier, not proved here, is that some fixed
$\epsilon\in(0,a)$, $\tau>0$ and $\delta>0$ satisfy

$$
c_X\left[S\tau+\frac{\mathcal E_X(\tau)}{L_X}\right]
 -(a-\epsilon)\frac{V_X^K}{M_XL_X}\le C_*-\delta
\tag{PE7}
$$

on a common cofinal sequence of original full windows.
Retain $c_X$ exactly: a potentially large cancellation against
$V_X^K$ does not permit replacing it by one for free.
The stronger condition $\tau=C_*/(4S)$ and
$\mathcal E_X(\tau)\le(C_*/4)L_X$ would give, after enlarging one
common start, $Z_X^{\rm right}(T_X)\le(3C_*/4)M_XL_X$ even without
using the credit. Neither condition has been established.

The observable PE3 explicitly retains

$$
\int_u^vE(w)dw=(v-u)E(u)
+\int_u^v[(w-u)-(\psi(w)-\psi(u))]dw.
$$

The already recorded Gafni--Tao short-increment result controls a
different observable, not this baseline-containing primitive.
The newer [Harm short-progression refinements](../Analytic/shortuniformity2026robininterfaces.md#short-increment-refinements-and-the-retained-robin-baseline)
also concern increments; their pointwise and mean-square refinements
do not supply PE7. Even at the visited initial center,
$E(A)=t+Q(A)$ is endogenous and cannot be set to zero.
A primitive allowance of order $M_Xu^{3/2}$ would require a relative
$u^2$ allowance of order $M_X/\sqrt u$, which is not one fixed
tolerance across the full retained horizon. Counting exceptional
centers without their amplitudes therefore leaves the stated gap.
The finite past is paid jointly with the original subtraction.
The amplitude-weighted forward-primitive estimate and the original signed
upper comparison remain unproved.

## Future visits to the same selected set have a paid compensation bound

Retain the complete original source, every full window and all ties from
PE1--PE7, including $\Theta=1$. Use the same canonical $D_X$, horizon
$\mathsf U_X$, real-center shells, future-shell weights and amplitude
normalization. This is a `repo-derived` paper application of PE2's
existing two-case lag estimate and PT10/PG9's occupation interface.
No new generic perturbation theorem, prime estimate or Lean result is
asserted. The application controls only future integration over the
same visited set; the unvisited future remains in the upper obligation.

Define

$$
\rho_X=\sup_{\substack{t\in[t_0,t_m]\\u\text{ active at }t}}
\frac{t}{\log u}\longrightarrow0,
\qquad
g_X(x)=\frac{K(x)-K(K(x))}{\sqrt{K(x)}}\quad(x\in D_X).
$$

The uniform limit is already supplied in PE2's real-clock scope,
including all active ties. In particular $V_X^K=\int_{D_X}g_X(x)dx$.
For almost every $w\in D_X$, put $B(w)=K(w)$ and
$t(w)=w-B(w)\in[t_0,t_m]$. The same actual complete error satisfies
$E(w)=t(w)+Q(w)$, with $|Q(w)|\le H_Q\sqrt w$.

Split the complete error spatially, without changing $\psi$:

$$
E_X^\circ(w)=\mathbf1_{D_X^c}(w)E(w).
$$

Define $P_{X,j}^\circ$, $e_{X,r,j}^\circ$ and
$\mathcal E_X^\circ(\tau)$ by the exact formulas PE3 and PE5,
replacing $E$ only by $E_X^\circ$. Their lower endpoints, upper
endpoints, zero conventions, $N_X$, $S_r$, $L_{X,r}$ and $M_X$
are unchanged. Every skipped gap and every exterior future point
through $\mathsf U_X$ remains in this complement. The integral
primitive remains continuous even where its integrand has jumps.

### Bound the perturbation on ordinary centers before taking occupations

Write $T_r=2^rb_X$. For any ordinary center $y\in S_r$ and
$u=2^jy<\mathsf U_X$, comparison of the two suprema gives

$$
\begin{aligned}
|P_{X,j}(y)-P_{X,j}^\circ(y)|
&\le u^{-3/2}
 \int_{D_X\cap[u,\min(2u,\mathsf U_X)]}|E(w)|dw\\
&\le\frac{t_mL_X}{u^{3/2}}+
 \frac{\sqrt2H_QL_X}{u}\\
&\le h_{rj}:=
 \frac{t_mL_X}{(2^jT_r)^{3/2}}+
 \frac{\sqrt2H_QL_X}{2^jT_r}.
\end{aligned}
\tag{VP1}
$$

When $u\ge\mathsf U_X$, both readouts are zero. The centers in
VP1 need not belong to $D_X$: this uniform shell bound controls
the unselected exceptional measures in PE5 as well as selected
values. No sign on $E$ or on a skipped interval is used.

A uniform perturbation by $h_{rj}$ shifts each normalized amplitude
threshold by at most $h_{rj}/M_X$. Integrating the corresponding
superlevel inclusions, with the cap $L_{X,r}$ retained, changes

$$
\int_\tau^\infty
\min\{L_{X,r},e_{X,r,j}(z)\}dz
$$

by at most $L_{X,r}h_{rj}/M_X$, in either direction, for every
$\tau\ge0$. This is the usual superlevel perturbation bound applied
inside the present consumer, rather than a separately delivered
generic lemma. Summing the original weights and enlarging only
the finite geometric sums gives

$$
\begin{aligned}
M_X|\mathcal E_X(\tau)-\mathcal E_X^\circ(\tau)|
\le{}&\frac43t_mL_X\sum_rL_{X,r}T_r^{-3/2}\\
&+\frac{\sqrt2}{1-2^{-3/2}}H_QL_X
 \sum_rL_{X,r}T_r^{-1}.
\end{aligned}
\tag{VP2}
$$

For $x\in D_X\cap S_r$, one has $T_r\le x<2T_r$ and
$B(x)\le x$. The original full label window has
$t_0\ge\ell_X$, $t_m\le2\ell_X$ and
$L_X=t_m-t_0\le\ell_X$, so $t_mL_X\le2t(x)^2$.
Also $L_X/x\le t(x)/B(x)\le\rho_X$.
Since $(8/3)2^{3/2}<8$ and
$2\sqrt2/(1-2^{-3/2})<5$, VP2 consequently gives

$$
M_X|\mathcal E_X(\tau)-\mathcal E_X^\circ(\tau)|
\le8\int_{D_X}\frac{t(x)^2}{B(x)^{3/2}}dx
 +5H_Q\rho_XL_X.
$$

Reuse the two cases already proved in the PE2 argument:
when $t\le B^{3/4}$ the ratio $t^2/B^{3/2}$ is at most one;
otherwise $\Delta(x)\ge(9/200)t$ beyond the same common start.
They give $t^2/B^{3/2}\le1+(200/9)\rho_Xg_X(x)$.
Thus, uniformly in the original full windows, all ties and every
$\tau\ge0$,

$$
\boxed{
M_X|\mathcal E_X(\tau)-\mathcal E_X^\circ(\tau)|
\le\frac{1600}{9}\rho_XV_X^K+
 (8+5H_Q\rho_X)L_X.}
\tag{VP3}
$$

This pays the amplitude-integrated effect of revisiting $D_X$,
without assuming $V_X^K=O(M_XL_X)$.

### Keep the correction inside the same signed upper account

For the unchanged $c_X$ put

$$
\gamma_X=\frac{1600}{9}c_X\rho_X\longrightarrow0,
\qquad
\omega_X=\frac{c_X(8+5H_Q\rho_X)}{M_X}\longrightarrow0.
$$

Apply VP3 once in PE6. The original head and already paid transfer
remain unchanged, and the resulting upper account is

$$
\boxed{
\begin{aligned}
\frac{Z_X^{\rm right}(T_X)}{M_XL_X}
\le{}&c_X\left[S\tau+
 \frac{\mathcal E_X^\circ(\tau)}{L_X}\right]\\
&-(a-\epsilon-\gamma_X)
 \frac{V_X^K}{M_XL_X}+\omega_X+o(1).
\end{aligned}}
\tag{VP4}
$$

For fixed $0<\epsilon<a$, the retained credit coefficient is
eventually positive. The term
$\gamma_XV_X^K/(M_XL_X)$ need not tend to zero and is not
discarded. The logarithmic factor $c_X$ is kept exactly.

The restricted estimate VP3 is supplied; the remaining sufficient
supplier is a strict joint upper comparison

$$
c_X\left[S\tau+\frac{\mathcal E_X^\circ(\tau)}{L_X}\right]
-(a-\epsilon-\gamma_X)\frac{V_X^K}{M_XL_X}
+\omega_X\le C_*-\delta
\tag{VP5}
$$

for some fixed $\epsilon\in(0,a)$, $\tau>0$ and $\delta>0$
on one common cofinal sequence of the original full windows.
VP5 is not proved here. In particular $E_X^\circ$ retains the
entire unvisited future, not just skipped gaps, and no sign or
phase balance is assigned to it. This application introduces
neither an independent sample nor a favorable tie choice or a
new subsequence. The original strict signed-head estimate remains unproved.

## Actual activation counts pay a class of skipped-gap excursions

Keep the original full source, all ties, clocks, windows and parameters
from PG1--PG3, PE3--PE6 and VP1--VP5. This application pays the internal
deviation on an explicitly classified family of actual skipped gaps.
It retains their baseline, every unclassified gap and the entire exterior
future through $\mathsf U_X$. It is a `repo-derived` paper application,
not a new generic prime theorem, Lean result or proof of VP5 or RH.

### Reuse the classical restriction on simultaneous threshold layers

The [existing Erdős--Nicolas note](../ArithSums/erdosnicolas1975repartition.md#exact-zero-benefit-exceptions-use-at-most-four-branches)
records Proposition 4(c)--(d) and its proof, printed pp.70--71.
The classical six-exponentials argument excludes a common positive
threshold for three distinct primes. Reuse that restriction for the
actual inventory's threshold price $\lambda(\xi)$; do not infer that
two cores at a nonlinear switch are adjacent CA integers.

In the present parameters the actual $p$-layer reward is

$$
r_{p,j}=\frac1{\log p}
\log\frac{p^{j+1}-1}{p(p^j-1)},
\qquad \lambda(\xi)=r_{p,j}.
$$

The layers of one prime have strictly decreasing rewards. Thus at most
two layers activate at one actual time. Also
$r_{p,j}\le\log(1+1/p)/\log p<\lambda(p)$, so the decreasing
price gives $p<\xi$. Retaining the full mass of every simultaneous
activation therefore gives

$$
dK(\{\xi\})\le2\log\xi.
\tag{AC1}
$$

For an original switch gap $G_s=(\alpha_s,\beta_s)$ let
$h_s=\beta_s-\alpha_s$ and let $m_s$ count its distinct actual
activation times. PG1's endpoint contacts and absence of activation
atoms at the endpoints give

$$
h_s=K(\beta_s)-K(\alpha_s)
\le2m_s\log\beta_s.
\tag{AC2}
$$

The restriction AC1 is classical. AC2 uses it on the same actual
inventory; $m_s$ is not uniformly bounded and the whole switch gap
is not treated as one threshold event.

### Classify actual gaps before comparing their primitives

Choose $\upsilon_X>0$ with $2\upsilon_X<b_X^{1/4}$, where $b_X$
is PE3's unchanged all-tie least core clock. Every gap endpoint is
at least $b_X$. Define the family

$$
\mathscr G_X^{(\upsilon)}=
\left\{G_s:
m_s\log(2\alpha_s)\le\upsilon_X\alpha_s^{3/4}\right\}.
\tag{AC3}
$$

This is a classification within each original window. It does not
discard a window, select a favorable tie or impose a sign on $E$.
If a classified gap had $\beta\ge2\alpha$, AC2 and monotonicity of
$v/\log v$ for $v>e$ would give

$$
m_s\ge\frac{\beta}{4\log\beta}
\ge\frac{\alpha}{2\log(2\alpha)},
\qquad
\upsilon_X\ge\frac{\alpha^{1/4}}2\ge\frac{b_X^{1/4}}2,
$$

a contradiction. Consequently, for every classified gap,

$$
\beta_s<2\alpha_s,
\qquad h_s\le2\upsilon_X\alpha_s^{3/4}.
\tag{AC4}
$$

Write $r_s(w)=w-s-K(w)$ on that gap. The original decomposition is
$E(w)=s+Q(w)+r_s(w)$, with $Q=K-\psi$. Define only a comparison
integrand,

$$
\widehat E_X^{(\upsilon)}(w)=E_X^\circ(w)
-\sum_{G_s\in\mathscr G_X^{(\upsilon)}}
\mathbf1_{G_s}(w)r_s(w).
\tag{AC5}
$$

On a classified gap it equals $s+Q(w)$. On $D_X$ it is zero;
everywhere else it is the unchanged $E_X^\circ$. In particular it
preserves all unclassified gaps and both exterior portions that an
ordinary center can see. It is not a modified prime-counting function.

Form $\widehat P_{X,j}^{(\upsilon)}$,
$\widehat e_{X,r,j}^{(\upsilon)}$ and
$\widehat{\mathcal E}_X^{(\upsilon)}(\tau)$ by the original
PE3--PE5 and VP definitions, replacing only the integrand by AC5.
Keep the original centers, shell cap $L_{X,r}$, normalization $M_X$,
horizon and the zero convention when $2^jx\ge\mathsf U_X$.
These primitives are finite and continuous on each compact center
shell: AC5 is locally bounded and has the original finite horizon.

### Pay only the last unfinished classified gap

Reuse the actual nonnegative PG2 pressure, with no new dominance
assumption: $\mathscr P_s'=r_sk$, $\mathscr P_s\ge0$ and
$\mathscr P_s(\alpha)=\mathscr P_s(\beta)=0$. Since $k$ decreases,
integration by parts gives, for every $y\in[\alpha,\beta]$,

$$
\int_y^\beta r_s(w)dw
=-\frac{\mathscr P_s(y)}{k(y)}
-\int_y^\beta\mathscr P_s(w)(1/k(w))'dw\le0.
$$

Endpoint contact and monotonicity of $K$ also give
$w-\beta\le r_s(w)\le w-\alpha$. For
$\alpha\le y\le z\le\beta$, apply this pointwise bound and the
preceding suffix inequality in the two directions:

$$
\int_y^z r_s(w)dw
\le\frac12\min\{(z-\alpha)^2,(\beta-z)^2\}
\le\frac{h_s^2}{8}.
\tag{AC6}
$$

For any one interval $[u,v]$, its initial classified-gap suffix and
every complete classified gap have nonpositive residual contribution.
Only its final unfinished classified gap can leave a positive one.
If both endpoints lie in the same gap, AC6 applies directly.
Thus this bound is not summed over all gaps. For the original forward
range $u\le v\le\min(2u,\mathsf U_X)$, that last gap has
$\alpha_s<v\le2u$. AC4 and AC6 give

$$
u^{-3/2}\int_u^v
\sum_{G_s\in\mathscr G_X^{(\upsilon)}}
\mathbf1_{G_s}(w)r_s(w)dw
\le\frac{h_s^2}{8u^{3/2}}
\le\sqrt2\,\upsilon_X^2.
$$

If there is no unfinished classified gap, the left side is nonpositive.
This comparison holds at each original endpoint $v$ before taking
the same supremum. For every ordinary center $x\ge b_X$, including
centers outside $D_X$, it follows that

$$
P_{X,j}^\circ(x)
\le\widehat P_{X,j}^{(\upsilon)}(x)
+\sqrt2\,\upsilon_X^2.
\tag{AC7}
$$

Move the normalized amplitude threshold by
$\sqrt2\upsilon_X^2/M_X$ inside the same capped layer-cake
consumer used in VP3. Each shell integral changes in this upper
direction by at most $\sqrt2\upsilon_X^2L_{X,r}/M_X$.
Since $\sum_rL_{X,r}=L_X$ and
$\sum_{j<N_X}2^{-j/2}\le S=2+\sqrt2$, this gives, for all $\tau\ge0$,

$$
M_X\mathcal E_X^\circ(\tau)
\le M_X\widehat{\mathcal E}_X^{(\upsilon)}(\tau)
+(2+2\sqrt2)\upsilon_X^2L_X.
\tag{AC8}
$$

AC8 is a one-sided occupation comparison, not a bound on the absolute
difference. Its cost has no factor counting gaps, center shells or
future shells.

### Keep the same credit and all remaining future contributions

One choice needing no extra arithmetic hypothesis is

$$
\upsilon_X=\min\{b_X^{1/8},M_X^{1/4}\}\longrightarrow\infty.
\tag{AC9}
$$

The original $b_X,M_X\to\infty$ make its strict size condition
eventually valid, and $\upsilon_X^2/M_X\le M_X^{-1/2}\to0$.
Substitute AC8 once into VP4 to obtain

$$
\boxed{
\begin{aligned}
\frac{Z_X^{\rm right}(T_X)}{M_XL_X}
\le{}&c_X\left[S\tau+
\frac{\widehat{\mathcal E}_X^{(\upsilon)}(\tau)}{L_X}\right]\\
&-(a-\epsilon-\gamma_X)\frac{V_X^K}{M_XL_X}
+\omega_X
+\frac{(2+2\sqrt2)c_X\upsilon_X^2}{M_X}+o(1).
\end{aligned}}
\tag{AC10}
$$

The explicit added term tends to zero independently of the size of
$V_X^K/(M_XL_X)$. The exact $c_X$ and the entire credit coefficient
remain. All original full windows, maximizing ties and the full
$\Theta\in(1/2,1]$ range are retained; no favorable subsequence is
introduced.

This partial payment covers only $r_s$ on AC3's classified gaps.
No positive proportion or eventual coverage of all gaps is established.
Even if every gap qualified, their $s+Q(w)$ baselines and the entire
exterior future would remain in AC5. The missing sufficient estimate
is still a strict joint upper comparison for this residual occupation
and the same $V_X^K$ credit, leaving $C_*-\delta$ for fixed positive
parameters on the original common cofinal sequence. That estimate,
MT8 remains unproved.

## The original source clock localizes skipped-gap baselines

Retain AC1--AC10's complete original source and its classified family
$\mathscr G_X^{(\upsilon)}$, with AC9's choice of $\upsilon_X$.
This `repo-derived` paper application pays a specific remaining term:
the source-time baseline of every actual gap above an auxiliary clock
cutoff. Its input $s<t_m\le2\ell_X$ is the original full-window bound
already used in VP2--VP3. The square-root $Q$ allowance and the
ordinary-center capped-occupation perturbation argument are also
reused. No new generic perturbation theorem, literature prime estimate
or Lean result is asserted.

### Localize the baseline without truncating the future horizon

Let $\mathscr G_X$ contain all original skipped gaps and put
$\mathfrak G_X=\bigcup_{G_s\in\mathscr G_X}G_s$. Keep the original
$I_X,D_X,\mathsf U_X$ and $\widehat E_X^{(\upsilon)}$.
For any $H>0$ define only a comparison integrand:

$$
E^{\rm loc}_{X,H}(w)=\widehat E_X^{(\upsilon)}(w)
-\mathbf1_{\mathfrak G_X}(w)Q(w)
-\sum_{G_s\in\mathscr G_X}
 s\,\mathbf1_{G_s\cap[H,\infty)}(w).
\tag{BL1}
$$

The actual gaps are disjoint. Thus, almost everywhere, BL1 is zero
on $D_X$, is $s\mathbf1_{\{w<H\}}$ on a classified gap, is
$s\mathbf1_{\{w<H\}}+r_s(w)$ on an unclassified gap, and is the
original $E(w)$ outside $I_X$. It retains every unclassified residual
and both exterior portions visible to an ordinary center. Neither
$K$ nor $\psi$ nor an original clock is changed.

Define $P^{\rm loc}_{X,H,j}$, $e^{\rm loc}_{X,H,r,j}$ and
$\mathcal E^{\rm loc}_{X,H}(\tau)$ by PE3--PE5's exact formulas,
replacing only the integrand by BL1. Their centers, endpoints, shell
caps $L_{X,r}$, normalization $M_X$, future-shell weights, horizon
and zero convention remain unchanged. The primitive is continuous
on compact center shells even if $H$ cuts through a gap.

### Pay the high-clock part at every ordinary center

Put

$$
C_{1/2}=\frac23(2\sqrt2-1),\qquad
h_{X,H}=\frac{t_m}{\sqrt H}+C_{1/2}H_Q.
$$

Beyond the existing common start for $|Q(w)|\le H_Q\sqrt w$,
fix any ordinary center $x\ge b_X$, any future index $j$, and
$u=2^jx<\mathsf U_X$. For every permitted endpoint
$u\le v\le\min\{2u,\mathsf U_X\}$, disjointness and
$0<s<t_m$ give

$$
\left|\int_u^v
[\widehat E_X^{(\upsilon)}(w)-E^{\rm loc}_{X,H}(w)]dw\right|
\le H_Q\int_u^{2u}\sqrt w\,dw
+t_m|[u,2u]\cap[H,\infty)|.
\tag{BL2}
$$

The first integral is $C_{1/2}u^{3/2}$. For the second term,

$$
u^{-3/2}|[u,2u]\cap[H,\infty)|\le H^{-1/2}.
$$

Indeed for $u\ge H$ it is at most $u^{-1/2}$; for $u<H$, writing
$z=u/H\in(0,1)$ reduces it to
$(2z-1)_+/z^{3/2}\le1$. The latter follows from
$z^{3/2}-2z+1\ge0$ on $[0,1]$: this expression decreases to zero
there, since its derivative is $(3/2)\sqrt z-2<0$.

Normalize BL2 and take the two suprema over the same endpoints.
For every ordinary center, including centers outside $D_X$,

$$
\boxed{
|\widehat P_{X,j}^{(\upsilon)}(x)-P^{\rm loc}_{X,H,j}(x)|
\le h_{X,H}.}
\tag{BL3}
$$

When $u\ge\mathsf U_X$ both readouts are zero. BL3 therefore also
controls the unselected center measures in the occupation consumer.
Apply the existing VP2--VP3 capped-superlevel perturbation argument:
a threshold shift of $h_{X,H}/M_X$ changes each amplitude integral
by at most $L_{X,r}h_{X,H}/M_X$, in either direction, for every
$\tau\ge0$. Summing the unchanged weights and using
$\sum_rL_{X,r}=L_X$ and $\sum_{j<N_X}2^{-j/2}\le S=2+\sqrt2$ gives

$$
\boxed{
M_X|\widehat{\mathcal E}_X^{(\upsilon)}(\tau)
-\mathcal E^{\rm loc}_{X,H}(\tau)|
\le S\left(\frac{t_m}{\sqrt H}+C_{1/2}H_Q\right)L_X.}
\tag{BL4}
$$

No gap count, coverage fraction, selected-center density or upper
bound on the lag credit appears. BL4 is an absolute comparison of
these two occupation functionals; AC8's earlier removal of classified
residuals remains a separate one-sided comparison.

### Use the witness scale rather than a bound on the original clocks

The unchanged normalization supplies

$$
t_m\le2\ell_X=\frac d4M_X\sqrt X.
$$

Consequently BL4 gives, uniformly in the original full windows,
all maximizing ties and $\tau\ge0$,

$$
\frac{|\widehat{\mathcal E}_X^{(\upsilon)}(\tau)
-\mathcal E^{\rm loc}_{X,H}(\tau)|}{L_X}
\le\frac{Sd}{4}\sqrt{\frac XH}
+\frac{SC_{1/2}H_Q}{M_X}.
\tag{BL5}
$$

For $H=RX$ this bounds the first term by $Sd/(4\sqrt R)$.
For the single deterministic choice

$$
H_X=X(\log X)^2,
$$

it instead gives

$$
\boxed{
\frac{|\widehat{\mathcal E}_X^{(\upsilon)}(\tau)
-\mathcal E^{\rm loc}_{X,H_X}(\tau)|}{L_X}
\le\frac{Sd}{4\log X}+\frac{SC_{1/2}H_Q}{M_X}=o(1).}
\tag{BL6}
$$

This pays the high-clock source-time baselines of all actual gaps,
including high-activation-complexity gaps. It does not bound their
residuals. The estimate uses neither polynomial original clocks nor
a horizon ending at $H_X$, and retains $\Theta=1$. It does not assert
that any original clock lies below $H_X$. In particular, the entire
exterior future and every unclassified residual above $H_X$ stay in
BL1. The $Q$ allowance is already available independently; the
additional payment is for the retained $s$-term above $H_X$.

### Insert the payment in the unchanged joint account

Apply BL4 once to AC10, keeping the exact $c_X$ and credit coefficient:

$$
\boxed{
\begin{aligned}
\frac{Z_X^{\rm right}(T_X)}{M_XL_X}
\le{}&c_X\left[S\tau+
\frac{\mathcal E^{\rm loc}_{X,H}(\tau)}{L_X}\right]
-(a-\epsilon-\gamma_X)\frac{V_X^K}{M_XL_X}\\
&+\omega_X+\frac{(2+2\sqrt2)c_X\upsilon_X^2}{M_X}
+\frac{c_XS}{M_X}\left(\frac{t_m}{\sqrt H}+C_{1/2}H_Q\right)
+o(1).
\end{aligned}}
\tag{BL7}
$$

For $H=H_X$ the newly displayed allowance is at most
$c_XS[d/(4\log X)+C_{1/2}H_Q/M_X]\to0$.
It introduces no new multiple of $V_X^K$; the potentially large
$\gamma_XV_X^K/(M_XL_X)$ remains inside the original coefficient.
No assumption $V_X^K=O(M_XL_X)$ is used. The absolute difference
between the joint accounts formed from the two occupations is also
bounded by this same allowance, even if their separate terms are large.
Every comparison is uniform before choosing the original cofinal
sequence, so no new sequence or favorable tie is introduced.

At $H=H_X$, the remaining comparison integrand is exactly, almost
everywhere,

$$
E^{\rm loc}_{X,H_X}(w)=\mathbf1_{I_X^c}(w)E(w)
+\sum_{G_s\in\mathscr G_X}s\mathbf1_{G_s\cap\{w<H_X\}}(w)
+\sum_{G_s\notin\mathscr G_X^{(\upsilon)}}\mathbf1_{G_s}(w)r_s(w).
$$

A sufficient supplier, still unproved, is that fixed
$0<\epsilon<a$, $\tau>0$ and $\delta>0$ satisfy

$$
c_X\left[S\tau+
\frac{\mathcal E^{\rm loc}_{X,H_X}(\tau)}{L_X}\right]
-(a-\epsilon-\gamma_X)\frac{V_X^K}{M_XL_X}
\le C_*-\delta
\tag{BL8}
$$

on one common cofinal sequence of the original qualifying full
windows, retaining every original label and maximizing tie.
BL6 gives no favorable occupation bound for the baseline below $H_X$,
no estimate for the retained unclassified residuals and no signed
bound for the exterior $E$. Near $w\asymp X$, even the baseline
majorant $t_m/\sqrt w$ is of order $M_X$; the same localization bound
does not pay that term with a vanishing allowance.
The strict combined supplier BL8 and the MT8 estimate remain unproved. This application has no Lean/kernel proof.
## Weighted short-interval counts pay more actual gap residuals

Retain the full source, all original windows and ties, $\Theta=1$,
BL1--BL7's horizon and exact credit. The new consumer is the positive
residual area on a comparable actual gap. It uses the published
[Thorner--Zaman weighted short-interval estimate](../Analytic/shortuniformity2026robininterfaces.md#effective-weighted-prime-counts-in-short-intervals),
with LO1's already established first-layer endpoint rule. The original
PG2 suffix sign and AC/VP capped-occupation comparison are reused.
This is a `repo-derived` paper application, not a new prime theorem,
generic perturbation theorem, Lean result or RH proof.

### Match the published weighted count to the actual strict inventory

Use Theorem 1.1 of arXiv:2108.10878v2 with modulus $2$, residue $1$
and fixed $\varepsilon_{\rm TZ}=1/60$. There is no nontrivial real
character modulo $2$, so the exceptional-zero branch is absent;
$\lambda_{\rm TZ}=1$ and $\theta_{\rm TZ}+\varepsilon_{\rm TZ}=3/5$.
The actual increment intervals used below start at $\alpha\to\infty$,
so all their primes are odd; restriction to odd primes already gives
the lower bound in PA1's wider length range.
The parameter $\varepsilon_{\rm TZ}$ is independent of the fixed
$\epsilon$ in BL7's credit coefficient.

Put

$$
\Phi(y)=\left(\frac{\log y}{\log\log y}\right)^{1/3},\qquad
\mathfrak e(y)=e^{-c\Phi(y)}.
$$

The published effective constants, with a smaller fixed $c>0$, give
fixed $C>0$ and one start such that, uniformly for
$\alpha\le z\le2\alpha$ and $z^{3/5}\le h\le z$,

$$
\sum_{z-h<p\le z}\log p\ge h[1-C\mathfrak e(\alpha)].
\tag{PA1}
$$

Indeed the source's error denominator at modulus $2$ is

$$
\log2+(\log(z/h))^{2/3}
 (\log^+\log(z/h))^{1/3}
 +(\log z)^{2/5}(\log\log z)^{1/5}.
$$

It is at most a fixed multiple of
$(\log\alpha)^{2/3}(\log\log\alpha)^{1/3}$ in this range.
The first product is zero by its continuous convention when
$\log(z/h)=0$. The numerator is at least $\log\alpha$,
which supplies PA1 after decreasing $c$.
These are weighted prime sums; no extra $\log\alpha$ factor is
charged to a prime-count error.

### Bound positive residual area on every comparable actual gap

Let $G_s=(\alpha,\beta)$ be any original actual gap with
$h=\beta-\alpha\le\alpha$. Set $T_\alpha=1+(2\alpha)^{3/5}$.
PG1's endpoint contact and monotonicity of the same strict $K$ give

$$
r_s(\alpha+t)=t-[K(\alpha+t)-K(\alpha)]\le t
\qquad(0\le t\le h).
$$

If $t\ge T_\alpha$, every prime in $(\alpha,\alpha+t-1]$
has its first activation strictly in $(\alpha,\alpha+t)$ by the
existing rule $p<\xi_{p,1}<p+1$. Its full $\log p$ mass belongs
to this $K$ increment. Higher layers and simultaneous activations
remain nonnegative parts of the same full inventory. In PA1 take
$z=\alpha+t-1$ and $h_{\rm TZ}=t-1$. Then
$\alpha\le z\le2\alpha$, $z-h_{\rm TZ}=\alpha$ and
$h_{\rm TZ}\ge(2\alpha)^{3/5}\ge z^{3/5}$, so

$$
r_s(\alpha+t)
\le t-(t-1)[1-C\mathfrak e(\alpha)]
\le1+C\mathfrak e(\alpha)t.
$$

Integrating these nonnegative upper bounds on the two ranges gives

$$
\boxed{
\int_\alpha^\beta(r_s(w))_+dw
\le\frac{T_\alpha^2}{2}+h
 +\frac C2\mathfrak e(\alpha)h^2
\ll\alpha^{6/5}+h+\mathfrak e(\alpha)h^2.}
\tag{PA2}
$$

If $h<T_\alpha$, the first upper bound alone suffices. PA2 therefore
holds for every sufficiently large comparable actual gap, independently
of the following classification. Its right side also bounds
$\int_y^z r_s(w)dw$ for every $\alpha\le y\le z\le\beta$.
Unlike the generic $h^2/8$ estimate, PA2 gives a decaying coefficient
on the long-range quadratic term using an actual arithmetic count.
The contact at $\alpha$ is essential; an exterior interval without
that contact would retain its unbounded starting baseline.

### Enlarge the paid class without claiming any coverage fraction

Keep AC9's unchanged $\upsilon_X=\min\{b_X^{1/8},M_X^{1/4}\}$ and
set

$$
\mathscr G_X^{\rm ar}
=\left\{G_s:
h_s\le\upsilon_X\alpha_s^{3/4}
             e^{c\Phi(\alpha_s)/2}\right\}.
\tag{PA3}
$$

Every endpoint has $\alpha_s\ge b_X$. Since
$\upsilon_X\le b_X^{1/8}\le\alpha_s^{1/8}$ and
$\Phi(y)/\log y\to0$, eventually
$e^{c\Phi(\alpha_s)/2}\le\alpha_s^{1/16}$. Thus
$h_s/\alpha_s\le\alpha_s^{-1/16}\le b_X^{-1/16}\to0$
uniformly throughout this class. PA2 applies there beyond one common
start, including arbitrarily large original clocks.

AC4 already gives $h_s\le2\upsilon_X\alpha_s^{3/4}$ on the old
class $\mathscr G_X^{(\upsilon)}$. Since
$e^{c\Phi(\alpha_s)/2}\to\infty$ uniformly for $\alpha_s\ge b_X$,

$$
\mathscr G_X^{(\upsilon)}\subseteq\mathscr G_X^{\rm ar}
\tag{PA4}
$$

beyond that same enlarged start. No existence or positive proportion
of newly admitted gaps is asserted.

The criteria can be distinguished without assigning such a gap to
an actual window. If an actual gap satisfies
$3\upsilon_X\alpha_s^{3/4}\le h_s\le
\upsilon_X\alpha_s^{3/4}e^{c\Phi(\alpha_s)/2}$, its first-layer
activation times are distinct because they lie in disjoint
$(p,p+1)$ intervals. PA1 applied up to $\beta_s-1$ consequently gives

$$
m_s\log(2\alpha_s)
\ge\sum_{\alpha_s<p\le\beta_s-1}\log p
\ge(1-o(1))h_s>\upsilon_X\alpha_s^{3/4}.
$$

Such a gap would be outside AC3's old class and inside PA3. This
conditional comparison does not prove that a gap in that band exists.

### Apply the existing last-unfinished-gap and occupation consumers

Remove only the still-unpaid residuals in the added class:

$$
R_X^{\rm add}(w)=
\sum_{G_s\in\mathscr G_X^{\rm ar}\setminus\mathscr G_X^{(\upsilon)}}
\mathbf1_{G_s}(w)r_s(w),\qquad
E_X^{\rm red}(w)=E^{\rm loc}_{X,H_X}(w)-R_X^{\rm add}(w).
\tag{PA5}
$$

PG2's nonpositive unweighted suffix is available on every actual gap,
not only on AC3's classified family. Reuse the AC6--AC7 consumer:
in any interval $[u,v]$ the initial suffix and every complete added
gap have nonpositive contribution. Only the final unfinished added
gap can need payment; if both endpoints are in one gap, PA2 applies
directly. For $u\le v\le\min\{2u,\mathsf U_X\}$ its left endpoint
satisfies $\alpha_s<v\le2u$. Dividing PA2 by $u^{3/2}$ and using PA3,
$h_s\le\alpha_s$ and $\alpha_s\ge b_X$, gives one fixed $C_2>0$ with

$$
u^{-3/2}\int_u^vR_X^{\rm add}(w)dw
\le J_X:=C_2[\upsilon_X^2+b_X^{-3/10}].
\tag{PA6}
$$

Here $\mathfrak e(\alpha_s)h_s^2/\alpha_s^{3/2}
\le\upsilon_X^2$ and $h_s/\alpha_s^{3/2}\le\alpha_s^{-1/2}$.
When no final unfinished added gap exists, the integral is nonpositive.
There is no factor counting gaps or future shells.

Define $P_{X,j}^{\rm red}$, $e_{X,r,j}^{\rm red}$ and
$\mathcal E_X^{\rm red}(\tau)$ by the unchanged PE3--PE5 formulas,
with integrand PA5 and the original zero convention. PA6 holds before
taking the same endpoint supremum at every ordinary center
$x\ge b_X$, including centers outside $D_X$. Directly applying
VP/AC's existing capped layer-cake comparison gives

$$
P_{X,H_X,j}^{\rm loc}(x)\le P_{X,j}^{\rm red}(x)+J_X,
\qquad
\mathcal E_{X,H_X}^{\rm loc}(\tau)
\le\mathcal E_X^{\rm red}(\tau)+\frac{SJ_X}{M_X}L_X.
\tag{PA7}
$$

All original caps $L_{X,r}$, center shells, future weights and the
full horizon remain. PA7 is one-sided, not an absolute perturbation
estimate. It uses no selected-center density or $|S_r|/L_{X,r}$ factor.

### Retain the remaining baseline, exterior and credit together

Apply PA7 once in BL7. The original explicitly paid allowances are
unchanged, and the additional normalized allowance is

$$
\Delta_X^{\rm add}:=\frac{c_XSJ_X}{M_X}
\le C_2Sc_X\left[M_X^{-1/2}
+\frac{b_X^{-3/10}}{M_X}\right]\longrightarrow0.
\tag{PA8}
$$

The leading upper account is therefore the same expression with
$\mathcal E_X^{\rm red}$ replacing $\mathcal E_{X,H_X}^{\rm loc}$:

$$
\frac{Z_X^{\rm right}(T_X)}{M_XL_X}
\le c_X\left[S\tau+\frac{\mathcal E_X^{\rm red}(\tau)}{L_X}\right]
-(a-\epsilon-\gamma_X)\frac{V_X^K}{M_XL_X}
+\mathfrak r_X^{\rm old}+\Delta_X^{\rm add},
$$

where $\mathfrak r_X^{\rm old}=o(1)$ denotes exactly BL7's old
allowances at $H=H_X$, including $\omega_X$ and the AC9 payment.
The exact $c_X$ and entire credit coefficient remain; no new
multiple of $V_X^K$ is introduced or discarded.

Almost everywhere, the retained integrand is exactly

$$
E_X^{\rm red}(w)=\mathbf1_{I_X^c}(w)E(w)
+\sum_{G_s\in\mathscr G_X}s\mathbf1_{G_s\cap\{w<H_X\}}(w)
+\sum_{G_s\notin\mathscr G_X^{\rm ar}}\mathbf1_{G_s}(w)r_s(w).
$$

Thus every low-clock baseline, the entire exterior arithmetic future
and every residual outside PA3 remain. Added residuals are paid on
their whole gaps, including portions above $H_X$. No original source,
window, tie, phase or horizon is changed, and no new cofinal sequence
is selected.

The remaining sufficient strict joint upper has not been established.
For the full contradiction objective, JM4's already recorded budget
$R_0-\delta$, or JM7's $R_\eta-\delta$, with fixed $\delta>0$,
can be used on the same original cofinal sequence; the stronger
MT8/BL8 budget remains unproved as well. These existing lower-margin
routes are reused, not new conclusions of PA1--PA8. The near-clock
baselines, remaining residuals and exterior $E$ still need a single
joint arithmetic estimate against the original credit.
The original strict signed upper remains unproved; this application has no Lean/kernel verification.

## Direct actual-center integration pays every complete gap residual

Keep the original full source, all ties and every qualifying full window
from PE2, PG1--PG3, PG9 and JM1--JM7, including $\Theta=1$.
This `repo-derived` paper application uses the actual selected centers
before PE3's ordinary-center endpoint suprema. It pays all original
gap residuals by their existing exact weighted cancellation, rather
than assuming they belong to PA3's classified family. The remaining
low-clock baseline and full upper exterior still require a joint
estimate against the original credit. No new generic kernel identity,
prime theorem, literature-priority claim or Lean result is asserted.

Let $B(t)=\mathcal B_X(t)$, $A(t)=t+B(t)$,
$s_B=\sqrt B\log B$, $k=-\lambda'$, and
$\rho_X=\sup t/B\to0$, with PE2/VP1's same actual real-clock scope.
Keep $I_X=[A_0,A_m]$, $D_X$ and the original actual gaps
$G_s=(\alpha_s,\beta_s)$ from PG9, including switches at $t_0$
and excluding switches at $t_m$. The canonical endpoint $A_m$ is
unchanged. All endpoint tie tags have measure zero in source integration.
The common FH1 horizon $\mathsf U_X$ remains beyond $A_m$.

### Apply the existing gap equality before taking a primitive supremum

At almost every selected source time $t$, all future actual gaps lie
wholly above $A(t)$ and below $A_m$. PG2 gives, on every such gap,

$$
\int_{\alpha_s}^{\beta_s}r_s(w)k(w)dw
=\mathscr P_s(\beta_s)-\mathscr P_s(\alpha_s)=0,
\qquad r_s(w)=w-s-K(w).
\tag{DR1}
$$

Earlier gaps lie below $A(t)$ and contribute nothing to its forward
integral. Thus DR1 removes every gap residual from that actual signed
integral, including gaps outside PA3. On $D_X$ the same original
$E(w)$ equals $t(w)+Q(w)$; on $G_s$ it equals $s+Q(w)+r_s(w)$.
No sign on $Q$ or on the upper exterior is added.

For $H>0$, put $q_s=\min\{\beta_s,H\}$ and define the actual
low-clock baseline exposure

$$
\begin{aligned}
\mathfrak B_{X,H}
&=\int_{t_0}^{t_m}s_{B(t)}
 \sum_{\substack{t\le s<t_m\\\alpha_s<H}}
 s[\lambda(\alpha_s)-\lambda(q_s)]dt\\
&=\sum_{\substack{t_0\le s<t_m\\\alpha_s<H}}
 s[\lambda(\alpha_s)-\lambda(q_s)]
 \int_{t_0}^{s}s_{B(t)}dt\ge0.
\end{aligned}
\tag{DR2}
$$

The second expression is finite Fubini on the same source. When $H$
cuts a gap, its partial price difference is retained. It does not
truncate DR1's residual integration. No size estimate for DR2 follows
from writing it as this sum.

Retain the complete upper exterior in the signed quantity

$$
\mathfrak T_X=
\left(\int_{t_0}^{t_m}s_{B(t)}dt\right)
\int_{A_m}^{\mathsf U_X}E(w)k(w)dw.
\tag{DR3}
$$

The entire interval $(A_m,\mathsf U_X)$, even for superpolynomial
$\mathsf U_X$, is present. FH1 separately pays the remote tail beyond
$\mathsf U_X$ at $o(L_X)$. There is no lower exterior in a forward
integral starting at an actual $A(t)\in I_X$.

### Pay future visits and the high-clock baseline in this direct account

Reuse $|Q(w)|\le H_Q\sqrt w$ and GPP4's already evaluated positive
kernel moment. Because $B\le A$, it gives

$$
s_B\int_A^{A_m}|Q(w)|k(w)dw\le2H_Q.
$$

For future visits to $D_X$, monotonicity of $k$ and
$s_Bk(A)\le s_Bk(B)\le2B^{-3/2}$ give

$$
s_B\int_{D_X\cap[A,A_m]}t(w)k(w)dw
\le\frac{2t_mL_X}{B^{3/2}}
\le\frac{4t^2}{B^{3/2}}.
$$

The last inequality uses only the original full window:
$L_X\le\ell_X\le t$ and $t_m\le2\ell_X\le2t$.
Reuse exactly PE2's two cases. If $t\le B^{3/4}$ the last ratio is
at most four; otherwise $\Delta(A)=B-K(B)\ge(9/200)t$.
With the unchanged
$V_X^K=\int_{D_X}\Delta(x)/\sqrt{K(x)}dx$, the original
PT10/PG9 change of variables therefore gives

$$
\int_{t_0}^{t_m}s_{B(t)}
 \int_{D_X\cap[A(t),A_m]}t(w)k(w)dw\,dt
\le\frac{800}{9}\rho_XV_X^K+4L_X.
\tag{DR4}
$$

For the remaining gap baseline above $H$, disjointness, $s<t_m$
and $s_B\lambda(\max\{A,H\})\le1/\sqrt H$ give the uniform bound

$$
s_B\sum_{t\le s<t_m}s
 \int_{G_s\cap[H,\infty)}k(w)dw
\le\frac{t_m}{\sqrt H}.
$$

These payments involve neither a classified-gap coverage fraction nor
a count of gaps or future shells. Set $H_X=X(\log X)^2$ as in BL6.
Then $t_m\le(d/4)M_X\sqrt X$ pays this high-clock contribution by
$[d/(4\log X)]M_XL_X$.

### Keep the remaining signed exposure and exact credit together

Apply PE2, DR1--DR4 and the paid FH1 tail once. Reuse the existing
$\mathcal J_X-Z_X^{\rm right}(T_X)=o(M_XL_X)$ transfer. For each fixed
$0<\epsilon<a$, put $\widetilde\gamma_X=(800/9)\rho_X\to0$.
The resulting actual signed upper account is

$$
\boxed{
\begin{aligned}
\frac{Z_X^{\rm right}(T_X)}{M_XL_X}
\le{}&\frac{\mathfrak B_{X,H_X}+\mathfrak T_X}{M_XL_X}
 -(a-\epsilon-\widetilde\gamma_X)
 \frac{V_X^K}{M_XL_X}\\
&+\frac{d}{4\log X}+O_\epsilon(M_X^{-1})+o(1).
\end{aligned}}
\tag{DR5}
$$

This route branches at PE2, before the ordinary-center suprema and
capped occupation. Consequently DR5 contains no $c_X$ multiplier;
it does not replace $c_X$ by one or discard its credit correction in
PA8. The direct coefficient $\widetilde\gamma_XV_X^K/(M_XL_X)$ is
kept exactly; no bound on $V_X^K/(M_XL_X)$ is assumed.

The all-gap residual payment in DR1 does not bound the ordinary-center
occupation $\mathcal E_X^{\rm red}$. Those centers may cut a gap,
where the complete weighted cancellation is unavailable. PA8 and its
ordinary-center classified-residual account remain as separate estimates.

The generic pressure and Stieltjes identities also remain existing
results. In particular, for $\mathcal H(t)=V_X(t)+t\lambda(A(t))$,
PG1 and the [existing pressure-margin definition](../../docs/develop/theory/FIBONACCI_ATOMIC_RELATION_GENERATION.md#98-完整价格裕度的临界切片与严格自匹配归约)
give $\mathcal H(t)=\gamma-\mathfrak D(A(t))$. Expressing DR2 or
its unrestricted variant as an envelope variation therefore supplies
no new positive reserve or quantitative upper bound.

The unpaid requirement is a same-source strict joint upper estimate
for DR5's first two terms below JM4's existing $R_0-\delta$, or the
applicable JM7 $R_\eta-\delta$, for one fixed $\delta>0$ on a common
cofinal sequence of the original full windows. Neither the positive
low-clock baseline nor the signed full upper exterior has been paid
by DR1--DR5. The original signed upper comparison remains unproved. This application simplifies the
actual selected-source account without asserting a new arithmetic
supplier, an actual favorable sequence or kernel verification.


## Monotone source variation bounds the complete gap baseline

Keep PG1--PG3, PG9, PE2 and DR1--DR4 on the original full windows,
all maximizing ties and the same common cofinal source, including
$\Theta=1$. This is a `repo-derived` paper application of finite
Stieltjes integration by parts and the classical opposite-monotonicity
integral comparison. It gives a quantitative bound for the previously
retained gap baseline; it asserts no new generic inequality, literature
priority, arithmetic sign supplier or Lean/kernel result.

Write $B(t)=\mathcal B_X(t)$, $A(t)=B(t)+t$,
$s_B=\sqrt B\log B$, and set

$$
S(t)=\int_{t_0}^{t}s_{B(v)}\,dv,\qquad
S_m=S(t_m),\qquad
\mathsf L_X=\int_{t_0}^{t_m}\frac{t}{\sqrt{B(t)}}\,dt,
\qquad c_{\rm win}=\frac{2t_m}{t_m+t_0}\le\frac43.
$$

Here $\mathsf L_X$ is a continuous readout of the existing source lag;
it is not $L_X=t_m-t_0$ or the exact inventory credit $V_X^K$.
N2 and CQ1 already give a nondecreasing finite step function $B$.
Define the nonnegative complete gap baseline, before BL's clock split,

$$
\mathfrak B_X^{\rm all}
=\sum_{t_0\le s<t_m}
 sS(s)[\lambda(\alpha_s)-\lambda(\beta_s)].
\tag{BV1}
$$

DR2 gives $0\le\mathfrak B_{X,H}\le\mathfrak B_X^{\rm all}$
for every $H$. No actual gap, intermediate activation or higher layer
is removed by this comparison. A switch at $t_0$ has $S(t_0)=0$;
the original endpoint $A_m$ is the least-core terminal clock, with
no switch at $t_m$ charged to BV1.

### Use the same source price drops and retain both terminal debits

Put $g(t)=\lambda(A(t))$. On each open branch, $A'(t)=1$, so
$-g'(t)=k(A(t))$. At a switch $s$, its price drop is exactly
$\lambda(\alpha_s)-\lambda(\beta_s)$. Use right limits in the
Stieltjes measure at interior switches, retaining the terminal left
trace $g(t_m)=g(t_m-)=\lambda(A_m)$; the values at the finitely many
ties do not change any ordinary integral. Since $S$ is continuous, finite integration
by parts with $tS(t)$ gives

$$
\mathfrak B_X^{\rm all}
=\int_{t_0}^{t_m}[S(t)+ts_{B(t)}]\lambda(A(t))\,dt
-t_mS_m\lambda(A_m)
-\int_{t_0}^{t_m}tS(t)k(A(t))\,dt.
\tag{BV2}
$$

The source remains the same actual inventory and selector. BV2 is
finite Stieltjes accounting, rather than a new pressure identity.
The terminal term uses the unchanged $A_m$; no extra terminal tie or
favorable endpoint is chosen.

Monotonicity of $B$ and $B>1$ imply
$S(t)\le(t-t_0)s_{B(t)}$ and
$s_{B(t)}\lambda(A(t))\le B(t)^{-1/2}$.
Consequently the first integral in BV2 is at most
$\int_{t_0}^{t_m}(2t-t_0)/\sqrt{B(t)}\,dt$.
For the nonincreasing function $y(t)=B(t)^{-1/2}$, the existing
opposite-monotonicity integral comparison gives

$$
\int_{t_0}^{t_m}ty(t)\,dt
\le\frac{t_0+t_m}{2}\int_{t_0}^{t_m}y(t)\,dt.
$$

It follows, without any clock localization or bounded-credit premise,
that

$$
\boxed{
\mathfrak B_{X,H}
\le\mathfrak B_X^{\rm all}
\le c_{\rm win}\mathsf L_X
-t_mS_m\lambda(A_m)-\mathsf C_X,
\qquad
\mathsf C_X=\int_{t_0}^{t_m}tS(t)k(A(t))\,dt\ge0.}
\tag{BV3}
$$

The coefficient is at most $4/3$ because the original window has
$t_m\le2\ell_X\le2t_0$. Its arithmetic attainability or sharpness
on actual source windows is not asserted. The two debit terms are
independently nonnegative and explicitly retained.

### Consume the bound before splitting the high-clock baseline

Use PE2 and DR1--DR4 directly with BV1, before the auxiliary $H_X$
cut, and the unchanged paid FH1 remote tail. Every future complete-gap
residual vanishes by DR1, the future selected visits cost at most
$\widetilde\gamma_XV_X^K+4L_X$, and the interior $Q$ costs $O(L_X)$.
Thus the existing original-head transfer gives

$$
\frac{Z_X^{\rm right}(T_X)}{M_XL_X}
\le
\frac{c_{\rm win}\mathsf L_X+\mathfrak T_X
-t_mS_m\lambda(A_m)-\mathsf C_X}{M_XL_X}
-(a-\epsilon-\widetilde\gamma_X)
 \frac{V_X^K}{M_XL_X}
+O_\epsilon(M_X^{-1})+o(1),
\quad \widetilde\gamma_X=\frac{800}{9}\rho_X.
\tag{BV4}
$$

No high-clock part is dropped: the entire baseline was bounded at
once in BV3, so BV4 does not add BL6's separate high-clock allowance.
Keep the full original horizon, even when $\mathsf U_X$ is
superpolynomial. The terminal debit combines with DR3 exactly as

$$
\mathfrak T_X-t_mS_m\lambda(A_m)
=S_m\int_{A_m}^{\mathsf U_X}[E(w)-t_m]k(w)\,dw
-t_mS_m\lambda(\mathsf U_X).
\tag{BV5}
$$

Both the complete exterior and its finite terminal remainder remain.
No sign is imposed on the anchored exterior in BV5, and no boundedness
hypothesis is imposed on $\mathsf L_X/(M_XL_X)$. In particular,
$\mathsf L_X$ is not silently replaced by $V_X^K$.
The exact correction $\widetilde\gamma_XV_X^K/(M_XL_X)$ is retained.

BV3 bounds a retained cost by a known source readout and terminal
debits, while BV4--BV5 locate the remaining same-source arithmetic
comparison. To contradict the existing JM4 or applicable JM7 lower
margin, their complete normalized signed upper still has to lie below
$R_0-\delta$ or $R_\eta-\delta$ for a fixed $\delta>0$ on the same
common cofinal original-window sequence. This strict comparison remains unproved.

## An inventory lower count pays part of the lag without a clock ceiling

Keep BV1--BV5's original full windows, every maximizing tie and the same
common cofinal source, including $\Theta=1$. Reuse LO1 with
$b_0=9/100$ and $\vartheta=21/40$, and retain
$\rho_X=\sup_t t/B(t)\to0$. This is a `repo-derived` paper
application of the existing count and an elementary scalar optimization,
not a new prime theorem, generic inequality or Lean/kernel result.
No upper bound on $B$, $\mathsf L_X/(M_XL_X)$ or
$V_X^K/(M_XL_X)$ is imposed.

### Optimize the existing incomplete-block allowance before integrating

At the actual selected real clock, PG1 gives $A=B+t$, $K(A)=B$ and
$\Delta(A)=K(A)-K(K(A))=B-K(B)\ge0$. LO1 gives

$$
t-\frac{\Delta(A)}{b_0}
\le\min\{t,1+A^\vartheta\}.
$$

For positive $t,c$ and $\vartheta>1/2$, splitting at
$b=(t/c)^{1/\vartheta}$ gives the elementary identity

$$
\sup_{b>0}\frac{\min\{t,cb^\vartheta\}}{\sqrt b}
=c^{1/(2\vartheta)}t^{1-1/(2\vartheta)}.
$$

Use $A\le(1+\rho_X)B$ and
$\min\{t,1+u\}\le1+\min\{t,u\}$. Since
$1-1/(2\vartheta)=1/21$, the actual source therefore satisfies

$$
\frac{t-\Delta(A)/b_0}{\sqrt B}
\le\frac1{\sqrt B}+\sqrt{1+\rho_X}\,t^{1/21}.
\tag{LC1}
$$

Define the nonnegative explicit allowance

$$
\mathsf E_X^{\rm lag}
=\sqrt{1+\rho_X}\,\frac{21}{22}
 (t_m^{22/21}-t_0^{22/21})
+\int_{t_0}^{t_m}\frac{dt}{\sqrt{B(t)}}.
$$

The existing exact occupation identity for the visited set $D$ gives
$V_X^K=\int_{t_0}^{t_m}\Delta(A(t))/\sqrt{B(t)}\,dt$.
Integrating LC1 yields the ceiling-free, one-sided comparison

$$
\boxed{V_X^K\ge b_0
 (\mathsf L_X-\mathsf E_X^{\rm lag}).}
\tag{LC2}
$$

All higher and simultaneous layers remain in LO1's complete inventory.
The estimate applies to every selected branch; finite tie values do not
alter its occupation integrals. It neither identifies $V_X^K$ with
$\mathsf L_X$ nor supplies a two-sided asymptotic.

### Spend only the retained fraction of the same compensation

Fix $0<\epsilon<a$ and enlarge the common start until
$h_X=a-\epsilon-\widetilde\gamma_X>0$, with BV4's unchanged
$\widetilde\gamma_X=(800/9)\rho_X$. Keep BV5's whole anchored exterior

$$
\mathsf T_X^\circ
=S_m\int_{A_m}^{\mathsf U_X}[E(w)-t_m]k(w)\,dw
-t_mS_m\lambda(\mathsf U_X).
$$

Let $\mathcal R_X$ denote BV4--BV5's normalized upper expression
$(c_{\rm win}\mathsf L_X+\mathsf T_X^\circ-\mathsf C_X-h_XV_X^K)
/(M_XL_X)$, before its already retained $O_\epsilon(M_X^{-1})+o(1)$.
For every $z\in[0,1]$, spend the fraction $z$ of the same credit in
LC2, leaving the rest unchanged. This gives

$$
\boxed{
\mathcal R_X\le
\frac{(c_{\rm win}-zb_0h_X)\mathsf L_X
 +\mathsf T_X^\circ-\mathsf C_X-(1-z)h_XV_X^K}{M_XL_X}
+\frac{zb_0h_X\mathsf E_X^{\rm lag}}{M_XL_X}.}
\tag{LC3}
$$

Thus the paid lag coefficient is exactly $zb_0h_X$, with the displayed
error. The $\widetilde\gamma_X$ correction has not been discarded;
without a bounded normalized credit it cannot be replaced by zero.
No part of the exterior, terminal debit or remaining credit is omitted.

### The original scale determines when this allowance is negligible

The source floor, $t_m\le2\ell_X=(d/4)M_X\sqrt X$, and the uniform
$B_{\min,X}\to\infty$ give

$$
\boxed{
\frac{\mathsf E_X^{\rm lag}}{M_XL_X}
\ll X^{(40\eta-19)/42}(\log X)^{-20/21}
 +o(M_X^{-1}).}
\tag{LC4}
$$

Indeed the first integral is at most
$\sqrt{1+\rho_X}\,L_Xt_m^{1/21}$, while the second is at most
$L_X/\sqrt{B_{\min,X}}$. Substitute the original
$M_X=X^{1/2-\eta}\log X$ in $t_m^{1/21}/M_X$.
Consequently the LC3 payment has $o(1)$ normalized error whenever
$\eta\le19/40$, including equality and including $\Theta=1$.
LC1--LC4 themselves retain every original $\eta<1/2$; above $19/40$
the explicit allowance remains and is not declared negligible.

This pays a quantitative fraction of BV4's lag by its actual
second-iterate credit, without the global SI1 clock ceiling. The
remaining lag coefficient is still positive, and the anchored exterior
still has no supplied sign. The complete strict comparison below
$R_0-\delta$ or the applicable $R_\eta-\delta$ remains unproved. No literature-originality claim or
new generic formal declaration is made.

## Two sieve substitutions leave the finite prime test unpaid

Retain FH1--FH4's literal weight, complete common horizon, all original
full windows and every maximizing tie, including $\Theta=1$. The
following are applications of published sieve hypotheses to that same
weight. They neither reprove a sieve theorem nor establish FH4, a
bilinear bound or RH. Write $U=\mathsf U_X$, $W=\mathsf W_X$, and put

$$
b=\min_tB(t),\qquad C=\max_tB(t),\qquad
\Omega=\int_{t_0}^{t_m}B(t)^{-1/2}dt,\qquad
S=\int_{t_0}^{t_m}\sqrt{B(t)}\log B(t)dt.
$$

The extrema may be enlarged over the original endpoint ties. The source
already gives $b/\ell_X\to\infty$ and $\log C/\log U\to0$.
Use MR1's existing variation and MR2's unchanged reference on $[0,U]$:
$\operatorname{TV}(W)\le(1+a)\Omega$,
$0\le W\le\Omega$ and $\int_0^UW=\mathsf P_X$.
The constant extension down to zero retains the actual low-clock
plateau. Classical bounded-variation rectangle quadrature then has
error $O_a(\Omega)$ on every free divisor lattice and its interval
restrictions. This is the existing free-integer interface; it is not
an estimate for an arithmetic coefficient in the inner sum.

### The whole-horizon growth hypothesis fails

John Friedlander and Henryk Iwaniec, *Asymptotic sieve for primes*,
Annals of Mathematics 148 (1998), 1041--1065,
[arXiv:math/9811186v1](https://arxiv.org/pdf/math/9811186v1),
version 1 November 1998, Theorem 2 on PDF p.19, explicitly assumes
(1.4) on PDF p.1. With its notation replaced by $\mathcal A$, that
condition is

$$
\mathcal A(x)\gg\mathcal A(\sqrt x)(\log x)^2,
\qquad \mathcal A(y)=\sum_{n\le y}a_n.
$$

Consider the direct substitution $x=U$, $a_n=W(n)$ for $1\le n\le U$,
and zero otherwise. Including $n=1$ changes no von Mangoldt sum.
Quadrature and FH3's continuum reference give
$\mathcal A(U)=\mathsf P_X+O_a(\Omega)$. Moreover

$$
\frac{\mathsf P_X}{S}
\ge\log\frac{\log U}{\log C}-\frac1{\log U}\longrightarrow\infty,
\qquad
\frac{\Omega}{S}\le\frac1{b\log b}\longrightarrow0.
$$

Indeed the omitted term in the first inequality is
$(1-a)\int\sqrt B\,dt/S\ge0$. Eventually $C<\sqrt U$, so on
$[\sqrt U,U]$ the exact weight is $S[\lambda(r)-\lambda(U)]$.
Consequently

$$
\begin{aligned}
\mathcal A(U)-\mathcal A(\sqrt U)
&=S\left[\log2-\frac{1-U^{-1/2}}{\log U}\right]+O_a(\Omega),\\
\frac{\mathcal A(\sqrt U)}{\mathcal A(U)}&\longrightarrow1.
\end{aligned}
$$

Thus no uniform positive constant makes (1.4) hold along this
whole-horizon substitution. This rules out that direct application,
not all uses of the asymptotic sieve. Localizing the weight to separate
blocks can change the growth ratio; the theorem's distribution,
coefficient-size and bilinear hypotheses, its absolute $M_XL_X$ error
and any required uniformity over the moving family would still need
proof. Neither this source's analytic proof nor its other hypotheses
are certified here.

### The paid divisor level gives no positive linear lower main term

D. R. Heath-Brown, *Lectures on Sieves*,
[arXiv:math/0209360v1](https://arxiv.org/pdf/math/0209360v1),
version 25 September 2002, Corollary 5.1 on PDF p.36, records the
Rosser--Iwaniec dimension-one lower sieve. In its notation
$s=\log y/\log z$, and PDF p.27 defines $f(s)=0$ for $0<s\le2$.
The corollary retains both the sieve asymptotic error and the sum of
divisor remainders. The original Iwaniec theorem is cited through
these authored lectures, without a new proof or Lean verification.
Its pointwise sieve-weight inequalities extend to the nonnegative real
weights $W(n)$ by finite linearity. For $\omega(p)=1$, the classical
Mertens estimate
$\sum_{w\le p<z}(\log p)/p=\log(z/w)+O(1)$ supplies the stated
dimension-one density hypothesis.

For example, the existing free-lattice variation bound pays the level

$$
D=\left\lfloor\frac{M_X\sqrt b}{(\log U)^2}\right\rfloor,
\qquad
\sum_{d<D}|r_d|\ll_a D\Omega
\ll_a\frac{M_XL_X}{(\log U)^2}=o(M_XL_X)
$$

for the divisor remainders of $W$ restricted to any interval
$(R,2R]\cap[1,U]$. Its continuum main term is the integral of that
same restricted weight divided by $d$; the local density is $1/d$.
This only reuses the elementary free-integer payment. Since
$\log U=(\log X)^{O(1)}$ and

$$
\frac{\ell_X}{M_X^2}
=\frac d8\frac{X^\eta}{\log X}\longrightarrow\infty,
$$

one has $D\to\infty$ and $D/b\to0$ on the original fixed-parameter
source. Here $d$ in $\ell_X$ is the original source constant, distinct
from the divisor index in the preceding sum.

For $R\ge b$, take $y=D$ and $z=\sqrt{2R}+1$ in the lower sieve.
Every surviving integer in the restricted interval is prime. The
strict inequality $z>\sqrt{2R}$ matters because the source sieves by
$p<z$; equality could leave the endpoint square when $\sqrt{2R}$ is
prime. Nevertheless

$$
0<s=\frac{\log D}{\log z}<2,
\qquad f(s)=0
$$

at this paid level. Hence the corollary has no positive lower main
coefficient here. The weighted prime sum is not asserted to vanish,
and neither its sieve asymptotic error nor a composite-removal cost
at a smaller $z$ has been paid by this observation. For the exact
prime-log weight $W(n)\log n$, the interval-restricted variation is
$O_a(\Omega\log U)$. On each individual restricted block, the same $D$
therefore pays its divisor remainder by
$O_a(M_XL_X/\log U)=o(M_XL_X)$; $s$ and its zero lower main coefficient
are unchanged. No $o(M_XL_X)$ sum of these per-block allowances over the
full horizon is claimed. FP1--FP5's separate higher-prime-power payment
is unchanged. Stronger divisor information or a different arithmetic
argument is not excluded.

These two parameter correspondences locate missing hypotheses for
the actual FH test. They supply no replacement for the unchanged
same-source signed comparison, BV/LC account or strict margin. The
finite prime lower bound remains unproved; no literature
originality or kernel verification is claimed.
