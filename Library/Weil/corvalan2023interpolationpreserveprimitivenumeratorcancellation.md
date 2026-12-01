---
bibkey: corvalan2023interpolationpreserveprimitivenumeratorcancellation
authors: trureturing research synthesis
year: 2026
title: "Preserve primitive-numerator cancellation at the endpoint"
doi: null
url: https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Weil/corvalan2023interpolation.md#preserve-primitive-numerator-cancellation-at-the-endpoint
claim: "Repository applications beginning with preserve primitive-numerator cancellation at the endpoint. Each result uses the hypotheses stated in its section."
strata_touched: []
license: Apache-2.0
triage: anchor
---

# Research notes

The [source note](corvalan2023interpolation.md) carries the bibliography and statement of scope. The [earlier version](https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Weil/corvalan2023interpolation.md#preserve-primitive-numerator-cancellation-at-the-endpoint) records these sections in their original setting.

## Preserve primitive-numerator cancellation at the endpoint

Keep the complete coefficients and actual functional of (I91).
For an integer $m$ and $q\ge2$, set
$$
\mathcal S_q(m)=\{m/q\}-\frac{q-1}{2q},\qquad
\Pi_q(m)=-\frac1q\sum_{\substack{1\le r<q\\(r,q)=1}}
 \frac{e(mr/q)}{1-e(-r/q)},
$$
and put $\mathcal S_1=\Pi_1=0$. Grouping the already owned finite sawtooth
expansion by reduced denominator and applying classical Mobius
inversion gives
$$
q\mathcal S_q(m)=\sum_{d\mid q}d\Pi_d(m),\qquad
\Pi_q(m)=\frac1q\sum_{d\mid q}\mu(q/d)d\mathcal S_d(m),\qquad
|\Pi_q(m)|\le\frac{\sigma(q)}{2q}.
\tag{I96}
$$
Indeed $|\mathcal S_d(m)|\le(d-1)/(2d)\le1/2$ on the integer grid.
The first equality retains every reduced denominator of the original
$q$-periodic response; inversion is applied to this finite divisor
identity before taking an absolute value. This reuses standard
Fourier grouping and Mobius inversion in the current application.

The [existing finite positive-moment bound](../ArithSums/weingartner2010distribution.md#finite-bridge-and-precise-application)
gives $\sum_{q\le D}(q/\varphi(q))^2\le DW(2)$, with the fixed
finite Euler product $W(2)$ defined there. The same source already
supplies $\sigma(q)/q\le q/\varphi(q)$, hence
$$
\sum_{q\le D}\frac{\sigma(q)}{\varphi(q)}
\le\sum_{q\le D}\left(\frac q{\varphi(q)}\right)^2
\le DW(2).
$$
No additional average-order estimate is needed.
Since $T_{N,\le D}(m)=\sum_{2\le q\le D}b_{N,q}\Pi_q(m)$ with the
same full aliases as in (I18), its owned coefficient bound and (I96)
now give
$$
\begin{aligned}
\sup_{m\in\mathbb Z}|T_{N,\le D}(m)|
 &\le\frac1L\sum_{q\le D}\frac{\sigma(q)}{\varphi(q)}
 \le\frac{DW(2)}L,\\
|\mathscr J_N(T_{N,\le D})|
 &\ll\frac{\epsilon_N}{L^2}
 \left(\frac{h^2D^2}{N}+h^3D\right),\qquad 2\le D\le N.
\end{aligned}
\tag{I97}
$$
For the second row, the interior sum uses the unchanged interval-sum
and variation bounds in (I92)--(I93). Its endpoint uses the first row
of (I97) and the actual $e_{N,H}\ll h^3\epsilon_N$ from (I75).
Thus the endpoint's factor $\log(2D)$ in the earlier bound is removed
by retaining cancellation between primitive numerators of each $q$.

With $\kappa_\star$ from (I94), fix any $0\le\eta<1$ and set
$$
\widehat D_N=
\left\lfloor\frac{\sqrt N}{h}e^{\kappa_\star\Omega}L^\eta\right\rfloor,
\qquad T_{N,>\widehat D_N}=R_N-d_N-T_{N,\le\widehat D_N}.
$$
For sufficiently large $N$, $2\le\widehat D_N\le N$ and
$\widehat D_N\asymp N^{3/4}e^{(\kappa_\star-\lambda)\Omega}L^\eta$.
Substituting this cut in (I97) and using linearity yields
$$
\mathcal A_{N,H}
=\mathscr J_N(d_N+T_{N,>\widehat D_N})
+O\left(
 e^{-(c_\star-2\kappa_\star)\Omega}L^{2\eta-2}
 +e^{-(\Delta_\star-\kappa_\star)\Omega}L^{\eta-2}
\right).
\tag{I98}
$$
Both exponential factors are bounded by one, and both logarithmic
powers tend to zero for each fixed $\eta<1$. No uniform convergence
as $\eta\uparrow1$ is asserted. At $\eta=0$ the same cut as (I95)
has a smaller endpoint allowance; every fixed $\eta>0$ also pays a
larger complete frequency sector.

The retained aliases have $q>\widehat D_N$ and $j<N/\widehat D_N$.
Their actual signs, coprimality, endpoint and constant channel remain
coupled. The still required estimate is
$\mathscr J_N(d_N+T_{N,>\widehat D_N})=o(1)$. This is a refinement
of the project application of existing arithmetic inputs, with no
mathematical-priority claim or Lean certification. It supplies no
complete same-integer signed Robin bound or RH proof.

The uniform estimate (I97) also permits using its two allowances
directly, without restricting the logarithmic gain to a fixed power.
Define
$$
\mathfrak D_{\mathrm{int}}
 =\frac{\sqrt N}{h}\epsilon_N^{-1/2}L,\qquad
\mathfrak D_{\mathrm{end}}
 =h^{-3}\epsilon_N^{-1}L^2,\qquad
D_N^\circ=
\left\lfloor
\frac{\min(\mathfrak D_{\mathrm{int}},\mathfrak D_{\mathrm{end}})}{\log L}
\right\rfloor.
\tag{I99}
$$
The original parameter family has
$h\asymp N^{-1/4}e^{\lambda\Omega}$, hence both allowances are
$N^{3/4}e^{O(\Omega)}$ times a fixed logarithmic power. Since
$\Omega=o(L)$, eventually $2\le D_N^\circ\le N$. Equation (I97)
then reads
$$
\begin{aligned}
|\mathscr J_N(T_{N,\le D_N^\circ})|
 &\ll
 \left(\frac{D_N^\circ}{\mathfrak D_{\mathrm{int}}}\right)^2
 +\frac{D_N^\circ}{\mathfrak D_{\mathrm{end}}}
 \ll\frac1{(\log L)^2}+\frac1{\log L}=o(1),\\
\mathcal A_{N,H}
 &=\mathscr J_N(d_N+T_{N,>D_N^\circ})
   +O(1/\log L),\qquad
T_{N,>D_N^\circ}=R_N-d_N-T_{N,\le D_N^\circ}.
\end{aligned}
\tag{I100}
$$
In the fixed regime $\Delta_\star\ge c_\star/2$, the interior
allowance is eventually smaller and
$D_N^\circ\asymp(\sqrt N/h)e^{c_\star\Omega/2}L/\log L$.
In the fixed regime $\Delta_\star<c_\star/2$, the endpoint allowance
is eventually smaller and
$D_N^\circ\asymp(\sqrt N/h)e^{\Delta_\star\Omega}L^2/\log L$.
These comparisons follow from
$\mathfrak D_{\mathrm{end}}/\mathfrak D_{\mathrm{int}}
\asymp e^{(\Delta_\star-c_\star/2)\Omega}L$;
the equality case belongs to the first regime.
Thus $D_N^\circ/\widehat D_N\to\infty$ for each fixed
$0\le\eta<1$ in (I98). This deduction uses the uniform finite-$D$
estimate (I97), rather than substituting a varying $\eta$ into its
fixed-parameter consequence (I98).

This is an optimization of the two existing error allowances,
with no additional cancellation theorem or mathematical-priority
claim. The original aliases, endpoint and constant are retained.
The still missing estimate is
$\mathscr J_N(d_N+T_{N,>D_N^\circ})=o(1)$; the larger paid sector
does not settle that estimate, the signed Robin bound or RH.

## Pay a complete top band of reduced denominators

Reuse the all-start classical short-interval Mobius estimate in the
[existing source contract](../Analytic/shortuniformity2026robininterfaces.md#a-stronger-error-on-longer-mobius-intervals).
Use its same fixed $\theta_0=7/12+\eta$ from (I48), with
$c_\star\le c_{\theta_0}$ as allowed by the original common-constant
choice in (I54)--(I59). Keep that $c_\star$, $\lambda$ and $H$ fixed.
No new Mobius distribution theorem is assumed or proved here.

For any fixed $C>0$, let the integer $W$ satisfy
$N^{3/4}e^{-C\Omega}\le W\le N^{3/4}e^{C\Omega}$, and put
$T_{\mathrm{top},W}=\sum_{N-W<q\le N}b_{N,q}\Pi_q$.
This band eventually has $q>N/2$, so its complete coefficients (I19)
have exactly the alias $j=1$. Apply the already owned inversion (I96)
and write $q=td$. Squarefreeness gives the exact finite identity
$$
T_{\mathrm{top},W}(m)
=\frac1L\sum_{t\le N}\frac{\mu(t)^2}{t}
 \sum_{\substack{(N-W)/t<d\le N/t\\(d,t)=1}}
 \mu(d)\log\frac N{td}\,\mathcal S_d(m).
\tag{I101}
$$
Indeed, on squarefree $q$, $\mu(q)\mu(q/d)=\mu(d)$;
$\mu(t)^2$, $\mu(d)$ and $(d,t)=1$ retain precisely those terms.
This is not a replacement of the original signs by absolute values.

Set $K=\lceil\epsilon_N^{-2}\rceil$ and
$U=\lceil\epsilon_N^{-4}\rceil$. For $t\le K$ put
$x=(N-W)/t$, $y=W/t$, and let $\mathcal S(t)$ be the positive
integers whose prime factors all divide $t$. The standard finite
Euler-factor convolution is
$$
\mu(n)\mathbf1_{(n,t)=1}
=\sum_{\substack{s\mid n\\s\in\mathcal S(t)}}\mu(n/s).
$$
For $s\le U$, the interval start $x/s=N\exp(O_C(\Omega))$ and
its full length $y/s=N^{3/4}\exp(O_C(\Omega))$. Moreover
$\Omega(x/s)=\Omega(N)+O_C(\Omega^2/L)=\Omega(N)+o(1)$.
Apply the same $\theta_0$ supplier to prefixes of admissible length;
shorter prefixes use the trivial bound. The fixed power surplus
$3/4-\theta_0>0$ absorbs the latter in $y\epsilon_N/s$.
Thus each such prefix is $O_C(y\epsilon_N/s)$, with the unchanged
exponential constant.

The tail $s>U$ must also be retained. Set
$P_t=\prod_{p\mid t}(1-p^{-1/2})^{-1}$. Ordering the distinct prime
factors and using $p_i\ge i+1$ gives
$P_t\le\exp(O(\sqrt{\log(2t)}))=\exp(O(\sqrt\Omega))$ for $t\le K$.
The convergent positive Euler product implies
$$
\sum_{\substack{s>U\\s\in\mathcal S(t)}}s^{-1}
\le U^{-1/2}P_t,\qquad
\#\{s\le N:s\in\mathcal S(t)\}\le\sqrt N P_t.
$$
An interval contains at most $y/s+1$ integers. Its total tail is
therefore at most $yU^{-1/2}P_t+\sqrt N P_t=O_C(y\epsilon_N)$.
Summing the small-$s$ bounds with
$\sum_{s\in\mathcal S(t)}s^{-1}=t/\varphi(t)$ yields
$$
\sup_{0\le u\le y}
\left|\sum_{\substack{x<d\le x+u\\(d,t)=1}}\mu(d)\right|
\ll_C\frac t{\varphi(t)}\frac Wt\epsilon_N,
\qquad t\le K.
\tag{I102}
$$
This uses the mother theorem on all those starts; the three scalar
bounds for $A,B,\delta_{N,H}$ alone would not imply (I102).

For integer $N\le m\le2N$, the actual weight on $[x,x+y]$ is
$$
w_{t,m}(z)=\log\frac N{tz}
\left(\frac{m+1/2}{z}-\lfloor m/z\rfloor-\frac12\right).
$$
At integer $z=d$ this equals the weight in (I101). Since
$tW/N=o(1)$ for $t\le K$, there are only $O(1)$ floor jumps, each
of size $O(W/N)$. On smooth pieces
$|w_{t,m}'|\ll t/N+Wt^2/N^2$. Consequently
$$
\|w_{t,m}\|_\infty+\operatorname{Var}_{[x,x+y]}w_{t,m}\ll_C W/N.
\tag{I103}
$$
The values at the actual integer thresholds are included. Abel
summation with (I102) controls the $t\le K$ terms in (I101) by
$O_C(W^2\epsilon_N/(NL))$, because the already owned first moment
$\sum_{t\le X}t/\varphi(t)\ll X$ gives
$\sum_t(t/\varphi(t))/t^2<\infty$ by dyadic summation.
For $t>K$, use $|\mathcal S_d(m)|\le1/2$ on the integer grid:
$$
\frac W{NL}\sum_{K<t\le N}\frac1t\left(\frac Wt+1\right)
\ll\frac{W^2}{NLK}+\frac WN
\ll_C\frac{W^2\epsilon_N}{NL}.
$$
Here $K^{-1}\le\epsilon_N^2$ and $W\epsilon_N\gg L$.
Thus the complete primitive band, including every coprime numerator,
satisfies
$$
\max_{N\le m\le2N}|T_{\mathrm{top},W}(m)|
\ll_C\frac{W^2\epsilon_N}{NL},\qquad
|\mathscr J_N(T_{\mathrm{top},W})|
\ll_C\frac{h^2W^2\epsilon_N^2}{NL^2}.
\tag{I104}
$$
For the second bound use the actual coefficients in (I91):
$\sum_{m=N}^{2N}|k_{N,m}|+|e_{N,H}|\ll h^2\epsilon_N$.
The term $e_{N,H}T_{\mathrm{top},W}(2N)$ is included.

Take
$$
W_N^\circ=\left\lfloor
\frac{\sqrt N}{h\epsilon_N}\frac L{\log L}\right\rfloor,
\qquad
\mathcal R_N^\circ
=d_N+\sum_{D_N^\circ<q\le N-W_N^\circ}b_{N,q}\Pi_q.
\tag{I105}
$$
This width remains in the stated $N^{3/4}\exp(O(\Omega))$ family.
Both $D_N^\circ$ and $W_N^\circ$ are $o(N)$, so the two deleted
bands are disjoint eventually. Equations (I100) and (I104) give
$$
|\mathscr J_N(T_{\mathrm{top},W_N^\circ})|
\ll(\log L)^{-2},\qquad
\mathcal A_{N,H}=\mathscr J_N(\mathcal R_N^\circ)+O(1/\log L).
\tag{I106}
$$
The width satisfies
$W_N^\circ/H\asymp e^{\Delta_\star\Omega}L/\log L\to\infty$.
A direct absolute-value estimate for the top band loses the extra
$\epsilon_N$ in its pointwise bound, giving at this width an
allowance $O(\epsilon_N^{-1}/(\log L)^2)$ that does not vanish.
The coprime-prefix estimate is the quantitative gain used here.

This is an application of existing short-interval and finite-moment
inputs to a reduced-denominator band, distinct from the original-index
band (I49). It makes no new-supplier, priority or Lean-certification
claim. Every remaining coefficient still uses the original cutoff
$N$ and its full alias list; $\mathcal R_N^\circ$ is not a residual
reweighted at $N-W_N^\circ$. The constant and endpoint are retained.
To control the full functional by this cutoff argument, one still needs
$\mathscr J_N(\mathcal R_N^\circ)=o(1)$ on the same integers.

The [Bettin--Chandee applicability note](bettin2018trilinear.md)
records the direct alias-split boundary and excludes the withdrawn
stronger Kloosterman-fraction claim from the available suppliers.

## A narrower numerator list for the interior linear functional

The numerator cut (I28)--(I30) controls the weighted residual norm.
Here use instead the bounded variation of the actual linear weight
in (I91)--(I93). This is a direct application of the same geometric
sum, sine and finite-moment inputs; it is not a new exponential-sum
estimate. Keep $D_N^\circ,W_N^\circ,\mathcal R_N^\circ$ from
(I99)--(I106), with every original coefficient and alias.

Define the finite transform of the interior weight by
$$
\mathscr F_N(\theta)=\sum_{m=N}^{2N}k_{N,m}e(m\theta).
$$
The geometric sum and the already supplied bound on
$\|k_N\|_\infty+\operatorname{Var}k_N$ give, by discrete Abel summation,
$$
|\mathscr F_N(\theta)|
\ll\frac{h^2\epsilon_N}{N\|\theta\|},
\qquad \theta\notin\mathbb Z.
\tag{I107}
$$
This uses the actual closed integer interval and both its boundary
values. It does not include the separate $e_{N,H}f(2N)$ term.

Write $r^*=\min(r,q-r)$. For any integer $s\ge1$, consider only
$D_N^\circ<q\le N-W_N^\circ$ and $r^*>s$. Using (I107),
$|1-e(-r/q)|\ge4r^*/q$ and the already owned first positive moment,
their complete contribution to the interior part of $\mathscr J_N$
is bounded by
$$
\begin{aligned}
\frac1L\sum_q\sum_{\substack{1\le r<q\\(r,q)=1\\r^*>s}}
\left|\frac{b_{N,q}\mathscr F_N(r/q)}{q(1-e(-r/q))}\right|
&\ll\frac{h^2\epsilon_N}{NL}
 \sum_{q\le N}q|b_{N,q}|\sum_{r^*>s}\frac1{(r^*)^2}\\
&\ll\frac{Nh^2\epsilon_N}{L^2s}.
\end{aligned}
\tag{I108}
$$
At most two numerators have any given $r^*$, so the inner tail is
$O(1/s)$. The other factor follows from
$\sum_{q\le N}q|b_{N,q}|\ll N^2/L$, exactly the finite-moment input
of (I92). Coprimality is relaxed only in the positive allowance;
the retained sum still has its actual coprime numerators.

Choose the integer cutoff
$$
s_N^\circ=\left\lceil
 \frac{Nh^2\epsilon_N\log L}{L^2}\right\rceil.
\tag{I109}
$$
Its argument tends to infinity, and
$$
s_N^\circ\asymp
 N^{1/2}e^{-\Delta_\star\Omega}\frac{\log L}{L^2},
\qquad s_N^\circ=o(D_N^\circ).
$$
The allowance in (I108) is $O(1/\log L)$, matching the paid error
in (I106).

The remaining finite scalar is
$$
\begin{aligned}
\mathcal C_N^\circ={}&d_N\mathscr F_N(0)\\
&-\sum_{D_N^\circ<q\le N-W_N^\circ}
 \ \sum_{\substack{1\le r<q\\(r,q)=1\\r^*\le s_N^\circ}}
 \frac{b_{N,q}\mathscr F_N(r/q)}{q(1-e(-r/q))}\\
&+e_{N,H}\mathcal R_N^\circ(2N),\\
\mathcal A_{N,H}={}&\frac{\mathcal C_N^\circ}{L}
 +O(1/\log L).
\end{aligned}
\tag{I110}
$$
The last line follows from (I106) and (I108). The interior sum has at
most $2Ns_N^\circ$ frequency entries, of order at most
$N^{3/2}e^{-\Delta_\star\Omega}\log L/L^2$. This is a bound on
that list, not on the cost of computing its coefficients or on the
complete endpoint. Conjugate pairing makes $\mathcal C_N^\circ$ real.

The endpoint remains the full $e_{N,H}\mathcal R_N^\circ(2N)$,
including its constant and every retained numerator. No high-numerator
endpoint deletion is paid by (I107)--(I108). In particular this is a
reduction of a linear functional, not replacement of the response by
one frequency-truncated function at every evaluation port.

The still missing estimate is $\mathcal C_N^\circ=o(L)$ for every
sufficiently large original integer $N$ in the fixed family. The paid
error makes this equivalent to $\mathcal A_{N,H}=o(1)$ within this
reduction; neither estimate is established here. The comparison
shrinks the internal list relative to (I30) at $m\asymp N$, where
that norm cut retains numerators up to $N/L^b$, $0<b<2$. It supplies
no new cancellation theorem, complete signed Robin bound, RH proof,
mathematical-priority claim or Lean certification.

## An angular cut that also pays the actual endpoint

Retain the same original $N,H,A,B,e_{N,H}$ and coefficients. The
following application strengthens the frequency reduction using
integer sample locations, the primitive inversion (I96), geometric
summation and the classical divisor bound. It also controls the
actual endpoint; it does not estimate the remaining signed sum.

For $V\ge2$, let $\Pi^{\rm far}_{q,V}$ denote the original primitive
Fourier sum $\Pi_q$ restricted to $\|r/q\|\ge1/V$, and put
$\Pi^{\rm near}_{q,V}=\Pi_q-\Pi^{\rm far}_{q,V}$. Define its
nonprimitive counterpart
$$
S_{d,V}(m)=-\frac1d
 \sum_{\substack{1\le r<d\\\|r/d\|\ge1/V}}
 \frac{e(mr/d)}{1-e(-r/d)},\qquad S_{1,V}=0.
$$
The cutoff depends only on the frequency value and is unchanged by
reduction. Therefore the same finite grouping and inversion as in
(I96) give, for any $\mathcal I\subseteq\{2,\ldots,N\}$,
$$
\begin{aligned}
\Pi^{\rm far}_{q,V}(m)
 &=\sum_{d\mid q}\frac{\mu(q/d)}{q/d}S_{d,V}(m),\\
T_{\mathcal I,V}(m)
 :=\sum_{q\in\mathcal I}b_{N,q}\Pi^{\rm far}_{q,V}(m)
 &=\sum_{d\le N}\gamma_{\mathcal I,N}(d)S_{d,V}(m),\\
\gamma_{\mathcal I,N}(d)
 &=\sum_{\substack{t\le N/d\\dt\in\mathcal I}}
 \frac{\mu(t)}t b_{N,dt}.
\end{aligned}
\tag{I111}
$$
Every $b_{N,dt}$ here keeps all of its original aliases. By
$dt/\varphi(dt)\le[d/\varphi(d)][t/\varphi(t)]$, the supplied
coefficient bound and first moment imply, uniformly in $\mathcal I$,
$$
|\gamma_{\mathcal I,N}(d)|
\ll\frac d{\varphi(d)}\frac{1+\log(N/d)}L
\ll\frac d{\varphi(d)}\le\tau(d).
\tag{I112}
$$
The harmonic weighted first moment follows by partial summation;
$\tau$ is the ordinary divisor-count function. These are positive
bounds on the exact regrouping, not replacement coefficients.

A discrete primitive for the truncated nonprimitive response is
$$
\begin{aligned}
P_{d,V}(m)&=\frac1{4d}
 \sum_{\substack{1\le r<d\\\|r/d\|\ge1/V}}
 \frac{e(mr/d)}{\sin^2(\pi r/d)},\qquad P_{1,V}=0,\\
P_{\mathcal I,V}(m)&=\sum_{d\le N}
 \gamma_{\mathcal I,N}(d)P_{d,V}(m),\\
P_{\mathcal I,V}(m+1)-P_{\mathcal I,V}(m)
 &=T_{\mathcal I,V}(m).
\end{aligned}
\tag{I113}
$$
Indeed $(e(x)-1)/(4\sin^2(\pi x))=-1/(1-e(-x))$ term by term.

For integer $m$ and $d\nmid m$, put
$j_d(m)=\min_{k\in\mathbb Z}|m-kd|$. It is a positive integer,
at most $d/2$. On the central numerator interval the supremum plus
total variation of the two coefficients in $S_{d,V}$ and $P_{d,V}$
is respectively $O(V/d)$ and $O(V^2/d)$. Abel summation in $r$,
using the geometric-sum bound $O(d/j_d(m))$, gives
$$
\begin{aligned}
|S_{d,V}(m)|&\ll V/j_d(m),&
|P_{d,V}(m)|&\ll V^2/j_d(m)&& (d\nmid m),\\
|S_{d,V}(m)|&\le1/2,&
|P_{d,V}(m)|&\ll V&& (d\mid m).
\end{aligned}
\tag{I114}
$$
For the second row the cutoff is symmetric under $r\mapsto d-r$,
and $[1-e(-x)]^{-1}+[1-e(x)]^{-1}=1$, which gives the first bound
also for a self-paired numerator. The sine bound gives the other:
$d\sum_{r\ge\max(1,\lceil d/V\rceil)}r^{-2}\ll V$. Thus exact
resonances are included without division by a zero distance.

Write $\tau_3(n)=\sum_{d\mid n}\tau(d)\le\tau(n)^2$. Directly
reuse the arbitrary-integer divisor bound in
[Nicolas's existing source note](../ArithSums/nicolas1971repartition.md#objective-and-arbitrary-integer-decomposition),
printed p.117, equations (6)--(8): for each fixed $0<\nu<1$, its
fixed maximizing reference gives $\tau(n)\ll_\nu n^\nu$.
No new divisor theorem is needed. If $j_d(m)=j>0$, then $d$ divides
$m-j$ or $m+j$. Hence (I112)--(I114) give
$$
\begin{aligned}
|T_{\mathcal I,V}(m)|
 &\ll\tau_3(m)+V\sum_{1\le j\le N/2}
  \frac{\tau_3(m-j)+\tau_3(m+j)}j,\\
|P_{\mathcal I,V}(m)|
 &\ll V\tau_3(m)+V^2\sum_{1\le j\le N/2}
  \frac{\tau_3(m-j)+\tau_3(m+j)}j,\\
\sup_{N\le m\le2N+1}|T_{\mathcal I,V}(m)|&\ll_\eta N^\eta V,\\
\sup_{N\le m\le2N+1}|P_{\mathcal I,V}(m)|&\ll_\eta N^\eta V^2
 \qquad(\eta>0\text{ fixed}).
\end{aligned}
\tag{I115}
$$
These suprema are over integers. All divisor arguments are positive
and at most $3N$. To obtain the final two lines, choose $\nu$
sufficiently small in the cited bound and absorb the harmonic
logarithm into the remaining fixed $N^\eta$ allowance. The constants
are independent of $V$ and $\mathcal I$.

Apply the exact discrete integration-by-parts identity
$$
\begin{aligned}
\sum_{m=N}^{2N}k_{N,m}T_{\mathcal I,V}(m)
={}&k_{N,2N}P_{\mathcal I,V}(2N+1)
 -k_{N,N}P_{\mathcal I,V}(N)\\
&-\sum_{m=N+1}^{2N}(k_{N,m}-k_{N,m-1})P_{\mathcal I,V}(m).
\end{aligned}
$$
The original weight variation and $|e_{N,H}|\ll h^3\epsilon_N$
therefore pay both terms of the unchanged functional:
$$
|\mathscr J_N(T_{\mathcal I,V})|
\ll_\eta\frac{N^\eta\epsilon_N}{L}
 \left(\frac{h^2V^2}{N}+h^3V\right).
\tag{I116}
$$
In particular the second allowance explicitly bounds
$|e_{N,H}T_{\mathcal I,V}(2N)|/L$. The exact $2N+1$ primitive
sample in integration by parts was included in (I115).

For any fixed $0<\kappa<1/4$, set
$$
\begin{aligned}
V_N&=\lfloor N^{3/4-\kappa}\rfloor,\\
\mathcal R_{N,\kappa}^\sharp(m)
 &=d_N+\sum_{D_N^\circ<q\le N-W_N^\circ}
  b_{N,q}\Pi^{\rm near}_{q,V_N}(m).
\end{aligned}
$$
Take $\eta=\kappa/4$ in (I116). Its two allowances are
$N^{\eta-2\kappa}e^{-\Delta_\star\Omega}/L$ and
$N^{\eta-\kappa}e^{(3\lambda-c_\star)\Omega}/L$.
Since $\Omega=o(\log N)$, (I106) and (I116) imply
$$
\begin{aligned}
|\mathscr J_N(T_{\mathcal I,V_N})|&\ll_\kappa N^{-\kappa/2},\\
\mathcal A_{N,H}
 &=\mathscr J_N(\mathcal R_{N,\kappa}^\sharp)
  +O(1/\log L)+O_\kappa(N^{-\kappa/2}),\\
\#\{\text{retained middle frequency entries}\}
 &\ll N^2/V_N+N\ll N^{5/4+\kappa}.
\end{aligned}
\tag{I117}
$$
In the first line use the retained denominator set for
$\mathcal I$. No condition $3\lambda<c_\star$ is added: a positive
subpower exponential in the second allowance is paid by the fixed
$N^{-\kappa}$ margin. Every retained numerator satisfies
$r^*<q/V_N\ll N^{1/4+\kappa}$.

Unlike the interior-only cut (I110), this reduction uses the same
truncated response at every original evaluation, including the
actual endpoint. The endpoint change is paid in (I116), rather than
assumed harmless. The count concerns frequency entries only, not
coefficient computation or overall arithmetic cost. The constant
$d_N$ and all original aliases remain. In particular $q>N/2$ still
has its actual $j=1$ alias, and $r=1,q-1$ remain in that sector.
There is no newly created second long averaging variable.

This is a repository application of existing finite Fourier,
integer-divisor and weight-variation inputs, not a new Möbius
cancellation theorem or a claim of mathematical priority. The
argument needs fixed $\kappa>0$ and supplies no uniform
$\kappa=0$ or varying-$\kappa$ endpoint. It has not been Lean
compiled. To close this reduction one still needs
$\mathscr J_N(\mathcal R_{N,\kappa}^\sharp)=o(1)$ on the original integers.
The strict Robin inequality for every integer above 5040 follows
independently from the [frozen classical RH theorem](../Zeros/alpoge2026riemann.md#classical-rh-and-robins-inequality).

## A fixed Mertens input sufficient for the original functional

Keep the original family (I59), its actual band, all coefficients and the
complete functional (I91). Suppose, as an additional input, that a fixed
$1/2\le b<5/8$ satisfies $\zeta(s)\ne0$ for $\Re s>b$.
Choose $b<\beta<5/8$. Reuse (I60) for both errors
$M(x)\ll_\beta x^\beta$ and $\psi(x)-x\ll_\beta x^\beta$;
no new zero-free or Mertens theorem is used.

On $Q\le t\le N$, the actual prefix $M(t)-M(Q)$ is
$O_\beta(N^\beta)$. The supremum plus variation of the weights
$\log(N/t)$, $\log(N/t)/t$ and
$\log(N/t)(1/t-1/N)$ is respectively $O(h)$, $O(h/N)$ and
$O(h^2/N)$. Here $H/N\asymp h=(H-1/2)/N$, so the original
half-integer convention and the strict lower cutoff do not change.
Abel summation, with those same prefixes, gives
$$
\begin{aligned}
|A|+|B|/N&\ll_\beta hN^{\beta-1},\\
|\delta_{N,H}|+|e_{N,H}|&\ll_\beta h^2N^{\beta-1}.
\end{aligned}
\tag{I118}
$$
For the second line use the exact endpoint identity (I75), including
$B/[2N(2N+1)]$, and $Nh\gg1$. This is a conditional estimate for
the actual endpoint, not its deletion.

The residual estimate already derived after (I60) is uniform on the
whole original integer grid, including $m=2N$:
$\sup|R_N(m)|\ll_\beta N^\beta/L$. Moreover the original weights
satisfy $\sum_{m=N}^{2N}|k_{N,m}|\ll |A|+|B|/N$.
Apply these facts and (I118) directly to (I91), retaining its endpoint:
$$
\begin{aligned}
|\mathcal A_{N,H}|=|\mathscr J_N(R_N)|
&\ll_\beta \frac{hN^{2\beta-1}}{L^2}\\
&\ll_\beta \frac{N^{2\beta-5/4}e^{\lambda\Omega}}{L^2}
=o(1).
\end{aligned}
\tag{I119}
$$
The last step uses fixed $\beta<5/8$ and $\Omega=o(\log N)$.
It applies to every sufficiently large original $N$ under the added
input, with the same actual $A,B$ and endpoint.

A global bound $M(x)\ll x^\vartheta$ for one fixed
$1/2\le\vartheta<5/8$ is also sufficient, with exponent slack.
Indeed the classical partial-summation formula for $1/\zeta$ is
holomorphic on $\Re s>\vartheta$ under that bound and agrees with
$1/\zeta$ on $\Re s>1$. Its continuation excludes zeros on the
former half-plane. Choose $\vartheta<\beta<5/8$ and reuse (I60).
The residual bound at the identical exponent $\vartheta$ is not being
deduced from bandwise Abel summation alone: (I33) also contains the
prime error. The slack supplies that error through the existing
analytic interface.

For example, the [existing local fourth-moment source application](../Analytic/verjovsky2026mobiussmoothing.md#a-fixed-local-fourth-moment-input-for-the-original-robin-functional)
identifies a sufficient input $\mathcal M_{4,c}(N)\ll N^\nu$ for
fixed $c>0$ and $0\le\nu<1/32$. That deterministic estimate is
not established here. The recorded boundaries near $7/8$ in the
OpenAI and Liu sources do not meet the $5/8$ hypothesis. This is a
conditional parameter application of existing theorems, not a new RH
criterion, an unconditional bound for (I117)'s retained near sector,
a mathematical-priority claim or Lean certification. Taking $b=1/2$
in (I119) is justified by classical RH. Deriving the same decay
from the fourth-moment criterion still requires its deterministic input.


## A sharper fixed fourth-moment input for the same functional

The [classical polynomial-evaluation application](../Analytic/verjovsky2026mobiussmoothing.md#classical-polynomial-evaluation-sharpens-the-fixed-moment-input)
gives a stronger interface than the first-derivative moment estimate
used above. Keep the original family (I59), the actual functional
(I91), and one fixed $c>0$. Assume, as an additional deterministic
input, that
$\mathcal M_{4,c}(N)\ll N^\nu$ for every sufficiently large integer
$N$, with one fixed $0\le\nu<1/8$. The source's same local arc and
Möbius coefficients are retained.

The cited application supplies
$$
|M(N)|\ll_c\sqrt{\log(2N)}
\left(\sqrt N\,\mathcal M_{4,c}(N)+1\right).
$$
Consequently, with $\theta=1/2+\nu$, for every fixed $\delta>0$,
$$
M(x)\ll_{c,\nu,\delta}x^{\theta+\delta}.
\tag{I120}
$$
The implied constants also retain the assumed moment-bound constant.
To use the required prime error, take any $\Re s>\theta$, choose
$0<\delta<\Re s-\theta$, and apply the already used
partial-summation continuation of $1/\zeta$ with (I120). This excludes
zeros throughout $\Re s>\theta$. Choose a fixed
$\theta<\beta<5/8$ and reuse (I60) for both $M(x)$ and
$\psi(x)-x$ at exponent $\beta$; there is no same-exponent
prime-error assertion obtained from bandwise Abel summation alone.

Apply (I118)--(I119) with this $\beta$. For every fixed $\eta>0$,
choose $\beta-\theta$ sufficiently small and absorb the original
$e^{\lambda\Omega}$ and logarithmic factors into the remaining
$N^\eta$ allowance. The result is
$$
|\mathcal A_{N,H}|=|\mathscr J_N(R_N)|
\ll_{c,\nu,\eta}N^{2\nu-1/4+\eta}.
\tag{I121}
$$
All original fixed parameters may also enter the constant. Taking
$0<\eta<1/4-2\nu$ gives $o(1)$ on every sufficiently large original
integer $N$. This reuses the complete functional, including
$e_{N,H}=B/(2N+1)-A/2$ and $m=2N$, with the same strict lower band
cutoff and half-integer convention. It supplies no uniform
$\nu=1/8$ endpoint or estimate for a moment hypothesis given only
on a subsequence.

Using the exact correlation identity in the same source application,
another sufficient input is
$\mathfrak C_{4,c}(N)\ll N^{5/2-\xi}$ for a fixed $0<\xi\le1/2$.
It gives $\nu=1/8-\xi/4$ and hence
$|\mathscr J_N(R_N)|\ll_\eta N^{-\xi/2+\eta}$, with decay when
$0<\eta<\xi/2$. This weakens the previously recorded
$N^{17/8-\xi}$ sufficient correlation input; it does not prove either
bound or replace the signed fourfold sum by a diagonal.

The new parameter range is a repository application of classical
polynomial evaluation, Taylor approximation and the already owned
analytic interfaces, without a mathematical-priority claim or Lean
certification. Applying this parameter range directly to the signed
functional still requires the stated deterministic moment or correlation bound.


## A single actual endpoint already obstructs a uniform response supplier

Keep (I59), the complete mean $d_N$ from (I17), and the cutoffs
of (I105) and (I117). The following is a repository-derived analytic
application, without a mathematical-priority claim or Lean certification.
Its finite-height input is the already cited Platt--Trudgian theorem;
no zero computation is repeated.

For $q>N/2$, the original alias sum has exactly $j=1$, so
$b_{N,q}=\mu(q)\log(N/q)/L$. Define only the first pair of its actual
harmonics, together with the unchanged original mean:
$$
\begin{aligned}
P_q^{(1)}(m)
 &=-\frac1q\left[\frac{e(m/q)}{1-e(-1/q)}
                  +\frac{e(-m/q)}{1-e(1/q)}\right],\\
R_N^{(1)}(m)
 &=d_N+\sum_{N/2<q\le N-W_N^\circ}
       \frac{\mu(q)\log(N/q)}L P_q^{(1)}(m).
\end{aligned}
\tag{I122}
$$
Eventually $D_N^\circ<N/2<N-W_N^\circ$ and $V_N<N/2$.
Both numerators $1,q-1$ therefore remain in (I117)'s near sector.
This selects actual terms of that response; it does not replace the
Möbius coefficients or assert that separately bounding this selection
is necessary to bound their signed total.

For any fixed $1/2\le\alpha<1$, the additional hypothesis
$$
L|R_N^{(1)}(2N)|\ll_\eta N^{\alpha+\eta}
\quad\text{for every fixed }\eta>0
\text{ and every sufficiently large original integer }N
\tag{I123}
$$
implies $\zeta(s)\ne0$ on $\Re s>\alpha$. In particular its
$\alpha=1/2$ case implies RH. The estimate (I123) remains unproved.

### Transferring the original endpoint without deleting its top cutoff

Pairing the two Fourier terms gives exactly
$$
P_q^{(1)}(m)=-\frac1q\left[\cos(2\pi m/q)
                     +\cot(\pi/q)\sin(2\pi m/q)\right].
$$
Since $q^{-1}\cot(\pi/q)=\pi^{-1}+O(q^{-2})$, at $m=2N$
this is $-\pi^{-1}\sin(4\pi N/q)+O(N^{-1})$ for $q>N/2$.
The accumulated error after multiplying $R_N^{(1)}$ by $L$ is $O(1)$.
For real $y>1$, put
$$
\begin{aligned}
F(y)={}&\log y
 +\frac12\sum_{n\le y}\mu(n)\log(y/n)(1-1/n)\\
 &-\frac1\pi\sum_{y/2<n\le y}
          \mu(n)\log(y/n)\sin(4\pi y/n).
\end{aligned}
\tag{I124}
$$
Its first two terms at $y=N$ are exactly $Ld_N$.
If $W=W_N^\circ$ and $w=N-q<W$, then
$\log(N/q)\le2w/N$ and
$|\sin(4\pi N/q)|=|\sin(4\pi w/q)|\le8\pi w/N$ eventually.
Both vanish at the actual top endpoint. Hence
$$
LR_N^{(1)}(2N)
 =F(N)+O(1+W^3/N^2),\qquad W^3/N^2=N^{1/4+o(1)}.
\tag{I125}
$$
This pays the original top cutoff using absolute values and requires
no extra condition $3\lambda<c_\star$. For $N\le y<N+1$, the common
terms in the first sum change by $O(N^{-1})$ each. The derivative of
each common summand in the second sum is
$$
\frac1y\sin(4\pi y/n)
 +\frac{4\pi}{n}\log(y/n)\cos(4\pi y/n)=O(N^{-1})
 \quad(n\asymp N).
$$
Only a bounded number of bounded terms enter or leave at its moving
limits. Thus $F(y)-F(N)=O(1)$. Together with (I123)--(I125), this
gives $F(y)\ll_\eta y^{\alpha+\eta}$ for every fixed $\eta>0$.

### A Mellin kernel with no high-height cancellation

Consequently $\widehat F(s)=\int_1^\infty F(y)y^{-s-1}\,dy$ is
holomorphic on $\Re s>\alpha$. Initially for $\Re s>1$, absolute
convergence and the classical Möbius Dirichlet series give
$$
\begin{aligned}
\widehat F(s)&=\frac1{s^2}-\frac1{2s^2\zeta(s+1)}
                         +\frac{K(s)}{\zeta(s)},\\
K(s)&=\frac1{2s^2}
 -\frac1\pi\int_1^2\log v\sin(4\pi v)v^{-s-1}\,dv.
\end{aligned}
\tag{I126}
$$
The term $1/(2s^2)$ in $K$ comes from the original mean and must
remain. Since $1/\zeta(s+1)$ is holomorphic on this larger half-plane,
the identity theorem continues the holomorphic identity
$$
(s-1)\zeta(s)\left[\widehat F(s)-\frac1{s^2}
                         +\frac1{2s^2\zeta(s+1)}\right]
 =(s-1)K(s)
\tag{I127}
$$
to $\Re s>\alpha$. A zero $\rho$ there, of any multiplicity
$m_\rho$, would force $\operatorname{ord}_\rho K\ge m_\rho$.
Neither zero simplicity nor a reciprocal-derivative moment is used.

Here the necessary cancellation can be ruled out at every high height:
$$
|K(s)|\ge |s|^{-2}
\qquad(1/2\le\Re s\le1,\ |\Im s|\ge2^{16}).
\tag{I128}
$$
To prove this quantitative bound, set $a=\log2$ and
$f(u)=u\sin(4\pi e^u)$. Then
$f(0)=f(a)=f'(0)=0$ and $f'(a)=8\pi a$.
Three integrations by parts in (I126) give
$$
\begin{aligned}
K(s)&=\frac{1/2+8a\,2^{-s}}{s^2}
                         -\frac{\mathcal B(s)}{\pi s^3},\\
\mathcal B(s)&=f''(0)-f''(a)2^{-s}
                      +\int_0^af'''(u)e^{-su}\,du.
\end{aligned}
$$
For $z=4\pi e^u$ the derivatives are
$$
\begin{aligned}
f''(u)&=(u+2)z\cos z-uz^2\sin z,\\
f'''(u)&=(u+3)z\cos z-(3u+3)z^2\sin z-uz^3\cos z.
\end{aligned}
$$
Using $0\le u\le a<1$, $z<32$ and $3<\pi<4$ yields
$|f''(0)|<32$, $|f''(a)|<96$ and
$\int_0^a|f'''(u)|\,du<4\cdot32+6\cdot32^2+32^3$.
Thus $|\mathcal B(s)|<39168<2^{16}$ for $\Re s\ge0$.
On $1/2\le\Re s\le1$,
$|1/2+8a2^{-s}|\ge4\log2-1/2>3/2$.
For $|s|\ge2^{16}$ the remainder in $s^2K(s)$ is less than
$1/\pi<1/3$, proving (I128).

For the remaining finite heights, directly reuse
[Platt--Trudgian, Theorem 1, printed p.2](https://arxiv.org/abs/2004.09765v1),
as already recorded in the
[finite-height source application](../Analytic/polak2026finiterobinca.md#finite-height-residual-bounds-at-the-actual-critical-clock).
Its verified height $3000175332800$ exceeds $2^{16}$.
Conjugation covers negative heights, and the classical absence of real
zeros in $(0,1)$ covers height zero. Thus there are no low-height zeros
with real part greater than $\alpha\ge1/2$; this does not assert
low-height nonvanishing of $K$. Every higher possible zero contradicts
(I127)--(I128). The standard zero-free region $\Re s\ge1$ completes
the stated half-plane conclusion. At $\alpha=1/2$, functional-equation
symmetry gives RH.

### The method boundary concerns the response supplier, not signed cancellation

The original coefficient budget in (I91) gives only
$$
|\mathscr J_N(f)|\ll\frac{h^2\epsilon_N}{L}\|f\|_\infty,
\qquad h^2\epsilon_N\asymp N^{-1/2}e^{-\Delta_\star\Omega},
$$
where the supremum is over the original integer grid $N\le m\le2N$.
A sufficient response bound through this budget alone would be
$$
\|R_N^{(1)}\|_\infty
 =o\!\left(L\sqrt N\,e^{\Delta_\star\Omega}\right).
\tag{I129}
$$
Since $L^2e^{\Delta_\star\Omega}=N^{o(1)}$, (I129) already implies
(I123) at $\alpha=1/2$, hence RH. The obstruction is specific to
one actual endpoint and a specified actual harmonic pair plus mean;
unlike the compact kernel discussion around (I68), its high-height
nonvanishing is quantitative.

This does not show that $\mathscr J_N(R_N^{(1)})=o(1)$ or
$\mathscr J_N(R_{N,\kappa}^\sharp)=o(1)$ implies RH. Their actual
signed weights can use joint relations or inter-sector cancellation
without supplying (I129). In particular the total endpoint coefficient
is $(k_{N,2N}+e_{N,H})/L=O(h^3\epsilon_N/L)$, which is smaller
than the budget used above; paying that contribution does not require
a square-root bound on the response itself. Nor does this invalidate
(I118)--(I119), which also improve the band coefficients under their
additional hypothesis. No new bound for the signed functional,
complete Robin inequality or RH follows from this method obstruction.


## An absolute contour estimate cannot relax the fixed half-plane threshold

Keep the original family (I59), its exact coupled kernel (I65), and the
additional fixed zero-free-half-plane premise of (I60):
$1/2\le b<1$ and no zero of $\zeta$ in $\Re s>b$.
Choose any fixed $b<\sigma,\tau<1$. There is a fixed compact real
interval $I$ of positive length such that, for every sufficiently large
original integer $N$, the finite absolute majorant satisfies
$$
\begin{aligned}
\mathfrak B_N(\sigma,\tau;I)
 &:={1\over L^2}\int_{1/(4h)}^{1/(2h)}\int_I
 \left|\frac{N^{\sigma+\tau-1+i(t+y)}
  \mathcal K_N(\sigma+it,\tau+iy)}
 {\zeta(\sigma+it)\zeta(\tau+iy)}\right|\,dy\,dt\\
 &\gg_{b,\sigma,\tau}{hN^{\sigma+\tau-1}\over L^2}.
\end{aligned}
\tag{I130}
$$
The interval and lower-bound constant depend only on fixed parameters.
This measures the cost of taking absolute values inside the two contour
integrals. It gives no lower bound on the signed functional. The
application below reuses (I60), (I64), (I70) and the already owned
expansion of $H_q$ at zero; no new classical mean-value theorem,
mathematical-priority claim or Lean certification is asserted.

### A nonzero part of the exact kernel survives at height comparable to 1/h

Use $\Phi$ from (I67). The integral defining $H_q$ is holomorphic on
$\Re v>0$. The expansion after (I88), uniform for $1\le q\le2$
by (I70), gives
$$
\Phi(v)={\log2-3/4\over2v^2}+O(1)\qquad(v\longrightarrow0).
\tag{I131}
$$
Here $\log2<3/4$, for example by the strict trapezoidal upper bound
for the convex function $1/x$ on $[1,2]$. Thus $\Phi$ is not
identically zero. The identity theorem implies that it cannot vanish
on the entire line $\tau+i\mathbb R$. Choose $I$ about a nonzero point
so that $|\Phi(\tau+iy)|$ is bounded below on $I$. The actual
$|1/\zeta(\tau+iy)|$ also has a positive minimum there: the segment
is compact, zero-free, and avoids the pole at one.

Put $G(z)=\int_0^1r e^{-izr}\,dr$. For $u=\sigma+it$ with
$1/4\le ht\le1/2$, substitute $x=1-hr$ into the original $W_a$.
Uniformly on this growing-height rectangle,
$-\log(1-hr)=hr+O(h^2)$,
$(1-hr)^{\sigma-1}=1+O_\sigma(h)$ and
$e^{it\log(1-hr)}=e^{-ihtr}(1+O(h))$. Consequently
$$
\begin{aligned}
W_a(u)&=h^2G(ht)+O_\sigma(h^3),\\
W_a(u-1)-W_a(u)
 &=\int_a^1x^{u-2}(1-x)\log(1/x)\,dx=O_\sigma(h^3).
\end{aligned}
$$
The second estimate holds for every real $t$. Reuse the fixed-compact
relations from (I64)--(I67),
$p_N(v)=O(1)$ and $p_N(v)-Nq_N(v)=\Phi(v)+O(1/N)$, to obtain
$$
\begin{aligned}
\mathcal K_N(u,v)
 &=W_a(u)[p_N(v)-Nq_N(v)]
    +[W_a(u-1)-W_a(u)]p_N(v)\\
 &=h^2G(ht)\Phi(v)+O(h^3+h^2/N).
\end{aligned}
\tag{I132}
$$
This calculation is uniform for $v=\tau+iy$, $y\in I$.
It does not extend the compact-$u$ error term of (I67) to this height.
Since $\Re G(z)\ge\cos(1/2)/2>0$ on $1/4\le z\le1/2$,
(I132) gives $|\mathcal K_N(u,v)|\gg h^2$ throughout the rectangle
for all sufficiently large $N$. Both original endpoint contributions
remain in $p_N,q_N$.

### Actual reciprocal-zeta mass supplies the full width of the rectangle

The reciprocal growth bound in (I60), with exponent allowance $1/2$,
is uniform for $\sigma\le\Re s\le2$ at large heights. The reciprocal
is holomorphic on $\Re s>b$, with a removable zero at the pole of
$\zeta$. Cauchy's theorem between the lines $\sigma$ and $2$ gives
$$
\int_T^{2T}{dt\over\zeta(\sigma+it)}
 =\int_T^{2T}{dt\over\zeta(2+it)}+O_{b,\sigma}(T^{1/2})
 =T+O_{b,\sigma}(T^{1/2}).
\tag{I133}
$$
For the final equality directly apply the absolutely convergent
Möbius Dirichlet series underlying (I62). Its $n=1$ term contributes
$T$; the remaining integral is at most
$2\sum_{n\ge2}n^{-2}/\log n<\infty$ in modulus. Thus
$\int_T^{2T}|1/\zeta(\sigma+it)|\,dt\ge T/2$ eventually.
Take $T=1/(4h)$. Combine this actual mass, the fixed-$v$ reciprocal
minimum and (I132). Since the modulus of the outer $N$-power is
$N^{\sigma+\tau-1}$, this proves (I130) for each sufficiently large
original integer, without an average over $N$ or zero-residue assumptions.

### The paid two-scale smoothing preserves the obstruction

The same lower bound holds with the complete smoothed kernel
$\widetilde{\mathcal K}_N$ of (I89) in place of $\mathcal K_N$:
$$
\widetilde{\mathfrak B}_N(\sigma,\tau;I)
 \gg_{b,\sigma,\tau}{hN^{\sigma+\tau-1}\over L^2}.
\tag{I134}
$$
Use exactly the already paid scales $\eta=H^{-1}$ and
$\nu=N^{-1/2}$. Their bump multipliers satisfy
$|F_\ell(s)-1|\le e^{\ell|s|}-1$ by positivity and unit mass of
$\phi$. On this rectangle $\eta|u|=O(\eta/h)\to0$,
$\eta|u-1|\to0$, and $\nu|v|\to0$, since
$\eta/h=1/(Hh)\asymp N/H^2\to0$. Hence all three multipliers in
(I89) tend uniformly to one here. The fixed-compact bounds also give
$Nq_N(v)=O(1)$, so its exact formula and (I132) imply
$\widetilde{\mathcal K}_N(u,v)-\mathcal K_N(u,v)=o(h^2)$
uniformly. The same positive lower bound therefore survives.
This uses the original smoothing scales and retains its actual scalar
and endpoint accounting; it introduces no new contour-shift claim.

### The limitation concerns taking absolute values on fixed lines

At the original bandwidth, the lower-bound scale is
$$
{hN^{\sigma+\tau-1}\over L^2}
 \asymp{N^{\sigma+\tau-5/4}e^{\lambda\Omega}\over L^2}.
\tag{I135}
$$
For $\sigma+\tau\ge5/4$ this tends to infinity, including equality,
because $\lambda>0$ and $\Omega/\log L\to\infty$. If $b\ge5/8$,
every pair of fixed lines $b<\sigma,\tau<1$ has this problem;
unequal fixed lines do not remove it. On equal lines the displayed
power is the same as the allowance in (I119).

Thus improving only an absolute bound for the growing-height coupled
kernel cannot relax that fixed-line threshold, even after the already
paid smoothing. An improved bound needs information beyond this absolute
majorant, such as signed oscillation in $N^{i(t+y)}$ or cancellation
with other parts of the exact functional. No necessity of $b<5/8$ for
the signed functional is proved,
and no conclusion about estimates on $N$-dependent lines is asserted.
This absolute-majorant argument leaves the joint upper bound for the
original sources open.


### One same-source product remains under a fixed half-plane below 3/4

Retain the original family (I59), the exact functional (I91), and all
its integer-grid observations. Suppose, as an additional premise, that
$1/2\le b<3/4$ and $\zeta$ has no zeros in $\Re s>b$. Fix
$b<\beta<3/4$. The Abel argument in (I118) uses $\beta<1$ for its
coefficient estimates; the restriction $\beta<5/8$ enters only at
the final vanishing of (I119). Apply that same argument and the residual
estimate after (I60), without a new Mertens or prime-error theorem:
$$
|B|\ll_\beta hN^\beta,\qquad
|\delta_{N,H}|\ll_\beta h^2N^{\beta-1},\qquad
\max_{N\le m\le2N}|LR_N(m)|\ll_\beta N^\beta.
$$

Write $S_N(m)=LR_N(m)$ and, for $N\le m<2N$, put
$$
u_{N,m}=\frac{m+\tfrac12-\tfrac32N}{m(m+1)},\qquad
p_{N,m}=\frac{m+\tfrac12}{m(m+1)},\qquad
\mathscr T_N(f)=\sum_{m=N}^{2N-1}u_{N,m}f(m).
$$
The identity
$A=B/N+\delta_{N,H}$ in the original coefficients gives exactly
$$
\begin{aligned}
L^2\mathscr J_N(R_N)
={}&\frac BN\mathscr T_N(S_N)
 +\delta_{N,H}\sum_{m=N}^{2N-1}p_{N,m}S_N(m)\\
&+(k_{N,2N}+e_{N,H})S_N(2N).
\end{aligned}
\tag{I136}
$$
This is the full response, including its actual mean and every Fourier
alias. The endpoint is retained in its combined original coefficient.
Since $\sum_{m=N}^{2N-1}p_{N,m}\ll1$, and the exact coefficients of (I91) and (I75) give
$|k_{N,2N}+e_{N,H}|\ll|\delta_{N,H}|+|B|/N^2$, the last two
terms divided by $L^2$ have total bound
$$
\begin{aligned}
\left|\mathscr J_N(R_N)-\frac B{NL^2}\mathscr T_N(S_N)\right|
 &\ll_\beta\frac{h^2N^{2\beta-1}+hN^{2\beta-2}}{L^2}\\
 &\ll_\beta
 \frac{N^{2\beta-3/2}e^{2\lambda\Omega}
       +N^{2\beta-9/4}e^{\lambda\Omega}}{L^2}=o(1).
\end{aligned}
\tag{I137}
$$
Both fixed negative powers absorb their exponential-log factors when $\beta<3/4$.

Consequently, under this additional fixed-half-plane premise, the
original all-integer target $\mathscr J_N(R_N)=o(1)$ is equivalent to
$B\mathscr T_N(S_N)=o(NL^2)$ for those same integers and the specified
bandwidth. The coefficients and response in this product cannot be
chosen or optimized independently. This pays the secondary and endpoint
contributions over a wider range than (I119), but proves no new bound for
the remaining signed product and does not improve its $5/8$ sufficient
threshold. It is an application of the owned analytic estimates, not a
new cancellation theorem or a Lean-certified statement.


## A zero-density contour for the actual band coefficient

Keep the original integers, bandwidth and endpoint conventions of
(I59), (I62), (I83) and (I136). Suppose additionally that
$1/2\le b<\beta<3/4$ and $\zeta$ has no zeros in $\Re s>b$.
This section reuses the local disk argument already transported to
ordinary $\zeta$ in (I60), Inoue's owned good heights, and the published
Ingham estimate recorded in
[the finite Robin source note](../Analytic/polak2026finiterobinca.md#reuse-the-published-ingham-estimate-at-its-tabulated-endpoint).
The additional result is their application to the actual coefficient
$B$ and the complete same-integer functional, not a new disk theorem,
zero-density estimate, zero-free half-plane or mathematical-priority
claim. No Lean certification is asserted.

Write
$$
Z(\sigma,U)=\#\{\rho:\zeta(\rho)=0,\ \Re\rho\ge\sigma,
                         \ 0<\Im\rho\le U\},\qquad
\mathfrak d(\sigma)=\frac{3(1-\sigma)}{2-\sigma},
$$
counting multiplicities. Chourasiya--Simonič,
[arXiv:2507.15184v2](https://arxiv.org/html/2507.15184v2),
Corollary 1 and Table 1, cover $1/2\le\sigma\le1$ by closed
subintervals and imply, uniformly on the fixed substrip used here,
$Z(\sigma,U)\ll U^{\mathfrak d(\sigma)}\log^3(2U)$.
Their stated lower height is $3\cdot10^{12}$; the bounded lower
heights are included by increasing the implicit constant. This is
the published input, reused without reproof.

For every fixed $\xi>0$, the band coefficient satisfies
$$
|B|\ll_{b,\beta,\xi}
 N^\xi\bigl(hN^{1/2}+h^{2-\mathfrak d(\beta)}N^\beta\bigr)+1.
\tag{I138}
$$
The proof keeps the complete high-frequency decay of the actual
weight and charges the rightward contour excursions to zeros.

### The local reciprocal input and the original smoothing

Use exactly $\eta=H^{-1}$, $a=1-h$ and the multiplier of (I83),
(I86). Those formulas already give
$B=\widetilde B+O(1)$ and
$\widetilde B=(2\pi i)^{-1}\int_{(2)}
N^sW_a(s)F_\eta(s)/\zeta(s)\,ds$.
On a fixed real strip,
$$
|W_a(\sigma+it)|\ll h\min\{h,(1+|t|)^{-1}\}.
$$
Indeed, with $\ell=\log(1/a)\asymp h$, its exact expression is
$\int_0^\ell x e^{-\sigma x}e^{-itx}\,dx$.
The direct integral bounds it by $O(h^2)$; one integration by parts
bounds it by $O(h/|t|)$ because both the terminal value and total
variation of $xe^{-\sigma x}$ are $O(h)$.

Take the already supplied good height
$T\in[N^4,N^4+N^{4/3}]$ and write $Y=\log T$.
Choose a fixed sufficiently small $d>0$ with
$b+3d<\beta$, $1/2+3d<\beta$ and $d<10^{-3}$.
The local form of the disk argument used in (I60) supplies
$|1/\zeta(\sigma+it)|\ll_{d,\epsilon}(3+|t|)^\epsilon$
whenever $\sigma\ge1/2+2d$, $\sigma\le\beta$ and the rectangle
$\Re z>\sigma-d$, $|\Im z-t|\le Y$ is zero free, for $Y>2$.
Here is the parameter correspondence needed for that reuse.
In its cited `lem:logarithmic-control` disk proof, put
$a_0=\sigma-d$ and $e_0=d/8$.
The outer radius $2-a_0-2e_0=2-\sigma+3d/4$ about $2+it$
lies inside this rectangle; the control radius
$2-a_0-6e_0=2-\sigma+d/4$ contains the point $\sigma+it$.
Use the ordinary regularized function
$(s-1)\zeta(s)/(s+1)$, its classical polynomial strip growth and
bounded Euler logarithm, exactly as in (I60).
The printed Hecke/Dedekind statement is not being quoted as literally
an ordinary-$\zeta$ theorem. Only its already documented ordinary disk
argument is used, and that argument needs nonvanishing on the disk,
not a global zero-free half-plane with boundary $\sigma-d$.

### Count every excursion, including its horizontal joins

Put $g_d(x)=1/2+d\lceil(x-1/2)/d\rceil$. At
$4Y\le|t|\le T$, define
$$
c_T(t)=\max\left\{\frac12+2d,\quad
 g_d(\Re\rho)+2d:
 \Re\rho>\frac12,\ |\Im\rho-t|\le2Y\right\}.
\tag{I139}
$$
Ignore an empty zero set in the maximum. The fixed-half-plane
hypothesis implies $1/2+2d\le c_T(t)\le b+3d<\beta$.
Use the vertical pieces at $\Re s=c_T(t)$, joining their jumps
horizontally. For $|t|\le4Y$ use $\Re s=\beta$, with horizontal
connectors at $t=\pm4Y$; call the resulting contour $\Gamma$.
Every nontrivial zero inside the truncated rectangle lies strictly
to its left, so the shift from $\Re s=2$ crosses no poles of
$1/\zeta$. Its zero at one causes no residue.

The required local rectangle is zero free at every high-height
vertical piece. At a jump, zeros within distance $Y$ of that height
are present on both sides of the jump; the entering or leaving zeros
are at distance $2Y$. Thus the rectangle is zero free even at the
smaller real endpoint, and hence along the entire horizontal join.
The same reasoning applies to each connector from $c_T(\pm4Y)$
to $\beta$. Their reciprocal bound is local; these connectors need
not lie in $\Re s>b$. The low-height $\beta$ line instead uses the
global reciprocal bound already established in (I60).
Consequently $|1/\zeta(s)|\le N^{o_d(1)}$ on $\Gamma$.
The low-height line and its two connectors contribute
$\ll h^2N^\beta N^{o_d(1)}$.

Let $\Gamma^{\rm hi}$ contain only the high vertical pieces and their
jump joins, excluding the low-height line and both transition
connectors just paid. In a dyadic block
$U\le|t|\le2U$, $U\ge4Y$, separate the
baseline pieces, whose real parts are at most $1/2+4d$.
Their length is $O_d(U\log T)$, including horizontal joins:
the vertical length is $O(U)$ and there are $O(U\log U)$ possible
zero-window endpoints. For any remaining real strip
$\sigma\le\Re s<\sigma+d$, its total contour length satisfies
$$
\operatorname{length}(\Gamma^{\rm hi}_{\sigma,U})
 \ll_d Y Z(\sigma-3d,4U).
\tag{I140}
$$
For vertical pieces, a zero forcing the maximum into that strip
has $\Re\rho\ge\sigma-3d$, and each such zero influences at most
$4Y$ of vertical length. Each horizontal jump occurs at an endpoint
of a zero's influence interval. A zero responsible for raising or
lowering the maximum across the strip also has
$\Re\rho\ge\sigma-3d$; each zero supplies at most two such
endpoints and at most length $d$ in the strip per endpoint.
Positive and negative zeros are handled together by conjugation.
Since $U\ge4Y$, all responsible heights have absolute value below
$4U$. These charges prove (I140) for the complete contour pieces.

Use $|F_\eta|\ll1$ on this strip. The density bound, (I140), and
$\mathfrak d(\sigma-3d)=\mathfrak d(\sigma)+O(d)$ give the
following block bound, for a finite real mesh $\mathcal G_d$:
$$
\begin{aligned}
\int_{\Gamma^{\rm hi}\cap\{U\le|\Im s|\le2U\}}
 \left|\frac{N^sW_a(s)F_\eta(s)}{\zeta(s)}\right|\,|ds|
\ll_d{}&N^{O(d)+o_d(1)}h\min\{h,U^{-1}\}\\
 &\cdot\left(N^{1/2}U+
       \sum_{\sigma\in\mathcal G_d}
                   N^\sigma U^{\mathfrak d(\sigma)}\right).
\end{aligned}
\tag{I141}
$$
Here the nonbaseline mesh has $\sigma>1/2+3d$ and
$\sigma\le\beta$; the real-width cost $N^d$ and logarithms
are included in the displayed loss. With $U\le T\asymp N^4$,
the density-exponent displacement also costs only $N^{O(d)}$.

For the baseline, dyadic summation gives
$\sum_{U\le T}h\min(h,U^{-1})U\ll h\log T$.
For each fixed $\sigma>1/2$, $0<\mathfrak d(\sigma)<1$, and
splitting at $U=h^{-1}$ gives
$\sum_{U\le T}h\min(h,U^{-1})U^{\mathfrak d(\sigma)}
\ll_\sigma h^{2-\mathfrak d(\sigma)}$.
The original bandwidth has
$\log(1/h)/\log N=1/4+o(1)$. Moreover,
$$
\frac{d}{d\sigma}\log\bigl(N^\sigma h^{-\mathfrak d(\sigma)}\bigr)
 =\log N-\frac{3\log(1/h)}{(2-\sigma)^2}>0
 \qquad(1/2\le\sigma\le\beta<3/4)
$$
for all sufficiently large $N$.
Thus every nonbaseline term is bounded by the one at $\beta$.
The low-height allowance $h^2N^\beta N^{o_d(1)}$ is absorbed too.

The top and bottom edges use the owned good-height reciprocal bound
and the original multiplier's decay. For fixed $K=20$ they cost
$\ll_\epsilon N^2(h/T)T^\epsilon(T/H)^{-20}$.
The tails on the original line cost
$\ll N^2h(T/H)^{-20}$, since $1/\zeta(2+it)$ is bounded.
Both are $O(N^{-10})$ at the specified $T$ and $H$.
Choose $d$ small enough in terms of $b,\beta,\xi$, then take $N$
large enough to absorb all remaining logarithms and $N^{o_d(1)}$
into $N^\xi$. Finally (I83) restores the original integer-band
coefficient at cost $O(1)$. This proves (I138) for every sufficiently
large original integer, without an average over cutoffs.

### Apply the coefficient gain to the complete original functional

The existing (I136)--(I137) decomposition and
$|\mathscr T_N(S_N)|\ll_\beta N^\beta$ give
$$
\begin{aligned}
|\mathscr J_N(R_N)|\ll_{b,\beta,\xi}{}&
 \frac{N^\xi}{L^2}
 \left(hN^{\beta-1/2}
       +h^{2-\mathfrak d(\beta)}N^{2\beta-1}\right)\\
 &+\frac{h^2N^{2\beta-1}+hN^{2\beta-2}+N^{\beta-1}}{L^2}.
\end{aligned}
\tag{I142}
$$
The final $N^{\beta-1}/L^2$ is the cost of restoring the unsmoothed
$B$, acting on the actual response. The secondary coefficient and
the combined original endpoint retain their paid (I137) allowance.
The response, its mean and every alias remain unchanged.

Compared with (I119), the controlling term has gained
$h^{1-\mathfrak d(\beta)}=N^{-\gamma(\beta)+o(1)}$, where
$\gamma(\beta)=(2\beta-1)/(4(2-\beta))$.
The strict condition
$\gamma(\beta)>2\beta-5/4$ is equivalent, in the present range, to
$$
\beta<\beta_{\rm c}:=\frac{19-\sqrt{73}}{16}
 =0.653499765\ldots.
\tag{I143}
$$
Thus the additional zero-free-half-plane premise with $b<\beta_{\rm c}$
is sufficient for the complete same-integer target
$\mathscr J_N(R_N)=o(1)$, improving this application's previous
$5/8$ sufficient boundary. A convenient fixed value is $\beta=13/20$:
$\mathfrak d(\beta)=7/9$, and the controlling scale is
$$
\frac{h^{11/9}N^{3/10}}{L^2}
 \asymp\frac{N^{-1/180}e^{11\lambda\Omega/9}}{L^2}.
\tag{I144}
$$
Since $\Omega=o(\log N)$, under $b<13/20$ this gives
$|\mathscr J_N(R_N)|\ll_{b,\xi}N^{-1/180+\xi}$ for every fixed
$\xi>0$. The other powers at this checkpoint are
$-1/10$, $-1/5$, $-19/20$ and $-7/20$, all strictly smaller.

The gain comes from the length of the rightward excursions on a
variable contour, not from a smaller fixed-line double absolute
majorant. It therefore does not contradict (I130)--(I135).
It does not provide the zero-free-half-plane premise required here,
a new unconditional Robin bound, or a proof of RH. For larger $b$
the complete original signed estimate remains unresolved.
