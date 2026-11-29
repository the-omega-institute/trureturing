---
bibkey: romik2021orthogonalpointwiseerrorsexplicitgrowing
authors: trureturing research synthesis
year: 2026
title: "Pointwise errors and an explicit growing soft-edge window"
doi: null
url: https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Analytic/romik2021orthogonal.md#pointwise-errors-and-an-explicit-growing-soft-edge-window
claim: "Repository applications beginning with pointwise errors and an explicit growing soft-edge window. Each result uses the hypotheses stated in its section."
strata_touched: []
license: Apache-2.0
triage: anchor
---

# Research notes

The [source note](../Analytic/romik2021orthogonal.md) carries the bibliography and statement of scope. The [earlier version](https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Analytic/romik2021orthogonal.md#pointwise-errors-and-an-explicit-growing-soft-edge-window) records these sections in their original setting.

## Pointwise errors and an explicit growing soft-edge window

Reuse the exact finite fold and original canceled contour formulas
(LC78)–(LC85). Retain $\varepsilon=n^{-1/3}$ and the exact
$\rho_n,y_n,\gamma_n,x_n,c_{n,y},J_{n,d}$, with the same $f_n$
for $d=-1,0,1$. The classical Airy representations, real-axis
asymptotic envelopes and Wronskian are reused from
[DLMF 9.5](https://dlmf.nist.gov/9.5),
[DLMF 9.7](https://dlmf.nist.gov/9.7) and
[DLMF (9.2.7)](https://dlmf.nist.gov/9.2.E7).
This source-specific application has no Lean or originality certification.

For any fixed $c_0>0$, put $M_n=c_0(\log n)^{2/3}$ and
$|x|=|x_n(y)|\le M_n$. The exact parameter displacement is
$\delta=-x\varepsilon^2/(\rho_n\gamma_n)$, so the original
exterior-circle and connecting-arc gaps persist uniformly on
this parameter set. Increase the starting degree so that
$1\le\gamma_n\le2$ and $3\le\rho_n\le5$.

On the finite upper Airy rays, use $\theta=\gamma_n\varepsilon t$,
$r=|t|\le T_n=\eta/(\gamma_n\varepsilon)$ and
$q_x(t)=i(t^3/3+xt)$. The original source's fixed analytic norms give

$$
nP_{n,y}(\theta)=q_x(t)+R_{n,x}(t),\qquad
|R_{n,x}(t)|\le C_P\varepsilon(r^4+|x|r^2). \tag{LC88}
$$

Choose one fixed $\eta\le1$ with $C_P\eta\le1/12$, and require
$C_P\varepsilon M_n\le1/12$. Then
$|R_{n,x}(t)|\le r^3/6+1/12$. Both rays have
$\operatorname{Im}t=r/2$. Write

$$
U=1+|x|,\qquad v=(-x)_+,\qquad
\zeta=\frac23(x_+)^{3/2}. \tag{LC89}
$$

The direction of the linear term is retained:

$$
e^{\Re q_x(t)+|R_{n,x}(t)|}
\le e^{1/12}\exp(-r^3/6+vr/2). \tag{LC90}
$$

For the finitely many moment orders needed by the two errors, set

$$
W_k(v)=\int_0^\infty r^k e^{-r^3/6+vr/2}\,dr.
$$

The maximum of $-r^3/6+vr/2$ is $v^{3/2}/3$. Split at
$r=2\sqrt{1+v}$; below this point use the maximum, and above it
use $v\le r^2/4$, which leaves an integrable $e^{-r^3/24}$ tail.
Thus

$$
W_k(v)\le K_k(1+v)^{(k+1)/2}e^{v^{3/2}/3},\qquad
K_k=\frac{2^{k+1}}{k+1}
+\frac{24^{(k+1)/3}}3\Gamma\left(\frac{k+1}{3}\right). \tag{LC91}
$$

The middle-row error is bounded by
$C\varepsilon^2(W_4(v)+|x|W_2(v))$. For a neighboring-row
difference, retain the canceled amplitude's linear term and
uniform quadratic remainder; its error is bounded by
$C\varepsilon^3(W_5(v)+|x|W_3(v)+W_2(v))$.
Canonical ray tails and original exterior errors are uniformly
exponentially small, because $T_n\asymp n^{1/3}$ and
$M_n=o(T_n^2)$. Only the canonical rays are extended beyond
the source's fixed analytic disk.

It follows that there are $C_0,C_1>0$ independent of $n,x,d,c_0$
such that, for each fixed $c_0$ and all sufficiently large $n$,

$$
J_{n,0}=\gamma_n\varepsilon\operatorname{Ai}(x)+\mathcal R_0,
\qquad |\mathcal R_0|\le
C_0\varepsilon^2U^{5/2}e^{v^{3/2}/3}, \tag{LC92}
$$

$$
J_{n,d}-J_{n,0}=-d\gamma_n^2\varepsilon^2
\operatorname{Ai}'(x)+\mathcal R_d,
\qquad |\mathcal R_d|\le
C_1\varepsilon^3U^3e^{v^{3/2}/3},\qquad d=-1,1. \tag{LC93}
$$

These track the width dependence from the original phase bounds;
they do not use a growing parameter in an unspecified fixed-$M$ error.

### Weighted derivative floor at the actual node

The cited positive- and negative-axis Airy asymptotics, extended
over a bounded real interval by continuity, give a fixed $B>0$ with

$$
|\operatorname{Bi}(x)|\le B U^{-1/4}e^\zeta,\qquad
|\operatorname{Bi}'(x)|\le B U^{1/4}e^\zeta.
$$

At an actual $I_{n,0}(y)=0$ the exact normalization gives
$J_{n,0}=0$, so $|\operatorname{Ai}(x)|\le
C_0\varepsilon U^{5/2}e^{v^{3/2}/3}$, using $\gamma_n\ge1$.
Define

$$
\Theta_n(x)=\varepsilon U^{11/4}
e^{v^{3/2}/3+\zeta}. \tag{LC94}
$$

If $C_0B\Theta_n(x)\le1/(2\pi)$, the nonzero Wronskian forces
$|\operatorname{Ai}'(x)\operatorname{Bi}(x)|\ge1/(2\pi)$ and hence

$$
|\operatorname{Ai}'(x)|\ge
\frac1{2\pi B}U^{1/4}e^{-\zeta}. \tag{LC95}
$$

The neighboring errors divided by their leading magnitude are at
most $2\pi BC_1\Theta_n(x)$. Once this is at most $1/2$, the real
$J_{n,-1}$ and $J_{n,1}$ have opposite signs. In particular,

$$
I_{n,-1}I_{n,1}=c_{n,y}^2J_{n,-1}J_{n,1}
\le-\frac{c_{n,y}^2\gamma_n^4\varepsilon^4}{16\pi^2B^2}
U^{1/2}e^{-2\zeta}<0. \tag{LC96}
$$

At each real $x$, at most one of $v$ and $x_+$ is nonzero.
Consequently

$$
\sup_{|x|\le M_n}\Theta_n(x)
\le(1+M_n)^{11/4}
n^{-(1-2c_0^{3/2})/3}\longrightarrow0
\qquad\left(0<c_0<2^{-2/3}\right). \tag{LC97}
$$

For example, the explicit choice

$$
M_n=\frac12(\log n)^{2/3}. \tag{LC98}
$$

gives an error ratio of order
$n^{-(1-1/\sqrt2)/3}(\log n)^{11/6}$.
Thus for some $N$ and all $n\ge N$, every actual positive
middle-row node with $|x_n(r_n/t)|\le M_n$ satisfies the original
strict derivative comparison (LC47). No numerical $N$ is supplied.

The classical positive-axis Airy envelope and absence of nonnegative
real Airy zeros, [DLMF 9.9(i)](https://dlmf.nist.gov/9.9#i), give
$\operatorname{Ai}(x)\ge A_0(1+x)^{-1/4}e^{-2x^{3/2}/3}$ for
$x\ge0$ and some $A_0>0$. The middle-row error relative to its
positive leading term is at most $(C_0/A_0)\Theta_n(x)$.
Therefore $J_{n,0}(y)>0$ for $0\le x_n(y)\le M_n$ and large $n$;
this half of the window contains no actual middle-row nodes.

The width in $y$ is $O(n^{-2/3}(\log n)^{2/3})$, which is smaller
than the exact fold's displacement $y_n-1/4\asymp1/\log n$.
For any fixed compact $Y\subset(1/4,\infty)$, this growing Airy
window and $Y$ are eventually disjoint. The fixed-band application
(LC107)–(LC133) supplies the overlap toward the fold that this window
alone does not provide. The growing hard-edge band, complex roots,
initial degrees and global collision propagation remain unresolved. This proves
neither full-row hyperbolicity nor RH or strict Robin for all $H>5040$.

### The linear-coordinate residual is not a uniformly bounded amplitude

The same source derivatives give a concrete distinction between
weighted integral control and an unweighted amplitude norm.
At $x=0$, write $\mathfrak b_n=P^{(4)}(0)/24\to-1/32$.
At the fixed original ray endpoint $\theta=\eta e^{i\pi/6}$,
the scaled residual after extracting the exact cubic is

$$
R_{n,0}\left(\frac{\eta e^{i\pi/6}}{\gamma_n\varepsilon}\right)
=n\mathfrak b_n\eta^4e^{2\pi i/3}+O(n\eta^5). \tag{LC99}
$$

Its real quartic term is $-n\mathfrak b_n\eta^4/2>0$.
By fixing $\eta$ sufficiently small and then $n$ sufficiently large,

$$
\Re R_{n,0}\left(\frac{\eta e^{i\pi/6}}{\gamma_n\varepsilon}\right)
\ge\frac{n\eta^4}{256},\qquad
\left|e^{R_{n,0}}\right|\ge e^{n\eta^4/256}. \tag{LC100}
$$

The complete cubic-weighted kernel still has the preceding
integrable bound. The residual exponential alone has no
$n$-independent supremum on these growing truncated rays.
Applying a full uniform-expansion supplier through a bounded-amplitude
route therefore still requires a different representation, such as
absorbing the higher phase terms into an exact cubic coordinate and
checking its common amplitude domain and growth conditions.

## The positive real outer scale is actually attained

The fixed-window middle-row estimate (LC84) and the unconditional
positive-root enclosure (LC64) together determine the largest
positive real root's leading scale. Reuse the classical negative
real zeros of $\operatorname{Ai}$ from
[DLMF 9.9(i)](https://dlmf.nist.gov/9.9#i) and their simplicity
from the nonzero Wronskian (9.2.7). This is an application of
the existing estimates and the intermediate value theorem,
with no new generic Airy theorem, Lean certificate or originality claim.

Fix any negative real zero $a$ of $\operatorname{Ai}$. Since
$\operatorname{Ai}'(a)\ne0$, choose a fixed interval
$U=[a-\kappa,a+\kappa]$ on which $\operatorname{Ai}'$ is nonzero
and the two endpoint values have opposite signs. Retain the exact
finite parameters and define, for $x\in U$,

$$
Y_n(x)=y_n-\frac{x}{\rho_n\gamma_n}n^{-2/3},\qquad
B_n(x)=\frac{J_{n,0}(Y_n(x))}{\gamma_n n^{-1/3}}. \tag{LC101}
$$

For all sufficiently large $n$, every $Y_n(x)$ here is positive.
By (LC84),

$$
B_n(x)=\operatorname{Ai}(x)+O(n^{-1/3}). \tag{LC102}
$$

uniformly on this fixed interval. The normalized contour is real
and continuous in $x$. Its endpoint signs therefore agree with
the opposite Airy endpoint signs for all sufficiently large $n$.
The intermediate value theorem supplies a real $x_n^*\in U$
with $J_{n,0}(Y_n(x_n^*))=0$. This is an actual coefficient zero,
not an approximate Airy zero. The finite normalization (LC80)
and source correspondence (LC46) give the actual positive root

$$
t_n^*=\frac{r_n}{Y_n(x_n^*)},\qquad \mathcal J_n(t_n^*)=0. \tag{LC103}
$$

At this zero the middle estimate and a fixed lower bound for
$|\operatorname{Ai}'|$ on $U$ give
$|x_n^*-a|=O(n^{-1/3})$. Consequently,

$$
\frac{t_n^*}{r_n}
=\frac{1}{y_n-\dfrac{a}{\rho_n\gamma_n}n^{-2/3}+O(n^{-1})}
\longrightarrow4. \tag{LC104}
$$

One may choose any such actual root for each sufficiently large
degree. The existence and estimate do not assert uniqueness
inside $U$, or that the constructed root is the largest root.

For these degrees the positive-root set is nonempty and finite:
$\mathcal J_n$ is a nonzero degree-$n$ polynomial with constant
term one. Its largest positive real root $t_n^{\max}$ is therefore
well defined. It satisfies $t_n^{\max}\ge t_n^*$, while (LC64)
gives $t_n^{\max}/r_n<4+\epsilon$ for every fixed $\epsilon>0$
and all sufficiently large $n$. The two bounds yield

$$
\lim_{n\to\infty}\frac{t_n^{\max}}{r_n}=4. \tag{LC105}
$$

Together with (LC31), this is equivalently

$$
t_n^{\max}\sim\frac{64n^2}{W(2n/\pi)^2}. \tag{LC106}
$$

It assumes neither RH nor complete-row real-rootedness. It concerns
the largest actual positive real root only; it does not exclude
complex outliers, supply the total real-root count, identify
$t_n^{\max}$ with the constructed Airy root, or prove RH/Robin.
No numerical starting degree or next-order expansion of
$t_n^{\max}$ is supplied.

## Exact cubic rows and the common-domain interface

This application keeps the original square-variable source and the same
$f_n$ for all three offsets. It reuses (LC65)–(LC87), the classical
cubic-coordinate method and the Airy integral and real-axis envelopes.
It does not prove a new generic normal-form or Airy theorem, claim
originality, or provide Lean certification. The fixed-band argument first states its exact common-domain
interface (U); “Supplying the common cubic domain by an existing analytic implicit theorem”
supplies it by applying a published
analytic implicit-function theorem to the actual source family. All new
conclusions concern sufficiently large degrees and actual positive real
Jensen nodes.

### The published local coordinate and its quantifiers

Levinson, *A canonical form for an analytic function of several
variables at a critical point*, Bull. AMS **66** (1960), 68–69,
[DOI 10.1090/S0002-9904-1960-10397-7](https://doi.org/10.1090/S0002-9904-1960-10397-7),
the unnumbered THEOREM on printed p.68, supplies a local analytic
change $w=v+v^2g(z,v)$ reducing an analytic function to an exact
polynomial in $v$. Its assumptions are vanishing $w$ derivatives
of orders $1,\ldots,m-1$ and a nonzero derivative of order $m$ at
the reference point. Its statement and the proof indication on p.69
also cover several analytic parameters. It is a local theorem for
a specified analytic germ; the stated theorem alone does not supply
a common domain and uniform analytic norms for a sequence of germs.

For each fixed sufficiently large $n$, apply its $m=3$ case to
$H_{n,y_e+\delta}(\rho_e+w)$, where
$\rho_e=\rho_n^{\mathrm e}$ and $y_e=y_n^{\mathrm e}$ are the exact
finite fold (LC68). The derivative conditions are exactly (LC69).
Depress the resulting cubic and choose its real cubic scale with
negative source derivative. This gives, locally for that $n$,

$$
H_{n,y}(R_n(s,y))=A_n(y)+s^3/3-\zeta_n(y)s,
\qquad k_n=(-2/h_{3,n})^{1/3}=\rho_e\gamma_n, \tag{LC107}
$$

where $h_{j,n}=\partial_\rho^jH_{n,y_e}(\rho_e)$ and

$$
R_n(0,y_e)=\rho_e,\quad R_{n,s}(0,y_e)=-k_n,\quad
\zeta_n(y_e)=0,\quad \zeta_n'(y_e)=-k_n. \tag{LC108}
$$

The last derivative follows by differentiating
$H_\rho(R_n,y)R_{n,s}=s^2-\zeta_n$ at the fold and using
$H_{\rho y}=-1$. Real-symmetric local branches are chosen throughout.
In particular, $A_n(y_e)=H_{n,y_e}(\rho_e)$ and
$A_n'(y_e)=-\rho_e$. This is a per-$n$ germ construction, not a
verified uniformly bounded coordinate for the full sequence.

**Interface (U).** There must exist $r,\Delta>0$, $C<\infty$ and
$N$ independent of $n$, such that every $n\ge N$ has real-symmetric
jointly analytic $R_n,A_n,\zeta_n$ (in particular real-valued for real
arguments) satisfying (LC107)–(LC108) on
$|s|<4r$, $|y-y_e|<2\Delta$. The image must stay inside the established
source nonvanishing domain. On nested common neighborhoods,
$R_n(\cdot,y)$ must be biholomorphic, its inverse must cover a fixed
source disk about $\rho_e$, the maps and inverses must have uniformly
bounded analytic norms, and $|R_{n,s}|$ must have a uniform positive
lower bound. Uniform analytic convergence in (LC66) supplies source
bounds; invoking the local theorem independently for each $n$ does
not by itself establish these different quantifiers. “Supplying the common cubic domain by an existing analytic implicit theorem”
supplies this common-domain interface through an
existing complex Banach-space analytic implicit-function theorem.

### Exact normalization and the shared adjacent coefficients

The source's upper theta rays map, to first order, by
$s=-i\theta/\gamma_n$. Their image runs from the upper to the lower
right Airy ray, reversing the standard Airy cycle
[DLMF 9.5.4](https://dlmf.nist.gov/9.5#E4). Absorb this common
reversal into the amplitude and normalize the complete original row:

$$
\mathscr G_{n,d}=-R_{n,s}R_n^{-d-1},\qquad
K_{n,d}=(-1)^{n+d}e^{-nA_n(y)}I_{n,d}(y)
=e^{n(H_{n,y}(\rho_e)-A_n(y))}\rho_e^{-d}J_{n,d}(y).
\tag{LC109}
$$

The zero conditions $I_{n,0}=0$, $J_{n,0}=0$ and $K_{n,0}=0$
therefore refer to the same actual node. No approximation is used
in the prefactor. With $q=\sqrt{\zeta_n(y)}$ define

$$
\rho_\pm=R_n(\pm q,y),\qquad h_\pm=-R_{n,s}(\pm q,y)/\rho_\pm,
$$

$$
\alpha_d=\frac{h_+\rho_+^{-d}+h_-\rho_-^{-d}}2,\qquad
\beta_d=\frac{h_+\rho_+^{-d}-h_-\rho_-^{-d}}{2q},\qquad
D_d=\beta_d-\frac{\alpha_d}{\alpha_0}\beta_0. \tag{LC110}
$$

All these quantities have removable limits at $q=0$ and are
independent of the square-root sign. Direct common-row elimination gives

$$
D_d=\frac{h_+h_-}{q(h_++h_-)}
(\rho_+^{-d}-\rho_-^{-d}),\qquad
D_{+1}=-\frac{D_{-1}}{\rho_+\rho_-}. \tag{LC111}
$$

For real parameters in a small source neighborhood, the denominator
$\rho_+\rho_-$ is positive: the saddles are positive real when
$\zeta_n\ge0$, and conjugate when $\zeta_n<0$. At the exact fold,

$$
\alpha_d=k_n\rho_e^{-d-1},\qquad
\beta_d=-R_{n,ss}(0,y_e)\rho_e^{-d-1}
 +(d+1)k_n^2\rho_e^{-d-2},\qquad
D_d=d\rho_e^{-d}\gamma_n^2. \tag{LC112}
$$

The common $R_{n,ss}$ contribution cancels. Thus the opposite
neighboring signs come from one exact source relation, rather than
three separately selected approximations. With these coefficients
the correct elimination is $K_{n,d}-(\alpha_d/\alpha_0)K_{n,0}$,
or its equivalent with $\rho_e^{-d}J_{n,d}$; an unadjusted
$J_{n,d}-(\alpha_d/\alpha_0)J_{n,0}$ has a different coefficient.

Comparing the fourth-order term in (LC107), and then differentiating
in $y$, gives

$$
R_{n,ss}(0,y_e)=-\frac{h_{4,n}k_n^2}{6h_{3,n}},\qquad
R_{n,y}(0,y_e)=-k_nR_{n,ss}(0,y_e)/2,\qquad
A_n''(y_e)=k_nR_{n,ss}(0,y_e). \tag{LC113}
$$

The limiting phase is $-\rho/4+2\sqrt\rho-\log\rho$, so the
already available derivative convergence yields
$h_{3,n}\to-1/128$, $h_{4,n}\to9/1024$, and $k_n^3\to256$.
Consequently

$$
\alpha_0(y_e)\to2^{2/3},\qquad
\beta_0(y_e)\to2^{-2/3}>0,\qquad A_n''(y_e)\to48. \tag{LC114}
$$

For each fixed $n$, Taylor expansion therefore gives

$$
A_n(y_e+\delta)-H_{n,y_e+\delta}(\rho_e)
=\tfrac12k_nR_{n,ss}(0,y_e)\delta^2+O_n(\delta^3). \tag{LC115}
$$

The quadratic coefficient tends to $24$. The exact exponential
in (LC109) cannot be replaced by $1+o(1)$ at fixed nonzero
displacement. Under (U), the Taylor bounds are uniform after
shrinking the common domain, and there exist fixed positive
$a_*,b_*,d_*$ such that on a sufficiently small real fold band

$$
\alpha_0\ge a_*,\quad\beta_0\ge b_*,\quad
D_{-1}\le-d_*,\quad D_{+1}\ge d_*. \tag{LC116}
$$

### The finite-contour remainder

Assume (U) for this subsection and the following fixed-band
consequences. Set $\varepsilon=n^{-1/3}$, $X=n^{2/3}\zeta_n(y)$ and

$$
\mathcal M(X)=(1+|X|)^{-1/4}e^{-2(X_+)^{3/2}/3},\qquad
\mathcal N(X)=(1+|X|)^{1/4}e^{-2(X_+)^{3/2}/3}. \tag{LC117}
$$

Inside the common chart use the standard two-point interpolation
$\mathscr G_{n,d}=\alpha_d+\beta_ds+(s^2-\zeta_n)g_d$.
The interpolation remainder and its derivative are uniformly
bounded by Cauchy integration on a fixed enclosing circle, kept
away from $\pm\sqrt{\zeta_n}$. For a finite local Airy contour
$\Gamma$ the exact integration by parts is

$$
\begin{aligned}
\frac1{2\pi i}\int_\Gamma e^{n\phi_\zeta}\mathscr G_{n,d}\,ds
={}&\alpha_d C_{0,\Gamma}+\beta_d C_{1,\Gamma}
+\frac{[e^{n\phi_\zeta}g_d]_{\partial\Gamma}}{2\pi i n}\\
&-\frac1{2\pi i n}\int_\Gamma e^{n\phi_\zeta}\partial_sg_d\,ds,
\quad \phi_\zeta=s^3/3-\zeta s.
\end{aligned} \tag{LC118}
$$

Only the polynomial canonical integrals $C_{0,\Gamma}$ and
$C_{1,\Gamma}$ are completed with infinite tails. Their complete
values are $\varepsilon\operatorname{Ai}(X)$ and
$-\varepsilon^2\operatorname{Ai}'(X)$. The local $g_d$ need not
have an analytic extension beyond its source disk.

For $\zeta=q^2\ge0$, use truncated paths
$s=q+u e^{\pm i\pi/3}$; exactly
$\Re\phi_\zeta=-2q^3/3-qu^2/2-u^3/3$.
For $\zeta=-q^2\le0$, use the upper exterior path
$s=iq+u(1+i)$ and the interior path
$s=iq-u(1+i)$, $0\le u\le q$, together with their conjugates.
They join at $-q$; their real phases are respectively
$-2qu^2-2u^3/3$ and $-2qu^2+2u^3/3\le-4qu^2/3$.
The resulting truncated absolute integral satisfies
$\int_\Gamma|e^{n\phi_\zeta}|\,|ds|\le C\varepsilon\mathcal M(X)$.
This uses both the cubic scale at $q=0$ and the quadratic scale
$(nq)^{-1/2}$ away from zero. Hence the integral remainder in
(LC118) is at most $C\varepsilon^4\mathcal M(X)$.

### The original contour, fixed-band exterior and finite caps

The contour passage uses the common chart (U) together with an
explicit extension of the original source estimates to the fixed
parameter band. It does not read the bounded-$x$ quantifier in
(LC82) as already covering a fixed band.

Fix once a sufficiently small $\eta>0$, before choosing the
parameter width. Require $\rho_e\eta e^\eta<d/2$, with the common
source coverage radius from (LC133), and choose it smaller if
necessary so the local theta image and the cap paths below stay
inside the common coordinate disk. For the real exterior
$\eta\le|\theta|\le\pi$, the original variable is
$u=-\rho_e e^{i\theta}$: the angle in (LC50) is
$\vartheta=\theta+\pi$ modulo $2\pi$, and hence
$|\sin(\vartheta/2)|=\cos(\theta/2)$. The exact $Q_{n,y}$ of
(LC79) therefore satisfies

$$
\begin{aligned}
\frac1n\log|Q_{n,y}(\theta)|
\le{}&y\rho_e(1-\cos\theta)
+2\sqrt{\rho_e}\cos(\theta/2)
-\mathcal L_n(\rho_e)+o(1)\\
={}&-2(1-\cos(\theta/2))^2
+\delta\rho_e(1-\cos\theta)+o(1),
\qquad \delta=y-y_e.
\end{aligned}
$$

The $o(1)$ is uniform in the angle and independent of $\delta$;
the parameter dependence displayed here is exact. Let
$g_\eta=2(1-\cos(\eta/2))^2>0$ and choose a fixed upper bound
$\rho_e\le\rho^*$. First take $N$ so the uniform $o(1)$ is
at most $g_\eta/4$; then require
$2\rho^*\delta_0\le g_\eta/4$. The real exterior has
$|Q_{n,y}|\le e^{-ng_\eta/2}$ throughout
$|\delta|\le\delta_0$. Its three $J_{n,d}$ integrals have the
same exponential bound because $|e^{-id\theta}|=1$ there.

For the original fixed-radius connecting arcs, write
$P_{n,0}(\theta)=n^{-1}\log Q_{n,y_e}(\theta)$ locally,
with the branch through $P_{n,0}(0)=0$. Reuse the
already established source expansion
$P_{n,0}=i\mathfrak a_n\theta^3/6+\mathfrak b_n\theta^4
+O(\theta^5)$, with $\mathfrak a_n\to1/2$,
$\mathfrak b_n\to-1/32$ and uniform analytic remainder.
On $\theta=\eta e^{i\phi}$, $0\le\phi\le\pi/12$, the cubic
has nonpositive real part and $\cos4\phi\ge1/2$; on
$\pi/12\le\phi\le\pi/6$, the cubic has a negative real part
of fixed order $\eta^3$. Fixing $\eta$ sufficiently small and
then $N$ sufficiently large gives a uniform negative gap
$\Re P_{n,0}\le-b_{\rm arc}<0$ on this arc. For example the
bounds $\mathfrak a_n\ge1/4$, $\mathfrak b_n\le-1/64$
and the uniform remainder give
$b_{\rm arc}=\min\{\eta^4/256,\eta^3/(48\sqrt2)\}$ after
shrinking $\eta$. Real symmetry gives the other arc, with
$5\pi/6\le\phi\le\pi$.
The exact parameter perturbation is
$P_{n,\delta}-P_{n,0}=-\delta\rho_e(e^{i\theta}-1)$.
Require $\delta_0\rho^*\eta e^\eta\le b_{\rm arc}/2$.
Both original connecting arcs then retain half their gap
on the whole fixed band; their offset amplitudes are uniformly
bounded on these finite paths.

These estimates are relative to $e^{nH_{n,y}(\rho_e)}$.
Under (U), (LC115) has a uniform remainder and gives
$|A_n-H_{n,y}(\rho_e)|\le C\delta^2$. Reduce $\delta_0$ so
this is less than one quarter of the smaller original gap.
Equation (LC109) then transports both bounds to the exact
$K_{n,d}$ normalization with a fixed positive exponential gap.

It remains to join the image of the two finite source rays to the
finite canonical contour. The entire theta-ray source curve lies
in $D(\rho_e,d/2)$, where the common inverse $S_n$ is analytic.
Its endpoint expansion, uniformly in $n$, is

$$
S_n(\rho_e e^{i\theta},y)
=-i\theta/\gamma_n+O(|\theta|^2+|\delta|).
$$

With $0<\gamma_*\le\gamma_n\le\gamma^*$, choose
$a_s=\eta/(4\gamma^*)$. Reduce $\eta$ and then $\delta_0$
so both endpoint radii exceed $2a_s$, stay within the common
coordinate disk, and their arguments lie near $\pm\pi/3$.
Choose also $\sqrt{|\zeta_n(y)|}<a_s/10$ uniformly on the band.
Truncate each of the canonical paths described after (LC118)
at its first intersection with $|s|=a_s$.
Their endpoint arguments, and the original image endpoint
arguments, all lie in the fixed right decay sectors
$2\pi/9\le\arg s\le4\pi/9$ and their conjugates.

Join endpoints by radial segments and circle arcs in these
sectors, at radii at least $a_s$. Every such cap remains inside
the common chart. Since $\cos(3\arg s)\le-1/2$ there,
requiring $\zeta_0\le a_s^2/12$ gives

$$
\Re(s^3/3-\zeta_n s)
\le-|s|^3/12\le-a_s^3/12
$$

on every cap. The original ray image and the capped canonical
path have the same endpoints in the simply connected chart
disk, where the exact transformed integrand is holomorphic.
Cauchy's theorem therefore supplies their exact contour
replacement. Taking the canonical contour from the lower to
the upper right endpoint fixes the standard Airy orientation;
the original reverse orientation is already in the minus sign
of $\mathscr G_{n,d}$.

The finite canonical boundary terms have the same cap gap.
Only the degree-zero and degree-one canonical amplitudes are
continued along the displayed cubic paths to infinity. Their
tails start at $|s|=a_s$ and the explicit real phases following
(LC118) bound them by $Ce^{-b_{\rm tail}n}$ for some fixed
$b_{\rm tail}>0$. All local amplitudes and interpolation
remainders remain confined to the common disk.

The original exterior, original connections, canonical caps,
finite boundary terms and polynomial tails now have a combined
fixed gap $b>0$. Finally reduce $\delta_0$ once more to obtain
(LC119). This last reduction keeps every preceding gap while
$\zeta_0\to0$. It makes all these errors uniformly smaller than
$\varepsilon^4\mathcal M(X)$ and completes the original-source
interface used by (LC120).

The comparison with the positive-side Airy decay is precisely

$$
b>\frac23\zeta_0^{3/2},\qquad
\zeta_0=\sup_{n\ge N,\ |y-y_e|\le\delta_0}|\zeta_n(y)|. \tag{LC119}
$$

All errors therefore give the simultaneous original-row estimates

$$
K_{n,d}=\varepsilon\alpha_d\operatorname{Ai}(X)
-\varepsilon^2\beta_d\operatorname{Ai}'(X)+E_{n,d},\qquad
|E_{n,d}|\le C\varepsilon^4\mathcal M(X),\quad d=-1,0,1.
\tag{LC120}
$$

The weaker bound $C\varepsilon^4(\mathcal M+\varepsilon\mathcal N)$
would also suffice below. All constants are independent of the
three offsets and of sufficiently large $n$ on this fixed band.

### Actual-node signs and fixed overlap

At an actual $K_{n,0}=0$ with $X\le0$, the middle estimate is the
exact equality
$\operatorname{Ai}(X)=\varepsilon(\beta_0/\alpha_0)
\operatorname{Ai}'(X)-E_{n,0}/(\varepsilon\alpha_0)$.
Use the nonzero Airy Wronskian
[DLMF 9.2.7](https://dlmf.nist.gov/9.2#E7), together with
$|\operatorname{Bi}(X)|\le C(1+|X|)^{-1/4}$ and
$|\operatorname{Bi}'(X)|\le C(1+|X|)^{1/4}$ from
[DLMF 9.7.9–9.7.12](https://dlmf.nist.gov/9.7#E9), with compact
intervals covered by continuity. Since
$\varepsilon\sqrt{1+|X|}\le\varepsilon+\sqrt{\zeta_0}$,
the Wronskian's error is uniformly $O(\varepsilon^3)$. Its other
factor has an upper bound $C(1+|X|)^{-1/4}$. Thus at these actual
middle nodes, including $X$ of negative order $n^{2/3}$,

$$
|\operatorname{Ai}'(X)|\ge c(1+|X|)^{1/4}. \tag{LC121}
$$

Subtract the complete common middle-row term, rather than assuming
an Airy zero. At the actual node this gives

$$
K_{n,d}=-\varepsilon^2D_d\operatorname{Ai}'(X)
+E_{n,d}-\frac{\alpha_d}{\alpha_0}E_{n,0},\qquad
\frac{|E_{n,d}-(\alpha_d/\alpha_0)E_{n,0}|}
 {\varepsilon^2|D_d\operatorname{Ai}'(X)|}=O(\varepsilon^2).
\tag{LC122}
$$

The exact determinant (LC111) and (LC116) imply
$K_{n,-1}K_{n,+1}<0$. Restoring the original rows multiplies
their product by the positive $e^{2nA_n(y)}$; the two parity
factors cancel. Therefore $I_{n,-1}I_{n,+1}<0$, with precisely
the original-node interpretation consumed by (LC47).

For $X\ge0$, the classical positive-axis envelopes and signs
$\operatorname{Ai}>0$, $\operatorname{Ai}'<0$ give
$\operatorname{Ai}(X)\ge c\mathcal M(X)$; see
[DLMF 9.7.5–9.7.6](https://dlmf.nist.gov/9.7#E5) and
[9.9(i)](https://dlmf.nist.gov/9.9#i). Both leading terms in
(LC120) are positive by (LC116); the remainder divided by
$c\varepsilon\mathcal M(X)$ tends uniformly to zero.
Thus $K_{n,0}>0$ there. Under (U), after reducing the fixed
band, $\zeta_n(y)\ge0$ is exactly $y\le y_e$. The resulting
statement under (U) is

$$
\begin{gathered}
n\ge N,\quad |y-y_e|\le\delta_0,\quad I_{n,0}(y)=0\\
\Longrightarrow\quad y>y_e\quad\hbox{and}\quad
I_{n,-1}(y)I_{n,+1}(y)<0.
\end{gathered} \tag{LC123}
$$

Take $\delta_0<1/8$. Since $y_e\to1/4$, the fixed intervals

$$
Y_{\rm bulk}=[1/4+\delta_0/2,\ 1/4+3\delta_0/4],\qquad
Y_{\rm out}=[1/4-3\delta_0/4,\ 1/4-\delta_0/2] \tag{LC124}
$$

both lie within the fold band specified by (U) for all sufficiently
large $n$. The first is a fixed compact subset of $(1/4,\infty)$,
so it overlaps (LC57). On the second, $t/r_n=1/y$ lies strictly
above $4+\eta$ for the fixed positive choice

$$
\eta=\tfrac12\left((1/4-\delta_0/2)^{-1}-4\right). \tag{LC125}
$$

It therefore overlaps the all-actual-positive-root exterior
exclusion (LC64). This is a fixed original-coordinate overlap,
not merely a shrinking-window comparison. “Supplying the common cubic domain by an existing analytic implicit theorem”
supplies (U). This application does not settle growing hard-edge
heights, initial degrees, complex roots,
the total real-root count, global collision propagation, RH, or
strict Robin for every $H>5040$.


## Supplying the common cubic domain by an existing analytic implicit theorem

The common-domain interface (U) is obtained by applying the complex
Banach-space analytic implicit-function theorem, rather than by
reproving generic cubic normal-form theory. The supplier is
A. D. Michal and D. H. Hyers, *Solutions of differential equations
as analytic functionals of the coefficient functions*, Acta Math.
**91** (1954), 75–86,
[DOI 10.1007/BF02393426](https://doi.org/10.1007/BF02393426),
Theorem 1 on printed p.80, with its proof on p.81; the
[original full text](https://projecteuclid.org/journalArticle/Download?urlid=10.1007/BF02393426)
provides the complex Banach-space statement. Its analytic
maps are between complex Banach spaces, and the unknown-variable
differential must be a solvable bounded linear isomorphism. The
following verifies that differential, the actual source-function
parameter ball, common injectivity and source coverage. It is an
ordinary-analysis application with no Lean certificate or claim
of mathematical originality.

### A fixed coordinate for the limiting phase

Write $H_*(\rho)=-\rho/4+2\sqrt\rho-\log\rho$,
$h_*=3-\log4$ and $k_*=256^{1/3}$. At $4$, the first two
derivatives vanish and $H_*'''(4)=-1/128$. The fixed local coordinate

$$
U_0(\rho)=(\rho-4)
\left(\frac{3(H_*(\rho)-h_*)}{(\rho-4)^3}\right)^{1/3},
\qquad Q_0=U_0^{-1} \tag{LC126}
$$

uses the removable quotient's negative real cube-root branch.
That quotient has value $-1/256$ at $4$, so
$U_0'(4)=-1/k_*\ne0$. The ordinary local holomorphic inverse
theorem gives $Q_0(0)=4$, $Q_0'(0)=-k_*$ and exactly
$H_*(Q_0(t))=h_*+t^3/3$. Fix $a>0$ sufficiently small so $Q_0$
is holomorphic and univalent on a neighborhood of
$\overline{D_a}$, and its image lies strictly inside the established
common source nonvanishing domain, away from $\rho=0$.

Let $\mathscr A_a$ be the complex Banach algebra of continuous
functions on $\overline{D_a}$ holomorphic in $D_a$, with the
supremum norm. The entire source function, rather than $n$, will
be the parameter in this fixed space.

### The verified linear inverse and one common parameter ball

For $g\in\mathscr A_a$ and $(W,c_1,c_0)\in\mathscr A_a\times\mathbb C^2$
define the continuous polynomial map

$$
\mathcal F(g;W,c_1,c_0)=W^3/3+c_1W+c_0-g. \tag{LC127}
$$

It is complex analytic. At
$(g_*;W_*,c_{1,*},c_{0,*})=(t^3/3;t,0,0)$ its differential in
the unknowns is $\mathcal L(V,\alpha,\beta)=t^2V+\alpha t+\beta$.
Its bounded inverse on the same fixed disk algebra is

$$
\mathcal L^{-1}g=
\left(\frac{g-g(0)-tg'(0)}{t^2},\ g'(0),\ g(0)\right),\qquad
\left\|\frac{g-g(0)-tg'(0)}{t^2}\right\|_a
\le3a^{-2}\|g\|_a. \tag{LC128}
$$

The quotient extends at zero. Cauchy's estimate gives
$|g'(0)|\le a^{-1}\|g\|_a$, and the boundary estimate for the
quotient gives the displayed norm bound by the maximum principle.
Thus no analytic radius is lost in inverting the differential.

Apply the published analytic implicit theorem with parameter
space $\mathscr A_a$, unknown space $\mathscr A_a\times\mathbb C^2$
and target space $\mathscr A_a$. It supplies an analytic solution
map $g\mapsto(W[g],c_1[g],c_0[g])$ on one ball
$\|g-g_*\|_a<\eta$. Choose once $0<\epsilon_0<a/16$.
By continuity, reduce this same ball so
$\|W[g]-t\|_a<\epsilon_0$ and $|c_1[g]|+|c_0[g]|\le1$
throughout it. Choose a Schwarz-conjugation-invariant ball;
the equation and reference solution commute with this conjugation.
Uniqueness of the analytic solution branch through the reference
point makes the solution map commute with it as well.

For the actual discrete source set $\delta=y-y_e(n)$ and
$g_{n,\delta}(t)=H_{n,y_e(n)+\delta}(Q_0(t))-h_*$. Exactly,

$$
g_{n,\delta}-g_*=
\mathcal L_n(Q_0)-2\sqrt{Q_0}
-(y_e(n)-1/4)Q_0-\delta Q_0. \tag{LC129}
$$

The common complex source convergence in (LC66) and $y_e\to1/4$
give, explicitly,

$$
e_n=\|g_{n,0}-g_*\|_a
\le\sup_{Q_0(\overline{D_a})}|\mathcal L_n-2\sqrt\rho|
+|y_e(n)-1/4|\,\|Q_0\|_a\longrightarrow0.
$$

With $M_0=\|Q_0\|_a$,
choose fixed $\Delta>0$ such that $2\Delta M_0<\eta/4$,
and then $N$ such that $e_n<\eta/4$ for $n\ge N$. Hence
$\|g_{n,\delta}-g_*\|_a<\eta/2$ simultaneously for all
$n\ge N$, $|\delta|<2\Delta$. Each $\delta\mapsto g_{n,\delta}$
is an affine complex analytic map into the same Banach space.
This supplies a common complex parameter band without assuming
any analytic interpolation of the discrete index $n$.

### Injectivity, inverse coverage and uniform norms

Write $W_{n,\delta}=W[g_{n,\delta}]$ and similarly for the two
scalar coefficients. On $D_{3a/4}$ the Cauchy estimate gives

$$
|W'_{n,\delta}-1|\le q_0:=4\epsilon_0/a<1/4. \tag{LC130}
$$

Integrating along the segment between two points in this convex
disk gives
$|W_{n,\delta}(t_1)-W_{n,\delta}(t_2)|\ge(1-q_0)|t_1-t_2|$.
Thus these maps are univalent on one common disk.
For $|s|<a/2$ and $|t|=3a/4$, the strict inequality
$|W_{n,\delta}(t)-t|<\epsilon_0<|t-s|$ lets Rouché's theorem
count exactly one preimage of $s$ there. The inverse
$V_{n,\delta}=W_{n,\delta}^{-1}$ is therefore jointly holomorphic
on the common product domain and satisfies
$|V_{n,\delta}(s)-s|<\epsilon_0$,
$|V_{n,\delta}(s)|<9a/16$.

Set $r=a/8$ and

$$
R_n(s,y)=Q_0(V_{n,y-y_e}(s)),\qquad
A_n(y)=h_*+c_{0,n}(y-y_e),\qquad
\zeta_n(y)=-c_{1,n}(y-y_e). \tag{LC131}
$$

The implicit equation is exactly (LC107) on
$|s|<4r$, $|y-y_e|<2\Delta$. Each $R_n(\cdot,y)$ is univalent
there and its image lies in $Q_0(D_{9a/16})$, strictly within the
source nonzero domain. If
$m_0=\min_{|t|\le3a/4}|Q_0'(t)|>0$ and
$M_1=\max_{|t|\le3a/4}|Q_0'(t)|$, then

$$
\frac{m_0}{1+q_0}\le|R_{n,s}|\le\frac{M_1}{1-q_0}. \tag{LC132}
$$

For coverage, fix $d>0$ with
$\overline{D(4,d)}\subset Q_0(D_{a/8})$. On this source disk
define $S_n(\rho,y)=W_{n,y-y_e}(U_0(\rho))$.
It is jointly holomorphic, $|S_n|<a/8+\epsilon_0<2r$, and
$R_n(S_n(\rho,y),y)=\rho$. After increasing $N$ so
$|\rho_e(n)-4|<d/2$,

$$
D(\rho_e(n),d/2)\subset D(4,d)\subset R_n(D_{2r},y)
\quad(n\ge N,\ |y-y_e|<2\Delta). \tag{LC133}
$$

The displayed construction bounds $R_n,R_{n,s}$, their reciprocal
magnitudes, $A_n,\zeta_n$ and the inverse coordinate $S_n$ on
the common domains. Cauchy estimates give uniform bounds for
every fixed order of mixed derivatives on nested smaller domains,
such as $|s|\le3r$, $|y-y_e|\le\Delta$ and
$|\rho-4|\le d/2$ for $S_n$. In particular, the bounded
$V_{n,\delta}$ on $D_{4r}$ also has the immediate mixed bounds
$|\partial_s^j\partial_\delta^\ell V_{n,\delta}|
\le Cj!\ell!r^{-j}\Delta^{-\ell}$ on the same nested domains.

It remains to check that this uniform construction is centered
at the exact finite fold, rather than merely near it. By source
coverage let $s_e=S_n(\rho_e,y_e)$. Differentiating (LC107) twice
at this point gives
$H_{\rho\rho}R_{n,s}^2+H_\rho R_{n,ss}=2s_e$.
Both source derivatives vanish at the actual fold, so $s_e=0$.
The first derivative then gives $\zeta_n(y_e)=0$.
The third derivative gives $h_{3,n}R_{n,s}(0,y_e)^3=2$;
real symmetry and $h_{3,n}<0$ select $R_{n,s}=-k_n$.
The mixed derivative with $H_{\rho y}=-1$ gives
$\zeta_n'(y_e)=-k_n$. Thus (LC108) and every clause of (U)
are supplied by the same exact source construction.

Consequently the fixed-band application (LC120)–(LC125) now
has its common-domain premise discharged in ordinary analysis.
There exist fixed $\delta_0>0$ and $N$ such that every actual
positive real middle-row Jensen node with
$n\ge N$ and $|r_n/t-y_e(n)|\le\delta_0$ satisfies the strict
adjacent-row comparison, and the half $r_n/t\le y_e(n)$ is
zero-free within that band. The band has the stated fixed
original-coordinate overlaps with (LC57) and (LC64).
No numerical starting degree, full-row real-rootedness, total
real-root count, complex-root exclusion, growing hard-edge
control, RH, or strict Robin for every $H>5040$ follows.
The newly supplied interface and its application remain without
Lean certification.

## A growing-height comparison from the unchanged Gamma–zeta source

Keep the original $F(z)=\Xi(\sqrt z)/\xi_0$, $r_n$, $\omega_n$ and
same-source $I_{n,d}$ of (LC49)–(LC51), for $d=-1,0,1$. The existing
compact bulk, fixed fold and outer exclusion are reused. The application
below isolates the exact Gamma factor as the phase and treats the zeta
factor on the original circle. It uses sectorial Stirling and the fixed
Gaussian remainder supplier already used in (LC53)–(LC55); neither generic
result is reproved. It is an ordinary-analysis source application,
without a Lean certificate, numerical starting degree or originality claim.

### A coarse strip bound and the source factor

The additional published supplier is the Euler–Maclaurin representation
[DLMF 25.2.8](https://dlmf.nist.gov/25.2.E8), with $\Re s>0$, $s\ne1$:

$$
\zeta(s)=\sum_{k=1}^N k^{-s}+\frac{N^{1-s}}{s-1}
-s\int_N^\infty\{x\}x^{-s-1}\,dx. \tag{LC134}
$$

On a lower semicircle write $u=\rho e^{-i\vartheta}$,
$0\le\vartheta\le\pi$, $A=\omega_n\sqrt\rho$ and

$$
s=1/2+i\omega_n\sqrt u
=1/2+A\sin(\vartheta/2)+iA\cos(\vartheta/2),
\qquad \sigma=\Re s\ge1/2.
$$

For $A\ge4$ and $\sigma\le2$, one has $|\Im s|\ge A/2$ and
$|s|\le2A$. Take $N=\lceil A\rceil$ in (LC134). The three terms are
bounded by $2\sqrt N$, $2\sqrt N/A$ and $4A N^{-1/2}$, respectively.
For $\sigma\ge2$, the Dirichlet series gives
$|\zeta(s)|\le\zeta(2)<2$. Thus, on this entire original semicircle,

$$
|\zeta(s)|\le C\sqrt A,
\qquad |\zeta(s)-1|\le3\,2^{-\sigma}\quad(\sigma\ge2).
\tag{LC135}
$$

The second bound is the sum–integral bound for the same Dirichlet series.
Neither bound is a reciprocal-zeta estimate, source-zero exclusion in the
critical strip, or RH premise.

Define the unchanged exact factorization

$$
G_n(u)=\frac{s(s-1)}{2\xi_0}\pi^{-s/2}\Gamma(s/2),
\qquad F(r_nu)=G_n(u)\zeta(s),\qquad
h^G_{n,y}(u)=yu+\frac1n\log G_n(u)-\operatorname{Log}u.
\tag{LC136}
$$

A branch for the logarithm is used only on the local saddle neighborhood.
The Gamma-only phase is an estimating interface to the same source;
$F$, the coefficient window and the actual row nodes are not changed.
On the upper semicircle use the conjugate of the lower original-source
integrand, since $F$ has real coefficients. It is unnecessary to assert
that the same right-half-plane Gamma approximation holds on both halves.

### Uniform finite saddles on an expanding parameter interval

There are fixed $Y_0>1$, $\kappa>0$ and $N$ for the parameter interval

$$
Y_0\le y\le Y_n:=\kappa n/\log n,\qquad n\ge N.
\tag{LC137}
$$

The constants may be reduced or increased in the order indicated below.
Put

$$
T_n(y)=\omega_n/\sqrt y,\qquad
\ell_n(y)=\log(T_n(y)/(2\pi)),\qquad
\eta_n(y)=T_n(y)/(4n).
$$

Uniformly on (LC137), (LC49) gives $T_n\ge c\sqrt{n/\log n}$,
$c\log n\le\ell_n\le C\log n$ and
$c/\sqrt y\le\eta_n\ell_n\le C/\sqrt y$. In a fixed disk about
$v=yu=1$, the sectorial Stirling expansion and its analytic derivatives
therefore give the exact saddle equation in the form

$$
u\partial_u h^G_{n,y}=0
\iff
v-1+i\eta_n\sqrt v\bigl(\ell_n+i\pi/2+\tfrac12\operatorname{Log}v\bigr)
+O(1/n)=0. \tag{LC138}
$$

The error and every fixed number of its $v$ derivatives are uniformly
$O(1/n)$ on a smaller fixed disk. Indeed,
$u\partial_u\log G_n=(s-1/2)\log(s/(2\pi))/4+O(1)$ there.
The sector remains separated from the negative real axis, and
$|s|\ge cT_n\to\infty$. The Gamma and elementary factors have no zero
or pole on that disk.

Choose $Y_0$ sufficiently large so that $\eta_n\ell_n$ is uniformly
small. The holomorphic inverse/implicit theorem at $v=1$ supplies a
unique finite lower saddle $u^G_n(y)=v_n(y)/y$ in that fixed disk, with

$$
v_n=1+(\pi/2)\eta_n-i\eta_n\ell_n
+O((\eta_n\ell_n)^2+1/n).
\tag{LC139}
$$

This uses a single uniformly small perturbation of the equation $v-1=0$,
not independent local existence without common bounds. Its derivatives
are bounded on the same disk, so the inverse is obtained on a common
neighborhood, for instance by Rouché and a derivative bound away from zero.
The error is smaller than a fixed fraction of $\eta_n\ell_n$ after
increasing $Y_0,N$. Therefore, with

$$
u^G_n=\rho_n e^{-i\theta_n},\qquad
\rho_n=|u^G_n|,
\qquad
c/y\le\rho_n\le C/y,\qquad
c/\sqrt y\le\theta_n\le C/\sqrt y,
\tag{LC140}
$$

one has $\theta_n>0$. Also $y\rho_n=1+O(y^{-1/2})$.
The actual Gamma-only angular curvature

$$
a^G_n=(u^G_n)^2\partial_u^2 h^G_{n,y}(u^G_n)
=1+O(y^{-1/2}),\qquad \Re a^G_n\ge1/2
\tag{LC141}
$$

is uniformly nondegenerate. These statements concern exact finite saddles;
no limiting-phase saddle is inserted into the original integral.

### Paying the full circle and the local substitution error

Fix a small angular $\beta>0$, then enlarge $Y_0$ so
$\theta_n<\beta/4$. On a fixed complex angular neighborhood of
$|\theta|\le2\beta$, the arguments of $s/2$ stay in a fixed Stirling
sector, including where $\Re s$ becomes negative after crossing the
positive $u$ axis. The Gamma factor has no pole there. With the angular
local phase $\phi^G(\theta)=h^G_{n,y}(\rho_n e^{i\theta})$, every fixed
positive-order derivative of $n^{-1}\log G_n$ is $O(y^{-1/2}+1/n)$.
Consequently, uniformly on this neighborhood, the Gaussian construction
(LC53) has a common disk and analytic inverse with bounded norms.
On the real angular interval the curvature satisfies

$$
\partial_\theta^2\Re\phi^G(\theta)\le-c_0<0
\quad(|\theta|\le2\beta),\qquad
\Re\phi^G(\theta)\le\Re\phi^G(-\theta_n)
-c_1(\theta+\theta_n)^2.
\tag{LC142}
$$

Here $\phi^{G\prime}(-\theta_n)=0$ exactly. The bound follows from
$-y\rho_n\cos\theta$ and the uniform small Gamma derivative correction.
The fixed-angle inverse and its maps need not preserve source zeta
nonvanishing across the axis: they are used only for the Gamma integrand.

On the rest of the lower semicircle, sectorial Stirling gives
$|n^{-1}\log|G_n||\le C y^{-1/2}+C\log n/n$.
The fixed decrease of $y\rho_n\cos\theta$ outside $|\theta|<\beta$
therefore yields a $c_2n$ exponent gap after increasing $Y_0$.
This uses the modulus of the Gamma factor itself, including its
real-frequency exponential attenuation, rather than the positive-kernel
triangle envelope.

For the original-source lower local arc

$$
-\theta_n-\beta\le\theta\le-\theta_n/2,
\tag{LC143}
$$

one has

$$
\Re s=1/2+\omega_n\sqrt{\rho_n}\,|\sin(\theta/2)|
\ge c_3\frac{n}{y\log n}.
\tag{LC144}
$$

The Dirichlet series and its first derivative are uniformly bounded
on this arc after choosing $\kappa$ small enough that (LC144) is at
least four. The polynomial bound (LC135) remains available on its
complement, where no source zeta nonvanishing is required.

The omitted original-source central arc $[-\theta_n/2,0]$ has an
exponent gap $c_5n\theta_n^2\ge c_6n/y$ by (LC142). Its zeta factor
has the polynomial bound (LC135). All other omitted lower arcs have
either this gap or the fixed $c_2n$ gap. Their normalized error is
$O(n^M e^{-c_7n/y})$, including the polynomial zeta bound and
$\sqrt n$ saddle normalization. The normalized $u^{-d}$ amplitudes
$\rho_n^du^{-d}$ have modulus one on the original circle.
Choose the fixed $\kappa$ sufficiently small, then $N$ sufficiently
large, so this relative error is at most $Cn^{-3}$ throughout (LC137).
This is possible because $n/y\ge\kappa^{-1}\log n$.

For the Gamma-only comparison integral, extend (LC143) to the fixed
centered arc $[-\theta_n-\beta,-\theta_n+\beta]$. The added part has
the same $c_6n/y$ gap by (LC142). No zeta approximation is asserted
on that added estimating arc, including its positive-axis crossing.
The fixed Gaussian chart converts the centered Gamma-only arc into
one fixed Gaussian segment and exponentially small connecting arcs
in uniformly interior descent sectors, as in (LC53). This pays the
Gamma comparison integral without applying a fixed-phase theorem
verbatim to an $n$-dependent source phase.

### Keep the exact source half-amplitude at the actual node

Choose $\sqrt{a^G_n}$ with positive real part and set the exact
Gamma Gaussian scale

$$
B^G_n(y)=\frac{\exp(nh^G_{n,y}(u^G_n))}{\sqrt{2\pi n a^G_n}}
\ne0.
\tag{LC145}
$$

The fixed-phase Gaussian supplier, with uniformly bounded normalized
analytic amplitudes and $M=1$, estimates the complete centered
Gamma-only arc by $B^G_n(1+O(1/n))$.
Instead of deleting the local zeta factor, retain the common exact
original-source half-amplitude

$$
\mathscr B_n(y)=\frac1{2\pi}
\int_{-\theta_n-\beta}^{-\theta_n/2}
 e^{n\phi^G(\theta)}
 \zeta(1/2+i\omega_n\sqrt{\rho_n e^{i\theta}})\,d\theta.
\tag{LC146}
$$

It is independently defined from the same source and contour for all
three offsets. Its nonvanishing on the saddle scale is the next
proof obligation; it is not assumed merely because it is named.

Let $Q_n(y)=n/(y\log n)$. Along the source arc (LC143), the
Dirichlet series gives
$|\zeta'(s)|\le C e^{-cQ_n}$, and $|\partial_\theta s|\le C A$.
For example, for $\sigma\ge4$, bound the derivative series by
$2^{-\sigma/2}\sum_{m\ge2}(\log m)m^{-2}$.
Every intermediate point along the real angular segment from the
saddle to the given point retains the same positive real-part floor.
Hence
$|\zeta(s(\theta))-\zeta(s(-\theta_n))|
\le C A e^{-cQ_n}|\theta+\theta_n|$.
The Gaussian first absolute moment from (LC142) is $O(1/n)$, so

$$
\frac{\mathscr B_n}{B^G_n}
=\zeta(s_n^G)+O\!\left(\frac1n+
\frac{A}{\sqrt n}e^{-cQ_n}+n^M e^{-c_7n/y}\right)
=\zeta(s_n^G)+O((\log n)^{-1/2}),
\quad s_n^G=1/2+i\omega_n\sqrt{u_n^G}.
\tag{LC147}
$$

Here $A/\sqrt n\asymp\sqrt{Q_n}/\sqrt{\log n}$ and
$\sqrt{Q_n}e^{-cQ_n}$ is bounded uniformly for $Q_n\ge c/\kappa$.
The final term includes the missing Gamma-only estimating arc.
At the exact saddle the same Dirichlet bound gives
$|\zeta(s_n^G)-1|\le3\,2^{-\Re s_n^G}\le1/4$ after reducing
$\kappa$. Therefore (LC147), for large $n$, supplies
$c|B^G_n|\le|\mathscr B_n|\le C|B^G_n|$. This nonzero lower bound
uses the Euler half-plane, not a critical-line zeta lower bound.

For $d=\pm1$, the lower original-source amplitude is $e^{-id\theta}$
after normalization by $\rho_n^d$. On the real arc,
$|e^{-id(\theta+\theta_n)}-1|\le|\theta+\theta_n|$.
Using (LC142), the bounded zeta series on the same source arc, and
its absolute first Gaussian moment gives the simultaneous exact-source
comparison

$$
\rho_n^d I_{n,d}(y)=2\Re(e^{id\theta_n}\mathscr B_n)+E_{n,d},
\qquad
|E_{n,0}|\le Cn^{-3}|B^G_n|,\qquad
|E_{n,\pm1}|\le Cn^{-1/2}|B^G_n|.
\tag{LC148}
$$

The $d=0$ error is only the complete original-circle complement;
there is no local approximation error for it. The $d=\pm1$ bounds
include both the local amplitude difference and that complement.
The upper contribution is the conjugate of the lower original-source
contribution. No extra zeta branch or unrelated neighboring phase is used.

At every actual positive middle-row node $I_{n,0}(y)=0$, (LC148)
and the independently established lower bound imply

$$
|\Re\mathscr B_n|\le Cn^{-3}|\mathscr B_n|,
\qquad |\Im\mathscr B_n|\ge\tfrac12|\mathscr B_n|.
\tag{LC149}
$$

The opposite neighboring leading terms now have size
$2|\Im\mathscr B_n|\sin\theta_n\asymp|\mathscr B_n|/\sqrt y$.
The two errors are $O(|\mathscr B_n|/\sqrt n)$, smaller by
$O(\sqrt{y/n})=O((\log n)^{-1/2})$ uniformly on (LC137).
Equivalently the same-row exact product identity gives

$$
\frac{I_{n,-1}(y)I_{n,1}(y)}{|\mathscr B_n(y)|^2}
=-4\sin^2\theta_n
+O\!\left(\frac{\sin\theta_n}{\sqrt n}+\frac1n\right)<0.
\tag{LC150}
$$

The powers $\rho_n^{-1}$ and $\rho_n$ cancel. The error divided by
the leading $\sin^2\theta_n\ge c/y$ is
$O(\sqrt{y/n}+y/n)$, which tends to zero uniformly.
Through (LC47) this is the original strict principal comparison
$\mathcal J_n'(t)\mathcal G_n(t)>0$ at every actual positive node
in the growing range. Both neighbors are nonzero; these nodes are
simple and have no indicated adjacent collision.

### Remaining growing source-height range

The moving lower height boundary is

$$
t\ge T_n^{\rm mov}:=\frac{r_n\log n}{\kappa n}
\sim\frac{16n}{\kappa\log n}.
\tag{LC151}
$$

The range joins (LC57) at fixed $y$ and, through the established fixed
fold and outer exclusion, controls every actual positive node with
$t\ge T_n^{\rm mov}$ for sufficiently large degrees. It does not
supply $0<t<T_n^{\rm mov}$ as this boundary tends to infinity.
The fixed-band result (LC30) retains its $\forall R\,\exists N_R$
quantifiers; it cannot cover a moving boundary by relabeling $R$.
At smaller heights the Gamma saddle's real-part displacement need
not stay in the above Euler half-plane, so its local nonzero amplitude
bound is a genuine remaining source obligation.

This application does not count all real roots, exclude complex
roots, supply a numerical starting degree, settle initial degrees or
global common-zero propagation, or prove RH or all-integer strict Robin.
It remains without Lean certification or a mathematical originality claim.

## Counting actual bulk roots without a complete-positive-row premise

Keep the unchanged source, normalization and degree-zero-shift family of
(LC46)–(LC51). The accepted compact-bulk estimates (LC52)–(LC57) are the
input; the original Gamma–zeta contour and Gaussian supplier are not
reproved. This is a source-specific application of those estimates,
Appell differentiation and real sign counting. It supplies neither a new
generic zero-distribution theorem, a literature originality claim nor
Lean certification.

The finite S-transform application (LC44) assumed an unbounded sequence
of entirely positive-root rows. The compact-bulk source estimates allow
a different inference: actual positive roots can be counted in every
fixed compact interval inside the limiting support, without assuming
that any complete row is real-rooted.

### Exact phase variation and the derivative at actual nodes

Fix $Y=[a,b]\subset(1/4,\infty)$. Use the exact finite lower saddle
$u_n(y)$, curvature $a_n(y)$ and common nonzero amplitude $B_n(y)$
of (LC52)–(LC55). Choose a continuous phase $\Theta_n$ with
$B_n(y)=|B_n(y)|e^{i\Theta_n(y)}$ on $Y$.

The same source's analytic derivative bounds and saddle
nondegeneracy give $u_n'(y)=-1/h_{n,y}''(u_n(y))$ and uniformly
bounded $u_n',a_n',a_n'/a_n$ on this fixed interval. These are
obtained by differentiating the exact saddle equation; no derivative
of the remainder in (LC55) is used. Since $\partial_yh_{n,y}(u)=u$
and $\partial_uh_{n,y}(u_n)=0$, the amplitude in (LC54) has

$$
\Theta_n'(y)
=n\Im u_n(y)-\tfrac12\Im\frac{a_n'(y)}{a_n(y)},
\qquad
\frac{\Theta_n'(y)}n\longrightarrow
-\frac{\sqrt{4y-1}}{2y^2}
\quad\text{uniformly on }Y.
\tag{LC152}
$$

In particular, $\Theta_n$ is strictly decreasing for sufficiently
large $n$, with a derivative bounded away from zero after division
by $n$. The continuous branch's additive multiple of $2\pi$ has no
effect on any phase difference below.

Reuse exact Appell differentiation, equivalently differentiating
(LC51) on a fixed Cauchy circle, to obtain
$\partial_y I_{n,0}(y)=nI_{n,-1}(y)$. Formula (LC55), with its
absolute error and the same $B_n,u_n$, gives

$$
\frac{I_{n,0}(y)}{2|B_n(y)|}
=\cos\Theta_n(y)+O_Y(n^{-1}),
\qquad
\frac{\partial_y I_{n,0}(y)}{2n|B_n(y)|}
=\Re u_n\cos\Theta_n-\Im u_n\sin\Theta_n+O_Y(n^{-1}).
\tag{LC153}
$$

At every actual real zero $I_{n,0}(y)=0$ in $Y$,
$|\cos\Theta_n(y)|\le C_Y/n$. Its phase is within $O_Y(n^{-1})$
of a unique $\pi/2+k\pi$. Since $-\Im u_n\ge c_Y>0$,

$$
\operatorname{sign}\bigl(\partial_y I_{n,0}(y)\bigr)
=\operatorname{sign}\bigl(\sin\Theta_n(y)\bigr),
\qquad \partial_y I_{n,0}(y)\ne0.
\tag{LC154}
$$

These statements are at actual coefficient zeros, without replacing
them by zeros of a leading cosine or assuming simplicity beforehand.

### One actual root in each complete phase interval

Consider a complete phase interval
$[k\pi,(k+1)\pi]\subset\Theta_n(Y)$. Strict monotonicity supplies
its two actual $y$ endpoints. By (LC153), the two endpoint values of
$I_{n,0}$ have opposite signs for large $n$, so there is a real root
between them. Every root in this interval has its phase near the
same midpoint and, by (LC154), its derivative has the same nonzero
sign. There is at most one such root: successive simple zeros of
a real differentiable function have alternating crossing directions.
Here $I_{n,0}$ is a nonzero polynomial in $y$, up to a positive
constant, so it has finitely many zeros. Consequently there is
exactly one root per complete phase interval. Each of the two
possibly incomplete endpoint phase intervals contains at most one.

Let $N_n(Y)$ count actual zeros with $r_n/t\in Y$, including
multiplicity. All these bulk zeros are simple by (LC154).
Endpoint conventions change the count by at most two. Thus

$$
N_n(Y)=\frac{\Theta_n(a)-\Theta_n(b)}\pi+O(1),
\qquad
\frac{N_n(Y)}n\longrightarrow
\int_a^b\frac{\sqrt{4y-1}}{2\pi y^2}\,dy.
\tag{LC155}
$$

The $O(1)$ counting discrepancy is independent of $n$ for fixed $Y$;
it is not a rate for the phase convergence in (LC152).

For any fixed $0<\alpha<\beta<4$, put
$Y=[1/\beta,1/\alpha]$. The actual-source correspondence (LC46)
and the substitution $x=1/y$ give

$$
\frac1n\#\{t>0:\mathcal J_n(t)=0,
                  \alpha\le t/r_n\le\beta\}
\longrightarrow
\int_\alpha^\beta\frac1{2\pi}\sqrt{\frac{4-x}{x}}\,dx.
\tag{LC156}
$$

This holds along every sufficiently large degree, rather than only
along a hypothetical complete-positive-root subsequence. It counts
actual simple positive roots in the displayed compact bulk interval.

### What the count supplies, and what it leaves open

The density in (LC156) is the same probability density of
$\mathrm{MP}_1$ in (LC44). Let $N_n^+$ denote the total number of
positive real roots of $\mathcal J_n$, with multiplicities. Because
$a_n>0$, the polynomial has degree $n$. Also
$\mathcal J_n(t)>0$ for every $t\le0$, so it has no nonpositive
real roots. The lower count in (LC156), followed by
$\alpha\downarrow0$, $\beta\uparrow4$, and the degree upper bound
$N_n^+\le n$, yields

$$
\frac{N_n^+}{n}\longrightarrow1,
\qquad n-N_n^+=o(n).
\tag{LC157}
$$

Thus the number of nonreal roots is $o(n)$, without excluding any
individual nonreal root. No numerical starting degree or quantitative
rate is supplied.

Equations (LC156)–(LC157) also give weak convergence to
$\mathrm{MP}_1$ of the empirical measure of all $n$ complex roots,
counting multiplicities and viewing this real limiting measure on
$\mathbb C$. Explicitly, with the sum over all actual complex roots,

$$
\mu_n=\frac1n\sum_{\mathcal J_n(z)=0}\delta_{z/r_n}
\ \Longrightarrow\ \mathrm{MP}_1.
\tag{LC158}
$$

Indeed the positive-root measure has the stated counts
on every compact subinterval of $(0,4)$ and total mass tending to one;
the remaining roots carry mass $o(1)$. Test bounded continuous
functions first on $[\alpha,\beta]$, then use the degree bound to
make the mass of its complement arbitrarily small. This does not
supply convergence of unbounded moments, exclude complex outliers,
or put every root on the real line.

The all-positive-subsequence premise is unnecessary for this weak
law, because the present source-specific contour input supplies
actual real-root counts. The earlier conditional finite S-transform
application remains within its stated hypotheses and is not reproved.
An $o(n)$ defect can still contain nonreal roots for arbitrarily large
$n$; their mass can disappear from a weak limit. The result therefore
does not prove RH or strict Robin for all $H>5040$, settle the
uniform actual-node comparison in $0<t<T_n^{\rm mov}$, close initial
degrees or global common-zero propagation, or localize every nonreal
root. These are still full-criterion obligations.

## Nonreal-root defect and the actual critical-value word

Reuse the unchanged coefficient source, its positive coefficients,
(LC46)–(LC47), the actual normalized reflection $q_n$ and the exact
primitive/constant identity in
[SourceJensenIntegralExtension](../../Blueprint/D5/S3/Zeros/Jensen/SourceJensenIntegralExtension.md).
Classical Rolle counting with multiplicity and root counting between
real critical points are used as suppliers; no new generic Sturm,
Rolle or polynomial-root theorem is asserted. The application below
tracks the actual source row, even when that row is not entirely real.
It has no Lean certificate or literature originality claim.

[Craven–Csordas, *Jensen polynomials and the Turán and Laguerre
inequalities*](https://doi.org/10.2140/pjm.1989.136.241), Theorem 2.5
(iii)–(v), printed pp.248–249, already provides the finite-tower strict
neighboring-node criterion. It requires the comparisons at all preceding
rows; it does not make one isolated comparison a full-root-count proof.
[Craven–Csordas, *Complex zero decreasing sequences*](https://doi.org/10.4310/maa.1995.v2.n4.a4),
Corollary 3.2 in the [author archive](https://math.hawaii.edu/~tom/mathfiles/zds.pdf),
PDF p.15, with the identity sequence, multiplication by $n!$ and
positive variable rescaling, supplies the unchanged finite Jensen
multipliers $(n)_{\underline k}/n^k$ for $k\le n$ and zero afterward.
These are reused published suppliers. The ledger below only connects
classical critical-value counting to the actual mixed rows and the
already obtained $o(n)$ count; it introduces no new Jensen criterion or
complex-zero-decreasing theorem.

### A monotone integer that a weak root law cannot eliminate

For $n\ge1$ put

$$
\alpha_n=\frac{n}{n+1},\qquad
q_n(x)=x^n\mathcal J_n(1/x),\qquad
q_{n+1}'(x)=(n+1)\alpha_n^n q_n(x/\alpha_n).
\tag{LC159}
$$

The expression at zero is its polynomial continuation, not division
by zero. Source normalization $a_0=1$ makes $q_n$ monic of degree $n$;
$q_n(0)=\beta_n=(-1)^n n!a_n/n^n\ne0$. Coefficient positivity
excludes nonpositive real roots. The reflection identifies positive
roots and multiplicities with those of $\mathcal J_n$.

Write $N_n^+$ for the number of real positive roots with multiplicity
and $\Delta_n=n-N_n^+$ for the number of nonreal roots. Rolle's theorem
with multiplicity gives at least $N_{n+1}^+-1$ real roots of
$q_{n+1}'$ whenever $N_{n+1}^+\ge1$. The exact positive scaling in
(LC159) identifies its real-root count with $N_n^+$. If
$N_{n+1}^+=0$ the resulting bound is automatic. Hence

$$
N_{n+1}^+\le N_n^++1,\qquad
0\le\Delta_n\le\Delta_{n+1},\qquad
\Delta_n\in2\mathbb Z_{\ge0}.
\tag{LC160}
$$

Evenness follows from complex conjugate pairing, counted with
multiplicity. Thus a nonreal-root defect cannot disappear at a later
degree of this exact derivative tower. This is a count, not a claim
that individual nonreal roots follow specified trajectories.

By (LC157), $\Delta_n=o(n)$ nonetheless. A nondecreasing even integer
sequence can remain positive while its ratio to $n$ vanishes, so these
two conclusions do not force $\Delta_n=0$.

### The exact ledger includes multiple critical points and zero values

List all distinct positive real roots of $q_n$ as
$\lambda_1<\cdots<\lambda_k$, with multiplicities $m_i\ge1$.
The list may be empty. Then $\sum_i m_i=N_n^+$ and, by (LC159),
all real critical points of $q_{n+1}$ are
$c_i=\alpha_n\lambda_i$, with the same derivative multiplicities $m_i$.
Set

$$
v_i=q_{n+1}(c_i),\qquad
s_i=\operatorname{sign}(v_i),\qquad
s_0=(-1)^{n+1},\qquad s_{k+1}=1.
$$

The two end signs are the actual constant's sign at zero and the
monic polynomial's sign at positive infinity. Define
$C_n=\#\{0\le i\le k:s_i s_{i+1}<0\}$, and
$Z_n=\{i:1\le i\le k,\ v_i=0\}$.

Between consecutive real critical points the derivative is nonzero,
so the polynomial is strictly monotone. Such an open interval has
exactly one root when its two nonzero end signs are opposite and
none otherwise. A zero critical value instead gives a root exactly
at $c_i$, with multiplicity $m_i+1$, by the local order relation
between a polynomial and its derivative. These roots are not counted
again in the open intervals. Consequently the actual-source ledger is

$$
N_{n+1}^+
=C_n+\sum_{i\in Z_n}(m_i+1),\qquad
\Delta_{n+1}-\Delta_n
=1+\sum_{i=1}^k m_i-C_n-\sum_{i\in Z_n}(m_i+1).
\tag{LC161}
$$

This includes stationary inflections, repeated previous-row real roots
and common zeros. When $k=0$, the derivative has no real zero; the end
signs give exactly one real root, since then $n$ is even, and the defect
is unchanged. Adjacent critical points cannot both have zero values,
because the polynomial is strictly monotone between them. No assertion
that such degeneracies occur for the actual source is made.

The quantities on the right are previous-row real critical nodes,
source critical values and multiplicities, independently of any
assumed root count of the target row. They still require certification;
the formula is not a uniform estimate or an efficient root algorithm.

### Simple nonzero critical values: wrong actual nodes are isolated

Suppose for this degree that all real roots of $q_n$ are simple and
all $v_i$ are nonzero. No assumption is imposed on its nonreal roots.
Now $k=N_n^+$ and $n-k$ is even. The desired alternating critical
sign is $(-1)^{n+1-i}$. Define a bit $\varepsilon_i$ by

$$
\varepsilon_i=0\ \Longleftrightarrow\
\operatorname{sign}(v_i)=(-1)^{n+1-i},\qquad
\varepsilon_0=\varepsilon_{k+1}=0.
$$

Consecutive actual end signs differ exactly when the consecutive bits
are equal. Each maximal run of $1$ bits has two transitions, because
the two endpoint bits are zero. If $b_n$ counts these maximal runs,
(LC161) therefore becomes

$$
\Delta_{n+1}-\Delta_n
=\#\{0\le i\le k:\varepsilon_i\ne\varepsilon_{i+1}\}
=2b_n.
\tag{LC162}
$$

The binary-word identity alone allows longer runs, but actual critical
values forbid adjacent wrong bits. Put
$\tau_i=\operatorname{sign}q_n'(\lambda_i)=(-1)^{k-i}$.
On $(c_i,c_{i+1})$ the derivative of $q_{n+1}$ has this sign, so
$\tau_i(v_{i+1}-v_i)>0$. Two wrong bits would instead give
$\operatorname{sign}v_i=\tau_i$ and
$\operatorname{sign}v_{i+1}=-\tau_i$, a contradiction.
Every realizable wrong run is therefore a singleton:
$b_n=\#\{i:\varepsilon_i=1\}$.
Under the displayed simple/nonzero assumptions, each wrong actual
critical node contributes one conjugate pair to the defect increase.
This assigns no trajectories or locations to those roots. Zero critical
values and multiplicities use (LC161), rather than being silently
assigned bits in (LC162).

At the original actual node $t_i=1/\lambda_i$, reuse the same source's
adjacent identity. The exact quantities are

$$
q_n'(\lambda_i)=-\lambda_i^{n-2}\mathcal J_n'(t_i),\qquad
v_i=\frac{\alpha_n^{n+1}}n\lambda_i^n\mathcal G_n(t_i),\qquad
q_n'(\lambda_i)v_i
=-\frac{\alpha_n^{n+1}}n\lambda_i^{2n-2}
       \mathcal J_n'(t_i)\mathcal G_n(t_i).
\tag{LC163}
$$

The sign of $q_n'(\lambda_i)$ is $(-1)^{k-i}$; the nonreal conjugate
factors are positive on the real axis. Because $k\equiv n\pmod2$,
$\varepsilon_i=0$ is exactly the already prescribed strict principal
comparison $\mathcal J_n'(t_i)\mathcal G_n(t_i)>0$.
This correspondence uses every actual real root, not a complete
$n$-node arrow matrix. That full arrow representation's original
complete-real-critical-node hypothesis is not supplied by this ledger.

### Defect births are sparse, and their witnesses are in the unpaid range

The unconditional count (LC160), evenness and (LC157) give

$$
\#\{1\le n\le M:\Delta_{n+1}>\Delta_n\}
\le\frac{\Delta_{M+1}-\Delta_1}{2}
=o(M).
\tag{LC164}
$$

This conclusion needs no simplicity or nonzero-critical-value
assumption. It bounds the number of degrees at which the count
increases; it neither proves that their number is finite nor rules
out a single increase.

If the strict original principal comparison holds at every actual
positive $\mathcal J_n$ node in one degree, (LC163) makes all the real
critical nodes simple with nonzero values and every bit zero.
Equation (LC162) then gives $\Delta_{n+1}=\Delta_n$.

For each fixed $R>0$, (LC30) pays this strict comparison at
$0<t\le R$ for all sufficiently large $n$; (LC151) pays it at
$t\ge T_n^{\rm mov}$. Thus, for all sufficiently large $n$ depending
on $R$, an increase in the defect requires an actual positive node
in the uncovered interval

$$
R<t<T_n^{\rm mov}=\frac{r_n\log n}{\kappa n}
\quad\text{at which}\quad
\mathcal J_n'(t)\mathcal G_n(t)\le0.
\tag{LC165}
$$

The non-strict failure includes repeated real nodes or a zero adjacent
value; neither is assumed absent. A failure of the strict comparison
does not by itself imply a defect increase in a degenerate step;
(LC161) gives that step's exact count.

The literature's existing finite-degree coverage supplies
$\Delta_n=0$ for $n\le9\cdot10^{24}$ under the actual coefficient
correspondence in
[the Jensen supplier](../Zeros/osullivan2021modifiedjensen.md#known-finite-degree-coverage-from-verified-zero-height).
Eliminating every later increase would preserve zero defect at every
degree and pay the classical Jensen/RH criterion. The sparse-degree
bound and the localization of a possible witness do not eliminate
those increases. No degree threshold for the new comparisons has
been placed inside that finite verified range. The uniform lower-range comparison and individual
complex-root exclusion remain unresolved.

## A no-separation source capture bound and its finite-degree obstruction

Keep the same entire source $F(z)=\Xi(\sqrt z)/\xi_0$, $F(0)=1$,
positive coefficients $a_k$, zero coefficient shift and finite Jensen
multipliers of (LC17) and (LC46). Reuse the already checked
Craven–Csordas finite-tower criterion and complex-zero-decreasing
supplier cited above, rather than introduce another generic Jensen or
root-count theorem. The additional published supplier is Matthew Buck,
[*Integer points of meromorphic functions*](https://doi.org/10.1017/S0013091513000436),
Lemma 2.4, equation (2.2), and Remark 2.3, printed pp.369–370.
The source-specific application below has no Lean certification or
literature originality claim.

The fixed-real-cluster interface (LC27) uses a chosen isolation radius
and an unevaluated positive source floor on its circle. The bound here
instead captures nonreal source clusters, without separating their
individual zeros, using only positive-axis source upper bounds. It does
not replace the real-cluster Hermite margins or prove the low-range
strict comparison.

### Exact finite Jensen error and the published exceptional-disc floor

Put

$$
G(x)=F(-x)=\sum_{k\ge0}a_kx^k
=\frac{\xi(1/2+\sqrt x)}{\xi_0},\qquad x\ge0,
\qquad
\max_{|z|\le x}|F(z)|=G(x).
\tag{LC166}
$$

The maximum follows from coefficient positivity and equality at $z=-x$.
For $R\ge1$, the complex triangle-inequality version of the existing
(LC17) gives the same finite-multiplier error; the ordinary Cauchy
second-derivative bound on the circle of radius $2R$ centred at $2R$
then gives

$$
\sup_{|z|\le2R}|\mathcal J_n(z)-F(z)|
\le\frac{(2R)^2G''(2R)}{2n}
\le\frac{G(4R)}n.
\tag{LC167}
$$

This uses the unchanged finite weights, including their zero tail at
$k>n$; it is not an error estimate for a shifted coefficient source.

Let $0<h\le R$ and set

$$
K(R,h)=6+\frac{\log(384R/h)}{\log2},\qquad
\mathcal N(R,h)
=\left\lfloor G(4R)G(8R)^{K(R,h)}\right\rfloor+1.
\tag{LC168}
$$

Use the standard Nevanlinna normalization
$T(r,u)=m(r,u)+N(r,u)$, with the proximity average of $\log^+|u|$.
Apply Buck's lemma to $u=1/F$, $s=R$, $m=0$ and
$\epsilon=h/(384R)$. These satisfy $s\ge1$ and $0<\epsilon\le1$;
$1/F$ is meromorphic on the required disk. Since $F(0)=1$, the
classical Jensen/first-main-theorem identity has zero additive constant:

$$
T(8R,1/F)=T(8R,F)\le\log G(8R).
\tag{LC169}
$$

Thus there is a finite union $U$ of open discs of total radius at most
$24\epsilon R=h/16$, outside which, for $|z|\le2R$,

$$
|F(z)|\ge G(8R)^{-K(R,h)}>0.
\tag{LC170}
$$

Every source zero in this region lies inside $U$. By the merging rule
in Buck's Remark 2.3, intersecting discs can be replaced by disjoint
open discs without increasing the total radius. Enlarging their union
retains (LC170) on its complement. No lower bound for $|\zeta|$ on a
critical-line or critical-strip contour is assumed.

### Joint capture with multiplicity, including arbitrarily close zeros

Write
$\Omega(R,h)=\{z:|z|\le R,\ |\Im z|\ge h\}$ and let
$\nu_P(E)$ count zeros of $P$ in $E$, with multiplicity.
Select the merged discs containing the source zeros in $\Omega(R,h)$.
Each selected disc has radius at most $h/16$. Every point of it is
within $h/8$ of a source zero it contains, and hence belongs to
$\Omega(R+h/8,7h/8)$; its closure lies in $|z|<2R$ and avoids the
real axis. Its boundary is outside $U$ and satisfies (LC170).

For every integer $n\ge\mathcal N(R,h)$, the definition of the floor
in (LC168) makes
$G(4R)/n<G(8R)^{-K(R,h)}$. Equations (LC167) and (LC170) therefore
supply the strict boundary inequality for the classical Rouché theorem
on each selected disc. The two functions have exactly the same zero
count in each one. In particular,

$$
\nu_{\mathcal J_n}\bigl(\Omega(R+h/8,7h/8)\bigr)
\ge\nu_F\bigl(\Omega(R,h)\bigr),
\qquad n\ge\mathcal N(R,h).
\tag{LC171}
$$

Multiplicity and close zero clusters are retained together inside a
disc; there is no minimum source-zero spacing or simple-zero premise.
Additional polynomial zeros outside the selected discs are not
controlled. In particular, this is a forward capture statement,
not a converse location statement for every nonreal polynomial zero.

The source upper-growth estimate already used after (LC50), with
$x=\sqrt{8R}$, gives

$$
\log\mathcal N(R,h)
=O\!\left(\sqrt R\log(R+2)\,[1+\log(R/h)]\right).
\tag{LC172}
$$

No new Stirling theorem or source asymptotic is needed. For every fixed
$A\ge0$, if $R_n\to\infty$, $h_n=R_n^{-A}$ and

$$
R_n=o\!\left(\frac{(\log n)^2}{(\log\log n)^4}\right),
\tag{LC173}
$$

then $\log\mathcal N(R_n,h_n)=o(\log n)$, so (LC171) eventually
applies jointly at $(n,R_n,h_n)$. This range does not reach the moving
actual-node boundary (LC151), and it controls no strict signs in real
zero clusters or in the thinner band $|\Im z|<h_n$.

### An off-line source zero forces a bounded-degree defect birth

Suppose, conditionally, that
$\tau=T+i\eta$, $T>0$, $0<|\eta|<1/2$, is a zero of $\Xi$.
It corresponds to a zeta zero $1/2-\eta+iT$. For the actual source,
$z_0=\tau^2$ and its conjugate are distinct nonreal zeros. Take

$$
R=\max\{1,T^2+\eta^2\},\qquad h=2T|\eta|,
\qquad 0<h\le R.
\tag{LC174}
$$

Equation (LC171) gives $\Delta_n\ge2$ for every
$n\ge\mathcal N(R,h)$, with $\Delta_n$ as in (LC160).
Since $\Delta_1=0$ and this integer defect is nondecreasing, its first
increase exists. Define

$$
b_\Delta=\min\{m\ge1:\Delta_{m+1}>\Delta_m\},
\qquad b_\Delta\le\mathcal N(R,h)-1.
\tag{LC175}
$$

The already established critical-value ledger implies that at this
actual degree there is a positive $\mathcal J_{b_\Delta}$ node with
$\mathcal J_{b_\Delta}'(t)\mathcal G_{b_\Delta}(t)\le0$; otherwise
all strict comparisons would preserve its defect. This implication
allows a repeated node or a zero critical value. It does not assert
that the integer step must pass through a multiple root. Nor does it
identify this real witness as a trajectory ancestor of the captured
complex zero, or imply $t\asymp T^2$.

If this degree is beyond the existing fixed-band and moving-range
thresholds, (LC165) places its witness between each already paid fixed
$R_0$ and $T_{b_\Delta}^{\rm mov}$. There is no numerical threshold
placing that condition inside the literature's finite verified range.
The earlier strict-comparison criterion can separately bound the first
strict failure, which can precede a defect increase in a degenerate
step; the two notions are not silently identified.

Conversely, a certified zero defect through a degree $D$ excludes
source zeros in any $\Omega(R,h)$ with $\mathcal N(R,h)\le D$.
This is a conditional certificate-consumption rule, not an extension
of the existing numerical verified range. The dependence on distance
from the real axis is explicit; no source-zero separation constant is
hidden in it.

The finite-source capture and its finite-degree obstruction do not
exclude a hypothetical off-line zero. They leave open the uniform
actual-node comparison in $0<t<T_n^{\rm mov}$, individual nonreal-root
exclusion, RH and strict Robin for every integer $H>5040$. The new
application remains ordinary analysis without Lean certification or
an originality assertion.

## Local source-relative error and polynomial conditional capture

Keep the original $F$, $\mathcal J_n$, positive $a_k$ and zero
coefficient shift. Reuse the exact Cauchy/Appell interface, the fixed
Gaussian estimates and sectorial Stirling already used in this note.
The Euler–Maclaurin supplier (LC134), the checked functional equation
[DLMF 25.4.2](https://dlmf.nist.gov/25.4.E2), Buck's Lemmas 2.1 and 2.4
and disc-merging rule, Titchmarsh's Theorem 9.6(A), and the
[DLMF digamma expansion 5.11.2](https://dlmf.nist.gov/5.11.E2) are
the published inputs. No generic saddle, Gaussian, Cartan or
zero-count theorem is reproved. This is an ordinary
source application, without Lean certification or an originality claim.

The global error in (LC167) ignores the original source's Gamma
attenuation near a high real frequency. The local estimate below keeps
that attenuation and a contour-specific relative source bound, with a
separate payment for the remote circle. It improves a conditional detection bound, not the all-node strict sign
criterion or a numerical zero verification.

### Two exact contour moments before any estimate

For $n\ge1$ and complex $t$, put

$$
\mathcal K_n(\theta)=\frac{n!}{2\pi n^n}
             e^{ne^{i\theta}-in\theta},\qquad
\mathcal J_n(t)=\int_{-\pi}^{\pi}
             \mathcal K_n(\theta)F(te^{i\theta})\,d\theta,
\qquad
\int_{-\pi}^{\pi}\mathcal K_n=1,
\qquad
\int_{-\pi}^{\pi}\mathcal K_n(e^{i\theta}-1)=0.
\tag{LC176}
$$

The first formula is the existing coefficient integral on $|v|=n$.
The last two identities take the constant and linear coefficient
moments of that same integral. They are exact, including the finite
Jensen truncation; no shifted source or approximate Gaussian measure
is substituted.

For $t\ne0$, $0<r\le|t|$, set
$M_t(r)=\max_{|z-t|\le r}|F(z)|$. Subtract
$F(t)+tF'(t)(e^{i\theta}-1)$ using both exact moments.
On $|\theta|\le r/(2|t|)$, the ordinary Cauchy Taylor bound gives
remainder at most $2M_t(r)|t|^2\theta^2/r^2$.
The already used fixed Gaussian norm bounds for this phase give
$\int|\mathcal K_n|\theta^2\le C/n$ and remote mass at most
$C\sqrt n\exp(-cnr^2/|t|^2)$. These follow with the same Stirling
normalization and fixed real-circle decrease; no moving source phase
is used. On the remote arc retain the exact source maximum (LC166)
and the Cauchy first-derivative bound. Thus the actual source has

$$
|\mathcal J_n(t)-F(t)|
\le \frac{CM_t(r)|t|^2}{nr^2}
+C\sqrt n e^{-cnr^2/|t|^2}
       \left[G(|t|)+M_t(r)\left(1+\frac{|t|}r\right)\right].
\tag{LC177}
$$

Here and below positive constants are universal for the fixed source
and fixed windows, independent of degree, height, off-line distance,
source multiplicities and source-zero spacings. Their numerical
values are not certified in this application.

### Uniform fixed-window bounds from existing source suppliers

Let $T\ge32$, $Q=T+2$ and $E_T=e^{-\pi T/4}$.
For $\Re s\ge1/2$ with a bounded real part and $|\Im s|\ge16$,
the calculation from (LC134), now with $N=\lceil|\Im s|\rceil$,
gives $|\zeta(s)|\le C\sqrt{1+|\Im s|}$; for $\Re s\ge2$ the
Dirichlet series gives the stronger constant bound. For $\Re s<1/2$
use the checked functional equation and sectorial Stirling to obtain
$|\chi(s)|\le C(1+|\Im s|)^{1/2-\Re s}$. Applying the same
positive-half-plane estimate to $1-s$ gives the coarse uniform result

$$
|\zeta(s)|\le C Q^{15}
\quad\left(-14\le\Re s\le18,\quad |\Im s-T|\le16\right).
\tag{LC178}
$$

This is a parameter application of (LC134) and the functional equation,
not an interpolation of pointwise fixed-$\sigma$ asymptotics. In
particular, DLMF 25.9.1's fixed-$\sigma$ convention is not used as a
uniform-strip theorem.

Write the exact Gamma factor as

$$
\mathcal A(s)=\frac{s(s-1)}{2\xi_0}\pi^{-s/2}\Gamma(s/2),
\qquad
\Phi(s)=-(s-1/2)^2,
\qquad F(\Phi(s))=\mathcal A(s)\zeta(s)=\xi(s)/\xi_0.
\tag{LC179}
$$

The last equality is the even entire power-series identity, requiring
no global square-root branch. The existing Stirling supplier on the
fixed window $|s-(1/2+iT)|\le2$ gives
$|\mathcal A(s)|\asymp E_TQ^{\Re s/2+3/2}$.
In particular its upper bound is $CE_TQ^3$, and its lower bound on
$|s-(1/2+iT)|\le1$ is $cE_T$. It has neither a zero nor a pole
in these high windows.

### Euler-anchored floor, zero count and chosen contour clearance

Suppose conditionally that
$\rho=1/2-\eta+iT$ is a zeta zero, with
$T\ge32$ and $0<|\eta|<1/2$. Set $L=\log Q$ and
$B_\eta=1+\log(1/|\eta|)$.
Normalize the auxiliary observation
$p_T(w)=\zeta(2+iT+w)/\zeta(2+iT)$.
The Euler product gives
$1/\zeta(2)\le|\zeta(2+iT)|\le\zeta(2)<2$.
This normalization does not replace $F$ in $\mathcal J_n$.
The disk $|w|\le16$ avoids the zeta pole, $p_T(0)=1$, and
(LC178) provides a universal $C_Z\ge1$ such that, with
$V_T=C_ZQ^{15}$,

$$
T(16,1/p_T)=T(16,p_T)\le\log V_T,
\qquad
1\le m_T\le n(4,1/p_T)\le\frac{\log V_T}{\log4}=O(L).
\tag{LC180}
$$

Here $T(r,\cdot)$ is the Nevanlinna characteristic, and
$m_T$ counts all nontrivial zeros with $|\Im\rho'-T|\le2$,
with multiplicity. They lie in $|w|<4$ since $0<\Re\rho'<1$.
The count bound is the existing Jensen inequality, also given in
Buck's Lemma 2.1 applied to $1/p_T$ with outer radius $16$,
inner radius $4$ and $p_T(0)=1$. Here $n(r,u)$ counts poles
of $u$ with multiplicity, so the reciprocal counts the source zeros. The lower count follows from the conditional target zero.
No new Riemann--von Mangoldt estimate is proved.

Apply Buck's Lemma 2.4 to $1/p_T$ at scale $2$, with $m=0$ and
$\epsilon=|\eta|/3072$. Put

$$
K_\eta=6+\frac{\log(3072/|\eta|)}{\log2},\qquad
 d=\frac{|\eta|}{64m_T}.
\tag{LC181}
$$

Its exceptional open discs have total radius at most $|\eta|/64$.
Outside them, for $|w|\le4$, one has
$|\zeta(2+iT+w)|\ge cV_T^{-K_\eta}$.
Add a disc of radius $d$ about each distinct zero counted by $m_T$.
Their total radii are at most $|\eta|/64$ even with multiplicities.
Merge the complete finite union by Buck's rule, without increasing
its total radius. Its complement retains both the lower floor and
clearance at least $d$ from every counted zero.

Let $D$ be the resulting open disc containing the target $\rho$.
Its radius is at most $|\eta|/32$, so its closure is within
$|\eta|/16$ of $\rho$, inside $|s-(1/2+iT)|<1$, and away from
the critical line. Its boundary lies outside the enlarged union.
Consequently

$$
|F(\Phi(s))|\ge cE_TV_T^{-K_\eta},\qquad
\operatorname{dist}\bigl(s,\{\rho':|\Im\rho'-T|\le2\}\bigr)\ge d,
\quad s\in\partial D.
\tag{LC182}
$$

The distance is created by the chosen contour. It is not a minimum
spacing between source zeros. Close zeros and their multiplicities
may remain together inside $D$.

### Reuse the published local logarithmic derivative

The additional classical supplier is E. C. Titchmarsh,
[*The Theory of the Riemann Zeta-Function*, second edition, revised
by D. R. Heath-Brown](https://sites.math.rutgers.edu/~zeilberg/EM18/TitchmarshZeta.pdf),
Theorem 9.6(A), equation (9.6.1), printed p.217 (PDF page 113).
It gives, uniformly for $-1\le\Re s\le2$ away from the zeros,

$$
\frac{\zeta'}{\zeta}(s)
=\sum_{|\Im\rho'-\Im s|\le1}\frac1{s-\rho'}+O(\log\Im s).
\tag{LC183}
$$

This is an unconditional local formula, with actual multiplicities;
no RH premise or replacement logarithmic-derivative proof is used.
The inspected second-edition PDF has SHA-256
`ee495ba7e6b7af4722317baa79087881c16f648cb8af72843eb869c7497a03d0`.
The strict versus non-strict ordinate cutoff makes no difference
here: its endpoint terms are bounded and there are $O(L)$ of them.

For $s\in\partial D$, the disc $|u-s|\le d/4$ has clearance
at least $3d/4$ from each counted zero. It stays in the stated strip
and near height $T$; every zero in the local sum belongs to the count
$m_T$. Equations (LC180)--(LC183) therefore give
$|\zeta'/\zeta(u)|\le C L^2/|\eta|$ on that disc.
The sectorial digamma expansion DLMF 5.11.2, together with the
explicit factors in (LC179), gives
$|\mathcal A'/\mathcal A(u)|\le CL$ there; its sector stays
a fixed distance from the negative real axis.

Choose a universal $a>0$ sufficiently small. The radius
$a|\eta|/L^2$ is at most $d/4$, by (LC180).
Integrate the logarithmic derivative of the nonzero function
$F(\Phi(u))=\mathcal A(u)\zeta(u)$ along segments in this disc.
Its modulus is at most $2|F(\Phi(s))|$ on the smaller chosen disc.
For $t=\Phi(s)$, $|t|\asymp Q^2$; the local square-root inverse
of $\Phi$ sends a $t$-disc of radius
$r_t=a_0T|\eta|/L^2$, with another fixed sufficiently small
$a_0>0$, into that chosen $s$-disc. Thus

$$
r_t=\frac{a_0T|\eta|}{L^2},\qquad
M_t(r_t)\le2|F(t)|,\qquad s\in\partial D.
\tag{LC184}
$$

This is a boundary-relative bound on the unchanged source. It is
not obtained by dividing an absolute Taylor error by an unproved
zero-free-strip lower bound.

### Pay every remote arc and dominate uniformly in height and distance

Insert (LC184) into the exact contour estimate (LC177).
Retain $G(|t|)\le\exp(CQL)$ from the previously used source-growth
supplier on the remote arc, and divide by the independent floor
(LC182). The factor $E_T^{-1}$ and the remote subtraction budget
$1+|t|/r_t$ are absorbed into the displayed exponent. Uniformly on
$\partial D$ this gives

$$
\frac{|\mathcal J_n(t)-F(t)|}{|F(t)|}
\le\frac{CQ^2L^4}{n|\eta|^2}
+C\sqrt n\exp\!\left[
-\frac{cn|\eta|^2}{Q^2L^4}+CQL+CK_\eta\log V_T\right].
\tag{LC185}
$$

Take one sufficiently large universal $C_*$ and set

$$
\mathcal N_*(T,\eta)
=\left\lceil C_*Q^3|\eta|^{-2}L^5B_\eta\right\rceil.
\tag{LC186}
$$

For $n\ge\mathcal N_*$ the first term of (LC185) is at most
$C/(C_*QLB_\eta)$. The remote factor
$\sqrt n\exp[-cn|\eta|^2/(Q^2L^4)]$ is decreasing once
$n\ge Q^2L^4/(2c|\eta|^2)$, which this same threshold meets.
At the threshold its negative exponent has size at least
$cC_*QLB_\eta$.
Its remaining logarithmic cost is at most

$$
CQL+CK_\eta\log V_T+\tfrac12\log(2C_*)
+\tfrac32L+\log(1/|\eta|)
+\tfrac52\log L+\tfrac12\log B_\eta+O(1).
$$

Since $K_\eta\log V_T=O(LB_\eta)$,
$\log B_\eta\le B_\eta$, and $Q\ge34$, one fixed increase of
$C_*$ dominates this cost for every allowed height and every distance,
including arbitrarily small $|\eta|$. Increasing it once more makes
the right side of (LC185) strictly below one for every integer
$n\ge\mathcal N_*$. No arc is deleted and no fixed-distance
asymptotic is substituted for this joint estimate.

### Same-source capture and its remaining obstruction

Apply Rouché on $D$ in the $s$ plane to
$\mathcal J_n(\Phi(s))$ and $F(\Phi(s))=\xi(s)/\xi_0$.
Their multiplicity counts there agree and are positive.
The map $\Phi$ is injective on this high disc and has nonzero
derivative, so these are actual zeros of the unchanged
$\mathcal J_n$, with multiplicity. Every $s\in D$ satisfies
$|\Re(s-1/2)|\ge15|\eta|/16$ and $\Im s>0$; hence
$\Im\Phi(s)=-2\Re(s-1/2)\Im s\ne0$.
Conjugation gives $\Delta_n\ge2$ for every $n\ge\mathcal N_*$.
The accepted exact defect ledger then yields

$$
b_\Delta\le\mathcal N_*(T,\eta)-1,
\qquad
\mathcal N_*(T,\eta)
=O\!\left((T+2)^3|\eta|^{-2}
          [\log(T+2)]^5[1+\log(1/|\eta|)]\right).
\tag{LC187}
$$

For $|\eta|\ge\eta_0>0$ this is a polynomial height bound.
For each fixed $A>0$ and $|\eta|\ge T^{-A}$ in the allowed
range it is $O_A(T^{3+2A}(\log T)^6)$.
The global bound (LC172) remains usable independently; the present
application pays a smaller joint degree by controlling the original
source locally relative to itself on a contour with chosen clearance.
Its classical source suppliers are reused; no originality assurance
is made for this quantitative application.

No source-zero spacing or simplicity hypothesis is required.
No numerical values of $C_Z,a_0,C_*$, new verified zero height or
finite-degree certificate are supplied. This is conditional source-zero
detection, not a reverse location theorem for all Jensen roots, a source
zero exclusion, or a root trajectory from the captured zero to the first
failed actual node. It asserts neither an integer collision nor
$t\asymp T^2$ for that real witness. Uniform actual-node strict
comparison below $T_n^{\rm mov}$ remains open. This is ordinary analysis without Lean
certification.

## Angular source payment and two-way local zero capture

Keep the original $F$, zero coefficient shift, exact moments (LC176),
local relative bound (LC184), and the checked Buck and Titchmarsh
suppliers of (LC180)--(LC183). The sectorial Gamma bound and the
functional equation are the same published DLMF inputs already used
in this note. No generic saddle, Gaussian, Cartan, zero-count or
logarithmic-derivative theorem is reproved. The following is an ordinary
source-specific application, with no Lean certification or originality
assurance.

The term $CQL$ in (LC185) pays the global source maximum over the
remote circle. Its sharper angular payment below keeps the same source
on the whole circle. This also lets the local comparison apply outside
the complete exceptional union, rather than only on a disc chosen
around a presumed source zero. The resulting reverse statement has
an explicit window and resolution; it is not a location theorem for
all complex Jensen roots.

### A full-circle envelope for the unchanged source

Let $T\ge32$, $Q=T+2$, $L=\log Q$ and $E_T=e^{-\pi T/4}$.
For $|s-(1/2+iT)|\le1$ put $w=-i(s-1/2)$ and $t=w^2=\Phi(s)$.
For $-\pi\le\theta\le\pi$, put
$u=we^{i\theta/2}$, $x=|\Im u|$, $y=|\Re u|$ and
$S=1/2+x+iy$.
The even entire identity $F(u^2)=\Xi(u)/\xi_0$, conjugation and the
functional equation give
$|F(te^{i\theta})|=|\xi(S)|/\xi_0$.
There is no global square-root branch in this identity.

Here $|w-T|\le1$ and
$|S|^2=|w|^2+x+1/4$, so $|S|=T+O(1)$ and $|S|<Q$.
The real part $\sigma=1/2+x$ can grow with $T$; replacing the
Gamma power's base by an unspecified comparable quantity would lose
uniform constants. Retain $|S|$ until the explicit upper base $Q$
is used.

The same sectorial Stirling bound gives
$|\Gamma(S/2)|\le C(|S|/2)^{\sigma/2-1/2}e^{-\pi y/4}$.
Indeed its angular factor is
$e^{-\sigma/2-\pi y/4+(y/2)\arctan(\sigma/y)}$, and
$y\arctan(\sigma/y)\le\sigma$, including the limit $y=0$.
The sector $|\arg(S/2)|\le\pi/2$ stays fixed.
When $1/2\le\sigma\le2$, one has $y=T+O(1)$, so reuse (LC134)
with summation length comparable to $T$ to bound $|\zeta(S)|\le C\sqrt Q$.
When $\sigma\ge2$, use the Dirichlet-series constant instead.
The explicit $S(S-1)\pi^{-S/2}$ factor then gives
$|F(te^{i\theta})|\le CQ^{9/4+x/2}e^{-\pi y/4}$.

Writing $w=a+ib$, one has
$x\le1+(T+1)|\theta|/2$ and
$T-y\le1+(T+1)\theta^2/8+|\theta|/2\le C+CQ|\theta|$.
Thus the original source on its entire circle satisfies

$$
|F(te^{i\theta})|
\le CE_TQ^4\exp(CQL|\theta|),
\qquad -\pi\le\theta\le\pi.
\tag{LC188}
$$

The Gamma attenuation is kept even on the remote arc; the positive
angular growth is explicitly bounded rather than deleted.

### A smaller all-distance threshold on the same source contour

First keep the source-zero premise and target disc from (LC181)--(LC182),
with $h=|\eta|$, $0<h<1/2$, and write
$K_h=6+\log(3072/h)/\log2$, $B_h=1+\log(1/h)$.
For a boundary point take the same $r_t=a_0Th/L^2$ as in (LC184),
and put $\theta_0=r_t/(2|t|)\asymp h/(QL^2)$.
Reuse the exact constant/linear subtraction and the local term in
(LC177). On its remote arc the fixed kernel satisfies
$|\mathcal K_n(\theta)|\le C\sqrt n e^{-c_0n\theta^2}$.
Equation (LC188), divided by the independently obtained floor
$cE_TV_T^{-K_h}$, bounds the unsubtracted source there by
$CQ^4V_T^{K_h}e^{CQL|\theta|}$.
The subtracted constant and derivative cost at most
$C(1+|t|/r_t)$ relative to $|F(t)|$, using (LC184) and Cauchy.

For $|\theta|\ge\theta_0$, the positive angular exponent is absorbed
into half the Gaussian exponent whenever

$$
n\ge C_0Q^2L^3/h.
\tag{LC189}
$$

Since $\log[Q^4+1+|t|/r_t]=O(L+\log(1/h)+\log L)$ is
bounded by $CK_h\log V_T$, the full remote integral and the
unchanged central term now give

$$
\frac{|\mathcal J_n(t)-F(t)|}{|F(t)|}
\le\frac{CQ^2L^4}{nh^2}
+C\sqrt n\exp\!\left[
-\frac{cnh^2}{Q^2L^4}+CK_h\log V_T\right],
\quad s\in\partial D,\quad n\text{ satisfying (LC189)}.
\tag{LC190}
$$

This uses the pre-maximum remote integral from (LC177), not a
replacement of its constant $G(|t|)$ by a variable inside a finished
inequality. The whole original circle and both subtraction terms
remain included.

Choose one sufficiently large universal $C_2$ and set

$$
\mathcal N_{\rm ang}(T,h)
=\left\lceil C_2Q^2h^{-2}L^5B_h\right\rceil.
\tag{LC191}
$$

This threshold meets (LC189) because its ratio to $Q^2L^3/h$ is
$C_2h^{-1}L^2B_h$. For every $n\ge\mathcal N_{\rm ang}$,
the central fraction is at most $C/(C_2LB_h)$.
The remote factor decreases once $n\ge Q^2L^4/(2ch^2)$,
also covered by the same choice of $C_2$.
At the threshold its negative exponent has magnitude at least
$cC_2LB_h$, while its remaining logarithmic cost is bounded by

$$
CK_h\log V_T+\tfrac12\log(2C_2)+L+\log(1/h)
+\tfrac52\log L+\tfrac12\log B_h+O(1).
$$

Use $K_h\log V_T=O(LB_h)$, $\log B_h\le B_h$, $Q\ge34$,
and $0<h<1/2$. One universal increase of $C_2$ makes (LC190)
strictly less than one for every allowed height, resolution and degree.
This is uniform for arbitrarily small $h$, not a fixed-distance limit.

The already established Rouché and defect-ledger application
(LC187), using this smaller threshold, therefore gives conditionally
on the same actual off-line source zero

$$
b_\Delta\le\mathcal N_{\rm ang}(T,|\eta|)-1,
\qquad
\Delta_n\ge2\quad(n\ge\mathcal N_{\rm ang}(T,|\eta|)).
\tag{LC192}
$$

For fixed $A>0$ and $|\eta|\ge T^{-A}$ this sufficient degree is
$O_A(T^{2+2A}(\log T)^6)$.
The earlier thresholds (LC168) and (LC186) remain valid independently;
no previous assumption or source is changed.

### Extend the comparison outside the complete union

For a two-way local statement remove the premise that a source zero
is already present. Let $h\in(0,1/2)$ be a requested resolution and
let $m_T$ count the actual nontrivial zeros with
$|\Im\rho'-T|\le2$, with multiplicity. The same Euler anchor and
reciprocal pole-count inequality in (LC180) give $m_T=O(L)$,
including $m_T=0$.
Set

$$
M_T=\max(1,m_T),\qquad d=h/(64M_T).
\tag{LC193}
$$

Take Buck's complete exceptional union at scale $2$ and
$\epsilon=h/3072$, add radius-$d$ discs about each distinct counted
zero, and merge the complete union. Call it $U$ in the $s$ plane.
Its total radii are at most $h/32$, also when the count is zero.
For every $s\notin U$ with $|s-(1/2+iT)|\le3/4$, the same independently
obtained Gamma/Buck floor and chosen clearance hold:

$$
|F(\Phi(s))|\ge cE_TV_T^{-K_h},\qquad
\operatorname{dist}(s,\{\rho':|\Im\rho'-T|\le2\})\ge d
\quad\text{if this set is nonempty}.
\tag{LC194}
$$

On the $d/4$ neighborhood, every zero in Titchmarsh's local sum
is still in this counted window: $3/4+d/4+1<2$. If $m_T=0$ its sum is empty and
$|\zeta'/\zeta|=O(L)$. Otherwise use the same clearance estimate.
In both cases $|\mathcal A'/\mathcal A+\zeta'/\zeta|\le CL^2/h$,
and a fixed sufficiently small radius $ah/L^2$ is at most $d/4$.
The local inverse and relative modulus argument of (LC184) applies
unchanged. Equations (LC188)--(LC191) consequently give the strict
relative error throughout this complement, with one universal constant
chosen to cover both counts. The absence of a presumed target zero
has not removed the independent floor.

### Both functions' local zeros lie in the same small clusters

Define the closed windows

$$
\begin{aligned}
W(T,h)&=\{s:|s-(1/2+iT)|\le1/2,\ |\Re(s-1/2)|\ge h\},\\
W^+(T,h)&=\{s:|s-(1/2+iT)|\le1/2+h/16,\
                         |\Re(s-1/2)|\ge15h/16\}.
\end{aligned}
\tag{LC195}
$$

Select every merged disc in $U$ that meets $W(T,h)$; this choice is
independent of $n$. Its radius is at most $h/32$, so its closure is
within $h/16$ of any one intersection point. It lies in $W^+(T,h)$,
inside the radius-one window, and avoids the critical line.
Its entire boundary is outside $U$ and satisfies the strict comparison.
Rouché gives equal zero counts of $\xi(s)/\xi_0$ and
$\mathcal J_n(\Phi(s))$ on each selected disc for every
$n\ge\mathcal N_{\rm ang}(T,h)$.
No selected disc is required to contain a source zero beforehand.
If it contains a polynomial zero, the equal positive count supplies
an actual source zero there. In particular this also handles an
empty local source count.

Let $\nu_f(E)$ count zeros of $f$ with multiplicity. Every source zero
in $W$ belongs to $U$ by the floor; every polynomial zero there
belongs to $U$ by the strict error in its complement. Summing the
equal counts on the disjoint selected discs yields

$$
\begin{aligned}
\nu_{\mathcal J_n\circ\Phi}(W(T,h))
 &\le\nu_\xi(W^+(T,h)),\\
\nu_\xi(W(T,h))
 &\le\nu_{\mathcal J_n\circ\Phi}(W^+(T,h)),
\qquad n\ge\mathcal N_{\rm ang}(T,h).
\end{aligned}
\tag{LC196}
$$

More precisely each polynomial zero in $W$ shares its selected disc
with a source zero at distance at most $h/16$, and conversely.
These are multiplicity-preserving cluster counts, not a unique matching
or a source-zero spacing statement. The high window makes $\Phi$
injective with nonzero derivative, and its off-line discs have nonreal
images. Thus they are actual original-$\mathcal J_n$ roots, not zeros
of a changed source or only of a leading approximation.

In particular, a separately certified absence of source zeros in $W^+$
excludes polynomial zeros in $W$ for every degree meeting (LC191).
It does not certify a numerical degree until the universal constants
are instantiated. No existing verified zero-height range is extended.

### How far this approaches the unpaid actual-node interval

For each fixed $h>0$ in the allowed range,
$T_n\to\infty$ with
$T_n=o(\sqrt n/(\log n)^{5/2})$ eventually meets (LC191).
For $h_n=T_n^{-A}$, fixed $A>0$, the sufficient relation is

$$
T_n^{2+2A}(\log T_n)^6=o(n).
\tag{LC197}
$$

Thus there is two-way localization in specified growing windows,
including their source and polynomial multiplicities. It still controls
no arbitrarily thin band without its explicitly growing resolution cost.
For fixed resolution its squared-frequency scale is
$t=o(n/(\log n)^5)$, whereas the unpaid actual-node interval extends
to $T_n^{\rm mov}\asymp n/\log n$. Those scales cannot be identified.

To use (LC196) at a first defect birth, one would have to locate a
nonreal zero of $\mathcal J_{b_\Delta+1}$ in a covered window with
$b_\Delta+1\ge\mathcal N_{\rm ang}(T,h)$.
The real-node witness (LC165) supplies neither this complex-root
location nor its off-line distance $h$. At a real node the source
floor can vanish, so the present strict relative error cannot be
substituted for $\mathcal J_n'(t)\mathcal G_n(t)>0$.
Growing real-cluster signed margins, the larger-height and thinner-band
complex-root exclusions, initial-degree overlap remain open. This source application has
no Lean or numerical-constant certificate and no originality claim.


### Reuse the verified-height lower bound at the first source height

The known finite-degree implication (VH) is already recorded in
[the Jensen supplier](../Zeros/osullivan2021modifiedjensen.md#known-finite-degree-coverage-from-verified-zero-height).
Its primary source is Griffin, Ono, Rolen, Thorner, Tripp and Wagner,
[*Jensen polynomials for the Riemann xi-function*, arXiv:1910.01227v3](https://arxiv.org/abs/1910.01227v3),
Theorem 1.2 at $m=0$, which the authors identify as Chasse's
Theorem 1.8. Reuse that theorem, without another sector or
real-root-preserver proof. Their coefficient convention (1.1)--(1.2)
and $a_k=\Gamma_k/(\xi_0 k!)$ give exactly
$\mathcal J_n(t)=\xi_0^{-1}J^{n,0}(-t/n)$.
Thus their degree is this note's $n$, and their coefficient shift is zero.

Conditionally on an actual off-line source zero, let $T_0\ge32$
be the least positive ordinate of any such zero and choose one of
its zeros $1/2-\eta_0+iT_0$, $0<|\eta_0|<1/2$.
This minimum exists: source zeros are discrete, a bounded-height
closed critical strip contains finitely many, and conjugation supplies
a positive ordinate. The source has no real zero in the critical strip.
Let $D=b_\Delta+1$ be the first nonhyperbolic zero-shift degree;
(LC192) supplies its finiteness. For every $T<T_0$, the premise
$\mathrm{RH}_0(T)$ of (VH) holds. Take $T$ sufficiently close to $T_0$
from below that $\lfloor T\rfloor=\lceil T_0\rceil-1$.
The already proved finite-degree implication and (LC192) then bracket
that first degree:

$$
(\lceil T_0\rceil-1)^2<D=b_\Delta+1
\le\mathcal N_{\rm ang}(T_0,|\eta_0|).
\tag{LC198}
$$

The lower inequality is the published (VH) applied to the unchanged
source; only its pairing with the angular upper bound is made here.
It cannot be attached to an arbitrary later off-line zero. Equivalently,
a nonhyperbolic degree $D$ forces an off-line source zero of height at
most $\lceil\sqrt D\rceil$, by the contrapositive of (VH).
These degree--height implications still give neither the location nor
the distance from the critical line of a particular nonreal polynomial
root. They do not meet the first-birth window and resolution obligation
following (LC197).

### A published adjacent-row interface, without a new sign estimate

A further reusable supplier is Alexandre Dumas,
[*Adjacent-Shift Proper Position for Jensen Polynomials*, Zenodo v1.1](https://doi.org/10.5281/zenodo.22897068),
Theorem 2.3, a preprint. Its published hyperbolicity--proper-position
interface is used here only with its original positive-sequence
hypotheses; it is not a new structural theorem or a Lean result.
Put $c_k=k!a_k=\Gamma_k/\xi_0>0$ and use the supplier's notation
$J_c^{d,m}(x)=\sum_{k=0}^d\binom dk c_{m+k}x^k$.
For $P_n=J_c^{n,0}$, $Q_n=J_c^{n,1}$ and $R_n=J_c^{n+1,0}$,
the parameter map is exactly

$$
P_n(-t/n)=\mathcal J_n(t),\qquad
Q_n(-t/n)=-\mathcal G_n(t),\qquad
R_n=P_n+xQ_n.
$$

With the supplier's oriented Wronskian $W[P,Q]=P'Q-PQ'$, this gives

$$
W[P_n,Q_n](-t/n)
=n\bigl(\mathcal J_n'(t)\mathcal G_n(t)
       -\mathcal J_n(t)\mathcal G_n'(t)\bigr).
$$

Theorem 2.3 states that $R_n$ is hyperbolic if and only if $P_n,Q_n$
are hyperbolic and $W[P_n,Q_n]\ge0$ on the entire real axis.
If $R_n$ has $n+1$ distinct real roots, its strict version gives
$\mathcal J_n'(t)\mathcal G_n(t)>0$ at every actual positive
$\mathcal J_n$ node. With only hyperbolicity, it supplies a weak sign;
repeated roots and common zeros cannot be discarded. The verified-height
input therefore already gives this weak actual-node sign when
$n+1\le9\cdot10^{24}$, without adding an all-degree statement.
Source-zero simplicity is not a certificate of Jensen-root simplicity.

The supplier's Theorem 5.1 expresses the global Wronskian sign as a
positive-semidefinite Gram representation, assuming both rows are
hyperbolic. Neither that equivalence nor the adjacent-shift transfer
constructs the required Gram matrices for all zero-shift degrees.
A strict source-specific joint margin in the unpaid moving real band
remains the missing estimate. Reusing this interface changes its
formulation, without reducing that gap or proving RH or strict Robin.
