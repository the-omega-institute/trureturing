---
bibkey: suzuki2026screwgeometricwindowsadmitexponential
authors: trureturing research synthesis
year: 2026
title: "Geometric windows admit exponential local sign complexity"
doi: null
url: https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Weil/suzuki2026screw.md#geometric-windows-admit-exponential-local-sign-complexity
claim: "Repository applications beginning with geometric windows admit exponential local sign complexity. Each result uses the hypotheses stated in its section."
strata_touched: []
license: Apache-2.0
triage: anchor
---

# Research notes

The [source note](suzuki2026screw.md) carries the bibliography and statement of scope. The [earlier version](https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Weil/suzuki2026screw.md#geometric-windows-admit-exponential-local-sign-complexity) records these sections in their original setting.

## Geometric windows admit exponential local sign complexity

The local margin (W91) can be combined across a geometric collection of
windows, after replacing (W63)'s exponential degree cost in the actual
cross blocks. The new input is a two-high-window endpoint expansion
uniform in its truncation order, together with polynomial coefficient
costs on the same two moment sequences. The full lower theta correction
is paid separately in the lower variable; it is not amplified by the
higher window's moment radius. This is a repository-derived paper
estimate using the already cited classical tools, without a priority
or Lean-verification claim.

Keep the fixed small support $[-h,h]$, physical half-width
$w=\operatorname{arctanh}h$, and Gaussian-leading transport of
(W87)--(W95). For each physical profile $\lambda_j$ on
$[A_j-w,A_j+w]$, let $\nu_j$ be its transport by $d_{A_j}^{\rm g}$
and set $Q_j=Q_H(\nu_j)$. Require an explicit polynomial-sign
condition of degree $m_j$ on a real $\nu_j$, or separately on its
real and imaginary parts for a complex profile. All roots lie in
$[-h,h]$; repeated roots and root atoms remain allowed.

Fix $q_{\rm geo}>1$ and put
$\tau=(q_{\rm geo}-1)/(q_{\rm geo}+1)$. There are fixed
$\kappa>0$, $A_*,C>0$ such that, whenever
$B\ge q_{\rm geo}A$, $A\ge A_*$, and the two local degrees obey
$m_A\le\lfloor e^{\kappa A}\rfloor$,
$m_B\le\lfloor e^{\kappa B}\rfloor$, the complete cross form satisfies

$$
\boxed{|B_{L_0}(\lambda_A,\lambda_B)|
 \le C(1+B-A)e^{-(B-A)/2}\sqrt{Q_AQ_B}.}
\tag{W96}
$$

The constants do not depend on the degrees, roots, local density or
sample count. This is an actual full-kernel bound in the same Hardy
metric as the local positive credit, including the reflected exterior.

### A two-high expansion keeps the truncation cost explicit

Put $a=A+u$, $b=B+v$, $\Delta=B-A$, with complex offsets in the
fixed small bidisc. Reuse the exact forward identity of (W62), set
$s=e^{2t}-1$, $t(s)=\tfrac12\log(1+s)$, and define

$$
\begin{aligned}
V_\pm(a,s)&=\frac{\Phi(a\pm t(s))}{\Phi_{\rm g}(a)},\\
\mathcal A(a,b;s)&=(1+s)^{5/4}\big[
 (a+b+\log(1+s))V_+(a,s)\\
 &\hspace{38mm}-(b-a+\log(1+s))V_-(a,s)\big].
\end{aligned}
$$

Only the higher source factor is replaced in the model integral:

$$
\frac{L_1(a,b)}{\Phi_{\rm g}(a)\Phi_{\rm g}(b)}
 =\frac18\int_0^\infty e^{-\pi e^{2b}s}
 \mathcal A(a,b;s)
 \left[1-\frac{c_*e^{-2b}}{1+s}\right]ds.
$$

The lower factors are the complete $\Phi$, including the part where
$\Re(a-t)<0$. With
$\mathcal K_{A,B}(z,\zeta)
 =d_A^{\rm g}(z)d_B^{\rm g}(\zeta)L_0(A+u,B+v)$,
where $u=\operatorname{arctanh}z$ and
$v=\operatorname{arctanh}\zeta$, there are compatible coefficient
kernels $C_{k;A,B}$, independent of $N$, such that for every
$N\ge3$, $A\ge A_0$ and $\Delta\ge D_0$,

$$
\boxed{
\begin{aligned}
\mathcal K_{A,B}
 &=\frac{e^{-\Delta}}{\sqrt{AB}}
   \sum_{0\le k<N}e^{-2k\Delta}C_{k;A,B}
   +\mathcal R_{N;A,B},\\
\sup|\mathcal R_{N;A,B}|
 &\le C\frac{A+B+1}{\sqrt{AB}}e^{-\Delta}
       [C^NN!e^{-2N\Delta}+e^{-c e^{2B}}].
\end{aligned}}
\tag{W97}
$$

The supremum is on the fixed Hardy bidisc. The constants are independent
of both centers and of $N$, and $D_0$ is one fixed sufficiently large
number. The leading coefficient is exactly

$$
C_{0;A,B}(z,\zeta)
 =2(A+u)\frac{\Phi(A+u)}{\Phi_{\rm g}(A+u)}
       \frac1{1-z}\frac1{1+\zeta}.
$$

To pay the uniform remainder, use the complete logarithm from (W47).
Its right-tail expansion, odd derivative and a compact bound give
$|g'(x+iy)|\le Ce^{2|x|}$ on a smaller global strip. The horizontal
bounds already used in (W62) imply, for all $t\ge0$,

$$
\left|\frac{\Phi(a+t)}{\Phi(a)}\right|\le C,\qquad
\left|\frac{\Phi(a-t)}{\Phi(a)}\right|\le e^{Ce^{2A}t}.
$$

Also $\Phi(a)/\Phi_{\rm g}(a)$ is uniformly bounded on the offset
disc. For real $S\ge0$, take the complex circle
$|s-S|\le\rho e^{-2A}$, with fixed sufficiently small $\rho$.
The displacement of $t$ is at most
$C\rho e^{-2A}/(1+S)$. At either endpoint $a\pm t(S)$,
$|g'|\le Ce^{2A}(1+S)$, with the same bound along this small
displacement. Its extra exponent is therefore bounded by $C\rho$.
The source arguments remain in the original strip, including negative
real arguments. On this circle,

$$
|V_+|+|V_-|\le Ce^{Ce^{2A}S},\qquad
|\mathcal A|+|\mathcal A/(1+s)|
 \le C(A+B+1)(1+S)^4e^{Ce^{2A}S}.
$$

Cauchy followed by Taylor's integral remainder gives, for every real
$s\ge0$ and every $N$,

$$
|\mathcal A(s)-\operatorname{Taylor}_{N-1}\mathcal A(s)|
 \le C(A+B+1)(Ce^{2A})^Ns^N(1+s)^4e^{Ce^{2A}s},
$$

and the same bound for the divided amplitude. For $\Delta\ge D_0$,
$\Re(\pi e^{2b})-Ce^{2A}\ge c e^{2B}$. Laplace integration
therefore pays $C^NN!e^{-2(B-A)N}$ after normalization. The fixed
extra factorial factors from $(1+s)^4$ are absorbed in $C^NN!$.
The exact high theta residual from (W94) is bounded by
$Ce^{-c e^{2B}(1+s)}$. Integrating it against the same complete
lower amplitude gives the other term in (W97), without removing any
reflected region. The existing identity-theorem interface identifies
the continuations.

Collecting Taylor terms in powers of $e^{-2b}$, including the high
prefactor's shift by at most one, and factoring out $e^{2kA}$ gives
the same $C_{k;A,B}$ for every $N$. At order zero the lower bracket
is $2a\Phi(a)/\Phi_{\rm g}(a)$; this verifies the displayed leading
coefficient and normalization.

### Pay the lower theta correction on its own moment sequence

For all sufficiently large $A$, all $k\ge0$ and local sign degrees
with $m_A\le e^A$, the coefficient forms satisfy, for some fixed
sufficiently large $P$,

$$
\boxed{|B_{C_{k;A,B}}(\nu_A,\nu_B)|
 \le (A+B+1)[C(m_A+m_B+k+1)]^{P(k+1)}\sqrt{Q_AQ_B}.}
\tag{W98}
$$

No numerical value of $P$ is asserted. To obtain this bound, split the
lower Taylor coefficients into their one-mode part and their paid full
source correction. Put $T=\pi e^{2a}$, $r_a=c_*e^{-2a}$. The
one-mode ratios, used only for coefficients near $s=0$, are

$$
\begin{aligned}
V_{+,1}&=(1+s)^{9/4}e^{-Ts}[1-r_a/(1+s)],\\
V_{-,1}&=(1+s)^{-9/4}e^{Ts/(1+s)}[1-r_a(1+s)].
\end{aligned}
$$

Their order-$k$ coefficients are polynomials in $T$ of degree at most
$k$. Expanding the exponentials and the binomial/logarithm factors
bounds their scalar coefficients by $C^{k+1}(k!)^r$ for a fixed
$r$. There are at most $k+1$ powers of $T$ in each prefactor case.
After the factor $e^{2kA}$ in (W97), the lower coordinate multipliers
are bounded scalar factors times
$\cosh u\,e^{(2\ell+1)u}$, $-1\le\ell\le k$, with an optional
$u$ or $v$. For $\ell\ge0$ these are
$g_\ell(-z)=(1+z)^\ell/(1-z)^{\ell+1}$; for $\ell=-1$ the
factor is $g_0(z)=1/(1+z)$. The upper multiplier is
$g_k(\zeta)=(1-\zeta)^k/(1+\zeta)^{k+1}$.

The shift-tail norm estimate paid in (W92)--(W94) gives
$[C(m+k+1)]^{k+1}$ for each $g_k$, and the same estimate holds for
its reflected version. These multipliers are positive on the actual
support and retain the same separator. Thus (W57) pays the optional
$\operatorname{arctanh}$ multiplier at its logarithmic cost.
Factorials, the number of monomials and the two measure costs are all
absorbed in the fixed exponent $P(k+1)$ in (W98).

For the full lower correction, use the small circle
$|s|\le\rho e^{-2A}$. Both lower arguments remain in the high tail,
so their exact theta series give, uniformly on the fixed lower offset
disc,

$$
\left|\frac{(\Phi-\Phi_1)(a\pm t(s))}{\Phi_{\rm g}(a)}\right|
 \le Ce^{-c e^{2A}}.
$$

The ratios $\Phi_{\rm g}(a\pm t(s))/\Phi_{\rm g}(a)$ are bounded
there. Its order-$k$ Taylor coefficient costs at most
$C^{k+1}e^{2Ak}e^{-c e^{2A}}$.
After the normalization in (W97), this yields a fixed finite sum of
lower holomorphic factors bounded by
$C^{k+1}k!(A+B+1)e^{-c e^{2A}}$, times upper $g_k$ or $vg_k$.
The lower integral uses (W63)'s linear Cauchy allowance and costs

$$
C\Lambda^{m_A/2}e^{-c e^{2A}}\sqrt{Q_A}.
$$

The upper integral keeps its polynomial cost. Since $m_A\le e^A$,
this lower source error absorbs $\Lambda^{m_A/2}$ at one common
large start. This proves (W98) for the actual coefficients as well.
In particular no $\Lambda^{m_B/2}$ is charged to a source error
controlled only by the lower center. The lower one-mode expression
was not substituted on the reflected exterior of the actual integral.

### Spend the growing order before adding the windows

Choose

$$
0<\kappa<\min\left\{\kappa_{\rm W91},\frac14,
                         \frac{\tau}{16P},\frac{\tau}{16}\right\},
\qquad
N=\left\lceil D\left(1+
          \frac{m_A+m_B+1}{\Delta}\right)\right\rceil\ge3,
$$

with fixed sufficiently large $D$. For $B\ge q_{\rm geo}A$,
$\Delta\ge\tau(A+B)\ge\tau B$. Let $M=m_A+m_B$.
Then $\log N\le\kappa B+O(1)$ and
$M+k+1\le C_D(M+1)$ for $k<N$. At one common large start,
$P\log[C(M+k+1)]\le\Delta/8$. The retained coefficient forms in
(W97) are therefore bounded by

$$
C\frac{A+B+1}{\sqrt{AB}}e^{-\Delta}
 \sum_{k<N}e^{-2k\Delta}[C(M+k+1)]^{P(k+1)}\sqrt{Q_AQ_B},
$$

where the sum is at most $Ce^{\Delta/8}$.
The ratio $(A+B+1)/\sqrt{AB}\le3+\Delta$ is harmless at the
scale in (W96).

Apply the two-variable Cauchy/moment allowance only to the actual
remainder in (W97). It costs $\Lambda^{M/2}$.
Since $\log(C^NN!)\le N(\kappa B+O(1))\le N\Delta/4$,
increase $D$ until

$$
\Lambda^{M/2}C^NN!e^{-2N\Delta}
 \le e^{-c\Delta-cM}.
$$

The high theta error times $\Lambda^{M/2}$ is still smaller, because
$\kappa<2$. All estimates concern the same two profiles. This proves
(W96), including every complete-source contribution, for one common
high start independent of the allowed degrees.

Now take any finite family with $A_{j+1}\ge q_{\rm geo}A_j$,
$A_1\ge A_*$ and $m_j\le\lfloor e^{\kappa A_j}\rfloor$.
The local credits from (W91) are $Q_{L_0}(\lambda_j)\ge Q_j/2$.
Every successive center gap is at least
$D_{\rm gap}=(q_{\rm geo}-1)A_*$. The common start includes that
of (W91). Increase it also until
$D_{\rm gap}\ge\max(D_0,1,2w+1)$ and, with
$q_D=e^{-D_{\rm gap}/2}$, the same row allowance used in (W64) obeys

$$
2C\left[\frac{q_D}{1-q_D}
       +\frac{D_{\rm gap}q_D}{(1-q_D)^2}\right]\le\frac14.
$$

Estimate (W96) then pays the entire finite cross form, leaving

$$
\boxed{Q_{L_0}\!\left(\sum_{j=1}^N\lambda_j\right)
 \ge\frac14\sum_{j=1}^NQ_j>0}
\tag{W99}
$$

unless all profiles vanish. Complex profiles use the two explicit real
separator classes; reality and symmetry add their forms. There is no
internal node-gap restriction, upper sample density or bound on the
finite number of windows. This extends (W64)'s linear local degree
range to exponential degrees; it uses the new actual inputs
(W97)--(W98), rather than inserting (W91) into the old cross bound.

### Attach a fixed compact core after paying every remote interaction

Fix $U>0$ and, if needed, reduce $\kappa$ further to the rate of
(W92) for that $U$. This preserves (W96)--(W99). Let $\mu$ be any
finite complex measure on $[0,U]$ and use the same $\mathcal M(\mu)$
and $\mathcal C(\mu)$ as in (W92). For a remote family as above with
$A_1\ge T$ sufficiently large, that estimate and Cauchy--Schwarz give
 the compact cross allowance with

$$
\Gamma=\sum_j\frac{(m_j+1)e^{-2A_j}}{A_j}
 \le C\frac{e^{-(2-\kappa)T}}T.
$$

The geometric-series denominator is bounded after fixing
$q_{\rm geo}$ and the start. Spend half of the same total remote
credit (W99) by Young's inequality, as in (W67), to obtain

$$
\boxed{
\begin{aligned}
Q_{L_0}\!\left(\mu+\sum_j\lambda_j\right)
 &\ge Q_{L_0}(\mu)+\frac18\sum_jQ_j
       -C_{U,q_{\rm geo}}\frac{e^{-(2-\kappa)T}}T
            \mathcal M(\mu)^2,\\
\mathcal C(\mu)=0\quad\Longrightarrow\quad
Q_{L_0}\!\left(\mu+\sum_j\lambda_j\right)
 &\ge Q_{L_0}(\mu)+\frac18\sum_jQ_j
       -C_{U,q_{\rm geo}}\frac{e^{-4T}}T\mathcal M(\mu)^2.
\end{aligned}}
\tag{W100}
$$

The second line uses (W92)'s exact rank-one remainder on each window,
so its sum uses $\sum_j A_j^{-1}e^{-4A_j}$ instead. Every remote
interaction was already paid in (W99); no local credit is spent twice.

These estimates retain fixed small widths, geometric center spacing,
finite degree at each fixed center, and the explicit real separator
conditions. The compact size is fixed and its own form remains
unsigned; no comparison of $\mathcal M(\mu)^2$ with a nearly null
compact form is supplied. No all-order positivity on one fixed window,
original signed prime/Robin estimate, strict Robin for every integer
above5040, numerical start or RH proof follows.

## Finite remote-window horizons for negative actual theta witnesses

The qualitative transport (W40) can be made quantitative for the complete
actual odd kernel. A fixed negative physical seed yields a finite-site
negative witness in every remote window, with an explicit count and
reconstruction. This supplies a cofinal finite-order positivity target;
the required positivity is not established. The argument uses classical
Gaussian summation, conformal coordinates, Cauchy coefficients and
Lagrange interpolation, with the actual full source retained. It is a
repository-derived paper estimate without a priority or Lean-verification
claim. The Fourier and zero-exclusion interface (W37)--(W40) is reused.

### Bound the complete source as the strip approaches its boundary

For the source's normalization,

$$
\Phi(z)=\sum_{n\ge1}(4\pi^2n^4e^{9z/2}-6\pi n^2e^{5z/2})
 e^{-\pi n^2e^{2z}},\qquad \Phi(-z)=\Phi(z).
$$

For every $0<\eta<\pi/4$, put $c_\eta=\cos(2\eta)$. Elementary Gaussian summation gives, for every $y>0$ and $k=2,4$,

$$
\sum_{n\ge1}n^k e^{-yn^2}\le C_k y^{-(k+1)/2}.
$$

For example bound $(n\sqrt y)^k e^{-yn^2/2}$ by its real maximum and sum the remaining decreasing Gaussian by its integral. It follows directly from the actual full theta series, for $x\ge0$ and $|v|\le\eta$, that

$$
|\Phi(x+iv)|\le C c_\eta^{-5/2}e^{-x/2}.
$$

Evenness gives the same bound with $e^{-|x|/2}$ for every real $x$. Here and below $C$ is a fixed absolute constant for this fixed source normalization; its value can be enlarged, but has no dependence on $\eta$ or any window center. No positivity or zero-free logarithm of Phi is used.

Reuse the exact holomorphic extension W38, with $p=(a+b)/2$, $d=(a-b)/2$:

$$
\widetilde K_0(a,b)=\frac12\left[\int_0^\infty y\Phi(y+d)\Phi(y-d)dy
 -\int_0^p y\Phi(y+d)\Phi(y-d)dy\right],
\quad \widetilde L_0(a,b)=\widetilde K_0(a,b)-\widetilde K_0(a,-b).
$$

The finite integral is the W38 path integral, not a changed lower endpoint. Write $x=\Re p$, $s=\Re d$. On the positive real $y$ line the absolute product is bounded by

$$
C c_\eta^{-5}e^{-(|y+s|+|y-s|)/2}
 =C c_\eta^{-5}e^{-\max(y,|s|)}.
$$

Thus the infinite integral and the horizontal part of the finite integral are uniformly bounded: $\int_0^\infty y e^{-\max(y,|s|)}dy\le C$. Negative real $p$ gives the same absolute bound by evenness of the product and oddness of $y$ times the product. Deform the finite path to $0\to x\to p$. All shifted source arguments along it remain in the original strip: their imaginary parts are between the real-path values $\pm\Im d$ and the endpoint values $\Im a,\Im b$. Its vertical part is at most

$$
C c_\eta^{-5}\eta(|x|+\eta)e^{-\max(|x|,|s|)}\le Cc_\eta^{-5}.
$$

The same argument applies to $b\mapsto-b$. Consequently there is one absolute $D\ge1$ such that

$$
\sup_{a,b\in D_\eta}|\widetilde L_0(a,b)|\le D[\cos(2\eta)]^{-5}.
\tag{W101}
$$

This is a bound for the complete actual kernel on the full strip product, not just on a compact substrip square. It retains the reflected term and needs no source replacement.

### Keep a bounded exact disc kernel at a moving center

For $A\ge2$ set

$$
q_A=\frac{A+1}{A},\qquad \eta_A=\frac{\pi}{4q_A},\qquad
\chi_A(t)=A+q_A^{-1}\operatorname{arctanh}t.
$$

The map $\chi_A$ takes the unit disc to $D_{\eta_A}$. Also

$$
\cos(2\eta_A)=\sin\frac{\pi}{2(A+1)}\ge\frac1{A+1}.
$$

Thus the exact two-variable pullback

$$
\mathscr L_A(t,s)=\widetilde L_0(\chi_A(t),\chi_A(s))
 =\sum_{p,q\ge0}c_{pq}^{(A)}t^ps^q
$$

is bounded by $M_A=D(A+1)^5$ on the unit bidisc. Cauchy, with radii increasing to1, gives $|c_{pq}^{(A)}|\le M_A$. The coefficients are real and symmetric. There is no Gaussian-leading approximation and no change to the actual physical quadratic form.

Suppose a fixed actual finite real seed, at points $a_\ell\in(1,2)$ and with coefficients $b_\ell$, satisfies

$$
\sum_\ell|b_\ell|=1,\qquad
\sum_{\ell,k}b_\ell b_kL_0(a_\ell,a_k)=-\varepsilon<0.
\tag{W102}
$$

Let $t_\ell=\tanh(q_A(a_\ell-A))$, $r_A=\max_\ell|t_\ell|$ and $\beta_p=\sum_\ell b_\ell t_\ell^p$. For $A\ge2$ we have $0<r_A<1$, $r_A\le\tanh A$, and hence $1-r_A\ge e^{-2A}$. All full series converge absolutely on this finite seed. For the $n$-by-$n$ coefficient block,

$$
Q_{A,n}=\sum_{0\le p,q<n}c_{pq}^{(A)}\beta_p\beta_q,
\qquad
|Q_{A,n}+\varepsilon|\le\frac{2M_A r_A^n}{(1-r_A)^2}.
\tag{W103}
$$

This is simply the omitted double geometric sum, applied to the complete kernel and the same actual seed. A sufficient explicit integer is

$$
n\ge2+\left\lceil\frac{\log\left(1+\frac{8M_A}{\varepsilon(1-r_A)^2}\right)}{1-r_A}\right\rceil.
\tag{W104}
$$

It makes the error in W103 at most $\varepsilon/4$, so $Q_{A,n}\le-3\varepsilon/4$. W104 is an upper horizon, not a test of all possible negative directions or a numeric value without the seed/margin.

### Reconstruct the negative block on explicit physical nodes

Fix any $w>0$ and any $n\ge2$ for which the error in W103 is at most $\varepsilon/4$. Put $E_A=(1-r_A)^{-1}$ and choose

$$
h=\min\left\{\frac12,\frac12\tanh(q_Aw),
 10^{-(n-1)}\min\left(\frac12,\frac{\varepsilon}{16M_A(E_A+1)}\right)\right\}>0.
$$

Use the $n$ distinct real disc nodes $x_j=jh/(n-1)$, $0\le j<n$, with Lagrange polynomials $\ell_j$ and weights

$$
\alpha_j=\sum_\ell b_\ell\ell_j(t_\ell),\qquad \nu_A=\sum_{j=0}^{n-1}\alpha_j\delta_{\chi_A(x_j)}.
\tag{W105}
$$

These are actual physical points in $[A,A+w)\subset(A-w,A+w)$. Real polynomial interpolation gives $\sum_j\alpha_jx_j^p=\beta_p$ for every $p<n$. Moreover

$$
\sum_j|\alpha_j|\le(10/h)^{n-1}.
$$

Indeed $|t_\ell-x_k|\le1+h\le3/2$ and the denominators are $(h/(n-1))^{n-1}j!(n-1-j)!$ in absolute value. Sum their inverses and use $(n-1)!\ge((n-1)/e)^{n-1}$.

If $\gamma_p=\sum_j\alpha_jx_j^p$, its high tail obeys

$$
H:=\sum_{p\ge n}|\gamma_p|
 \le2\,10^{n-1}h
 \le\min\left(1,\frac{\varepsilon}{8M_A(E_A+1)}\right).
$$

The low tail satisfies $\sum_{p<n}|\gamma_p|\le E_A$. The complete actual coefficient series therefore gives

$$
|Q_{L_0}(\nu_A)-Q_{A,n}|
 \le M_A(2E_AH+H^2)\le\varepsilon/4.
$$

Consequently

$$
Q_{L_0}(\nu_A)\le-\varepsilon/2<0,
\qquad \#\operatorname{supp}\nu_A\le n.
\tag{W106}
$$

This proves the finite-site realization, including every mixed high coefficient. It is not an inference from a negative derivative matrix without a remainder. The weights can be enormous and gaps extremely small; neither stable recovery nor a finite precision certificate is claimed. The explicit formulas are mathematical constructions, not executed solvers.

### Consume a common finite-order schedule on cofinal centers

Set

$$
n_A=\left\lceil8(A+1)e^{2A}\right\rceil.
$$

Because $r_A\le1-e^{-2A}$, W103 for $n=n_A$ is at most

$$
2D(A+1)^5e^{4A}e^{-8(A+1)}
 =2D(A+1)^5e^{-4A-8}\longrightarrow0.
\tag{W107}
$$

For every fixed actual seed W102, the construction W105 therefore yields a negative physical sample on at most $n_A$ sites in every window $(A-w,A+w)$ beyond a single seed-dependent start. The count has no width dependence; the stencil's resolution does depend on $w$. No optimality of the exponent2 or the factor8 is asserted.

If a nontrivial zeta zero lies in the right half-strip, the already-owned W40 applied to the fixed interval $(1,2)$ supplies precisely a finite negative seed W102: the kernel is real symmetric, so real coefficients suffice, and they may be normalized by total variation. Therefore

$$
\begin{gathered}
\mathrm{RH\ false}\quad\Longrightarrow\quad
\exists A_\varepsilon\ \forall A\ge A_\varepsilon:\\
\text{a real negative }L_0\text{ sample exists in }(A-w,A+w)
\text{ on at most }\lceil8(A+1)e^{2A}\rceil\text{ sites}.
\end{gathered}
\tag{W108}
$$

Here $w>0$ is arbitrary and fixed. This is conditional source-specific witness localization with a quantitative count, not a found negative theta sample. No off-line zero, negative seed, numerical start or actual counterexample has been supplied.

An immediate actual consumer is now available: if, for some fixed $w>0$ and an unbounded set of centers $A$, the complete actual $L_0$ is PSD on every real sample of at most $n_A$ sites in $(A-w,A+w)$, then RH follows. The hypothesis quantifies over every location and coefficient on each admitted sample, not one grid or a finite scan. It only requires finite order at each center and a cofinal collection of centers. In particular a local sign-degree estimate valid up to $e^{\kappa A}$ with any fixed $\kappa>2$ on an unbounded sequence of large centers would suffice, because any real $n$-point measure has a polynomial sign separator of degree at most $n-1$, and complex coefficients split into real and imaginary parts.

Existing W91 has a small fixed $\kappa$, not $\kappa>2$, and does not meet this target. Under the right-half-strip zero condition, combining its positivity with W108 bounds the minimum number of sites needed for a negative local witness from below and above; this supplies neither sign nor a contradiction. W96--W100 and their geometric interaction estimates are reused unchanged. The new input is the actual near-boundary strip bound and complete finite-node reconstruction making the qualitative W40 obstruction quantitative. No identity with Suzuki's physical Weil operator, original prime form or Robin functional is asserted.

## A larger positive sign range for the complete theta kernel

On the fixed small physical window of (W87)--(W91), a fixed positive
$c_{\rm deg}$ permits polynomial-sign degree up to
$c_{\rm deg}e^{2A}\log A/A$, with Hardy margin $\log A/(8A)$.
For each fixed $0<\delta<2$, a stronger fixed margin $\delta/4$ is
available up to $e^{(2-\delta)A}$. These are estimates for the same
complete actual odd kernel and exact Gaussian-leading transport,
including the reflected exterior. The required common starts are
specified by the corresponding fixed parameters.

The proof reuses the actual model formulas, all-order factorial
remainder, moment-radius inequality, logarithmic multiplier norm and
stationary comparison in (W55), (W57), (W87)--(W89). It sharpens the
one-sided core allowance, pays the multiplier denominators before
spending the factorials, and strengthens the full-source comparison.
The methods are classical Hardy, Gaussian and Laplace estimates;
this source-specific paper derivation carries no priority or
Lean-verification claim.

For each fixed $0<\delta<2$ there is $A_\delta$ so every nonzero real measure in the existing degree-$m$ polynomial-sign class satisfies

$$
Q_{\mathcal K_A^{\rm g}}(\nu)\ge\frac{\delta}{4}Q_H(\nu)>0,
\qquad A\ge A_\delta,\quad 0\le m\le\lfloor e^{(2-\delta)A}\rfloor.
\tag{W109}
$$

Complex finite samples are then admitted up to $\lfloor e^{(2-\delta)A}\rfloor+1$ sites by real/imaginary splitting, exactly as in W91. Here $\delta$ is fixed before the common start; no uniform $\delta$ tending to zero is asserted. The same actual Hardy metric and positive congruence are retained.

### Keep the sharp one-sided logarithmic coefficient

Write

$$
a=(a_n),\qquad Q=\|a\|_2^2=Q_H(\nu),\qquad (Ba)_n=a_{n+1}.
$$

The reused tail allowance gives

$$
\|B^j a\|_2\le\min(1,L_mq^{-j})\|a\|_2,\quad
L_m=3\Lambda^{m/2},\quad q>4.
$$

Choose an integer J between c(m+1) and C(m+1) with L_m q^{-J}<=1. Cauchy--Schwarz on n<J and the geometric tail show

$$
\|a\|_1\le C\sqrt{m+1}\|a\|_2.
$$

For the actual generating function F_a(e^{it})=sum a_n e^{int}, the probability density |F_a|^2/Q on the circle is therefore bounded by C(m+1). With normalized circle measure, the set |1+e^{it}|<e^{-s} has length at most Ce^{-s}. Layer-cake integration gives

$$
\int\log|1+e^{it}|\frac{|F_a(e^{it})|^2}{Q}\frac{dt}{2\pi}
 \ge-\log(m+1)-C.
$$

The other logarithm is bounded above by log2. Actual compact support inside(-1,1) gives absolute convergence of the moment series and its logarithmic boundary integrals. Thus the Hardy shift identity for this same sequence yields

$$
\begin{aligned}
\Re\langle a,\operatorname{arctanh}(B)a\rangle
&=\frac12\int\log\left|\frac{1+e^{it}}{1-e^{it}}\right|
 |F_a(e^{it})|^2\frac{dt}{2\pi}\\
&\ge-\left[\frac12\log(m+1)+C\right]Q.
\end{aligned}
\tag{W110}
$$

No favorable sign for the whole correction is assumed. The stationary T(t)=t/(2sinh t) contribution is bounded in absolute form by Q_H using the already-owned W57 comparison. Hence the exact first core satisfies

$$
Q_{H+\widetilde C_{\rm core}/A}(\nu)
 \ge\left[1-\frac{\log(m+1)}{2A}-\frac CA\right]Q.
\tag{W111}
$$

For m<=exp((2-delta)A), the bracket is at least delta/2-O(1/A). The coefficient1/2 comes from the actual logarithmic form and is not an unspecified log-norm constant.

### Retain the denominator of each growing multiplier order

For positive integer r, put f_r(z)=exp(-r atanh z). Its reflected series g_r(z)=f_r(-z)=exp(r atanh z)=sum c_{rj}z^j has nonnegative coefficients. Set

$$
\rho=1-\frac r{2(J+r)}\in[1/2,1).
$$

For all j>=0,

$$
\min(1,L_mq^{-j})\le\rho^{j-J}.
$$

For j<=J the right side is at least1; for j>J use q^{-1}<rho and L_mq^{-J}<=1. Therefore

$$
\begin{aligned}
\|f_r(B)a\|_2/\|a\|_2
&\le\sum_j c_{rj}\min(1,L_mq^{-j})\\
&\le\rho^{-J}\left(\frac{1+\rho}{1-\rho}\right)^{r/2}
 \le\left[\frac{C(m+r+1)}r\right]^{r/2}.
\end{aligned}
\tag{W112}
$$

Here rho^{-J}<=exp(r/2) and (1+rho)/(1-rho)<4(J+r)/r. The case r=0 is the identity, kept separate. This bound is uniform in m and r and applies to the same actual moment sequence; no extremal profile is changed.

Also reuse the weighted moment tail on every measure sigma with the same sign separator:

$$
\sum_{n\ge0}\binom{n+\ell}{\ell}|a_n(\sigma)|^2
 \le\frac{[C(m+\ell+1)]^\ell}{\ell!}Q_H(\sigma),
\qquad \ell\ge0.
\tag{W113}
$$

This follows from binom(n+ell,ell)<=(n+ell)^ell/ell! and the existing weighted tail bound, using (n+ell)^ell<=2^(ell-1)[(n+1)^ell+(ell-1)^ell] when ell>=1. Positive multipliers f_r and (1-z)^ell preserve the same separator, including root atoms. Multiplication by atanh z has separator zp of degree m+1 and the already-owned C log(m+2) norm cost; this is used only where an actual factor1/A accompanies it.

### Strengthen the full-source error on the complete reflected contour

Keep exactly the fixed complex offset bidisc and model Phi1 of W87--W88. The full-to-model comparison can be paid by

$$
\sup|M_A^{\rm g}-M_{A,1}^{\rm g}|
 \le Ce^{-c e^{2A}},
\tag{W114}
$$

in place of W87's coarser exp(-c exp A), without changing its model coefficients or all-N factorial remainder.

Here is the whole-half-line payment. In the direct integral, both source arguments are in the right tail, at least A-O(1), throughout. Their full theta errors relative to the Gaussian factor are bounded by exp(-c exp2A), and the normalized Gaussian integral is already uniformly integrable in W46/W87.

In the reflected integral use the SAME contour y=sqrt(d^2+E s), E=exp(-2A), with the complete even-source product Phi(x+y)Phi(x-y), x=A+(u+v)/2, as in W87. Choose a fixed large Y0 independently of A. On Re y<=Y0, the imaginary part of y is bounded by |Im d|, and both source arguments have real part at least A-O(1)-Y0. The full theta comparison there is exp(-c_Y0 exp2A); its Gaussian product is paid by the existing complete normalized majorant.

On Re y>=Y0, both full Phi and the chosen narrow-strip Phi1 are uniformly bounded for all real source arguments. The x+y factor has bound

$$
C e^{C(A+\Re y)}\exp[-c_0e^{2A+2\Re y}].
$$

The Gaussian congruence costs at most e^{C_0 exp2A+CA}. Fix Y0 large enough that c0 exp(2Y0)>2C0+2. On this part of the curve, |y dy|<=C(1+Re y)d Re y. Integrating the resulting bound, and absorbing fixed exponential/polynomial prefactors, gives Ce^{-c exp2A}. This pays even the region Re(x-y)<0 for both complete and model factors; Phi1 is never treated as even. The other model/source difference term is paid by the same high x+y bound. Thus no reflected exterior is discarded.

Together with the reused scalar Taylor/Stieltjes proof of W87, W114 gives, for every N>=3 with the SAME compatible B_{k,A},

$$
M_A^{\rm g}=S+C_{\rm core}/A+\sum_{1\le k<N}E^kB_{k,A}+R_{N,A},
\quad
\sup|R_{N,A}|\le C^NN!E^N+Ce^{-c e^{2A}}.
\tag{W115}
$$

No finite theta cutoff is declared PSD. The model is only an algebraic expansion device, with its full-source error paid.

### Pay each actual coefficient at its own order

The exact W88 coefficient formulas together with W112--W113 give, for k>=1,

$$
|Q_{\cosh u\cosh v B_{k,A}}(\nu)|
 \le[C(m+k+2)]^k\left(1+\frac{\log(m+k+2)}A\right)Q.
\tag{W116}
$$

All constants are independent of A,k,m. The factorial cancellation has two different payments in the direct and reflected pieces.

For the direct term, choose p,q in{0,1} from the r_a,r_b prefactors, put j=p+q, and let ell be the Taylor order in tau-1. Its E-order is k=ell+j. The Laplace integral contributes ell!, while the exact kernel identity is

$$
\cosh u\cosh v e^{-\ell(u+v)}\operatorname{sech}^{\ell+1}(u-v)
 =\frac{(1-z)^\ell(1-w)^\ell}{(1-zw)^{\ell+1}}.
$$

Use the two actual measures sigma_p=(1-z)^ell f_{2p}(z)nu and sigma_q=(1-z)^ell f_{2q}(z)nu. For p=0 use the identity; for p=1, W112 with r=2 gives norm at most C(m+1). The polynomial multiplier has shift norm at most2^ell. Weighted Cauchy--Schwarz and W113 therefore pay the bilinear coefficient by [C(m+k+2)]^k/ell! times Q. The ell! from integration cancels this denominator.

The three scalar amplitudes (x+0.5log tau)tau^(7/2-j) from W88 have order-ell Taylor coefficients bounded by C^(ell+1)(|x|+1), without an additional ell!. The affine x/A part contributes1 and atanh(z)/(2A),atanh(w)/(2A). The latter use the existing logarithmic norm and the degree-(m+1) separator after multiplication, at cost1+log(m+k+2)/A, not a new fixed power of m. The scalar log tau term has factor1/A and needs no extra moment multiplier. At fixed k only the finitely many prefactor cases occur: ell=k,k-1,k-2.

For the reflected term, reuse precisely W89's stationary bilinear comparison

$$
|B_{h_j\circ\cosh}(\sigma,\tau)|
 \le C^{j+1}\sqrt{Q_S(\sigma)Q_S(\tau)}.
$$

The exact prefactors in W88 produce only these cases (r,s are the exponents in exp(-ru-sv)):

| W88 prefactor | E-order k | (r,s) | scalar factorial |
|---|---:|---|---|
| 1 | j | (j,j) | j! |
| -r_a or -r_b | j+1 | (j+2,j) or (j,j+2) | j! |
| c_*^2 exp(-2(a+b)) | j+2 | (j+2,j+2) | j! |
| -2c_* exp(-(a+b)) s | j+2 | (j+2,j+2) | (j+1)! |

The j=0,k=0 term is the already-separated first core. In every remaining case r+s=2k, |r-k|,|s-k|<=1 and the factorial is at most k!. For k>=2, the denominator from the two W112 bounds is at least (k-1)^k; k!<=(2(k-1))^k cancels it at an exponential-in-k cost. For k=1 the finite cases are checked by their displayed formulas, with r=0 the identity. The numerator is bounded by [C(m+k+2)]^k. The overall1/A from W88 is harmless. This pays the whole reflected coefficient, with no independently optimized measure and no leftover factorial in k. It proves W116 for the existing actual expansion coefficients.

### Pay every fixed exponent below two

For nonzero nu the sharp core and the same Cauchy/moment allowance as W90 give

$$
\begin{aligned}
\frac{Q_{\mathcal K_A^{\rm g}}(\nu)}{Q}
\ge{}&1-\frac{\log(m+1)}{2A}-\frac CA\\
&-\sum_{1\le k<N}e^{-2Ak}[C(m+k+2)]^k
 \left(1+\frac{\log(m+k+2)}A\right)\\
&-C\Lambda^m\left[C^NN!e^{-2AN}+e^{-c e^{2A}}\right].
\end{aligned}
\tag{W117}
$$

Fix delta in(0,2), assume m<=exp((2-delta)A), and choose a fixed sufficiently large D_delta with

$$
N=\left\lceil D_\delta\left(1+\frac{m+1}{A}\right)\right\rceil\ge3.
$$

For k<N, m+k+2<=C_delta(m+1). At a common large A_delta, log[C(m+k+2)]<=(2-delta/2)A; the retained sum is therefore O_delta(exp(-delta A/2)). Its logarithmic factor is uniformly bounded. Likewise log(C^N N!)<=(2-delta/2)AN. Increasing D_delta pays Lambda^m and gives a factorial remainder at most exp(-c_delta A-c_delta m). Finally m=o(exp2A), so Lambda^m exp(-c exp2A)<=exp(-c exp2A/2) at the same common start.

The first line of W117 is at least delta/2-O(1/A). Spend at most delta/4 on all the remaining terms to obtain W109. All estimates concern the SAME actual measure and full kernel. The start depends on fixed delta and fixed support; no quantitative numerical start is supplied.


### One fixed start admits the larger moving sign count

Let C>=1 dominate the fixed constants in W116--W117, and keep the positive source-error constant c separate. There exist fixed c_deg>0 and A_* such that, for every A>=A_* and every real measure in the same polynomial-sign class,

$$
0\le m\le\left\lfloor c_{\rm deg}\frac{e^{2A}\log A}{A}\right\rfloor
\quad\Longrightarrow\quad
Q_{\mathcal K_A^{\rm g}}(\nu)
 \ge\frac{\log A}{8A}Q_H(\nu)>0
\quad(\nu\ne0).
\tag{W118}
$$

The constant c_deg is new notation, distinct from the source's c_*=3/(2pi). All source, support, norm and sign-separator contracts are unchanged. There is no assertion that the source count or the rate is optimal.

To pay the growing-order terms directly, put L=log A, M_A=c_deg exp2A L/A and choose

$$
N=\left\lceil D\,\frac{A+m+1}{L}\right\rceil,
\qquad D\ge\max(4,2\log\Lambda+4).
$$

D is fixed. Increase one A_* so L>=2D, M_A>=1, N>=3 and, for every m<=M_A,

$$
m+N+2\le2M_A,\qquad
\log(CN)\le2A-L/2.
\tag{W119}
$$

These bounds are uniform in the admitted m: the maximum of N is O(D M_A/L+D A/L), so log(CN)<=2A-L+O(1), and (m+N+2)/M_A<=1+D/L+o(1). Their constants depend only on fixed D,c_deg and source constants.

The logarithmic coefficient factor in W117 is at most4. Set

$$
\theta_A=C e^{-2A}(m+N+2)
 \le2C c_{\rm deg}L/A.
$$

For a fixed choice 0<c_deg<=min(1,1/(256C)) and sufficiently large A_*, theta_A<=1/2. Thus every retained coefficient and its log factor are paid by

$$
\sum_{1\le k<N} e^{-2Ak}[C(m+k+2)]^k
 \left(1+\frac{\log(m+k+2)}A\right)
 \le\frac{4\theta_A}{1-\theta_A}
 \le\frac{L}{16A}.
\tag{W120}
$$

The first core in W117 is bounded below by

$$
1-\frac{\log(m+1)}{2A}-\frac CA
 \ge\frac{L-\log L-\log(2c_{\rm deg})-2C}{2A}
 \ge\frac{L}{4A}.
\tag{W121}
$$

Here m+1<=2M_A at the same fixed start.

For the factorial remainder, W119 and log(N!)<=N logN give

$$
\log\left(\Lambda^m C^NN!e^{-2AN}\right)
 \le m\log\Lambda-\frac{L}{2}N
 \le-\frac D2 A-\left(\frac D2-\log\Lambda\right)m-\frac D2
 \le-2(A+m).
$$

Any fixed multiplicative constants in W117 are absorbed by increasing A_*. The complete-source error obeys

$$
\Lambda^m e^{-c e^{2A}}
 \le e^{-c e^{2A}/2},
$$

because m/e^{2A}<=c_deg L/A tends to0. The sum of these two actual remainders is at most L/(16A). Insert W120--W121 into the SAME W117 for the SAME measure to obtain L/(4A)-L/(16A)-L/(16A)=L/(8A), proving W118.

No estimate uniform in a varying delta has been silently assumed. All quantities are directly paid from W117 with one fixed start and explicit moving N. No model is asserted positive independently of the full-source error.


### Sample counts and the remaining sufficient target

For arbitrary complex coefficients on at most
$\lfloor c_{\rm deg}e^{2A}\log A/A\rfloor+1$ distinct sites in the same
physical window, apply the real estimate separately to the real and
imaginary parts. Each measure has a polynomial sign separator of
degree at most one fewer than the site count, and the exact positive
Gaussian transport preserves its signs. There is no internal gap or
density restriction; repeated roots and root atoms remain in the real
measure class. The margin is in the transported Hardy norm. Strictness for a nonzero real measure uses the same compact-moment uniqueness argument as (W91).

For every fixed $\delta\in(0,2)$, the fixed-$\delta$ statement above
retains the stronger margin $\delta/4$. The moving-count proof was
paid directly from the uniform estimate, with one fixed
$c_{\rm deg}$ and start; it was not inferred by substituting a
varying $\delta$.

Conditionally on RH failing, combine the new positive count with
(W108), without changing that theorem's seed-dependent eventual
start. The minimum number of sites required for a local negative
witness exceeds the new admitted count and is at most
$\lceil8(A+1)e^{2A}\rceil$ eventually. The upper bracket bound divided by the lower is $O(A^2/\log A)$. This is a comparison of
bounds, not a measured value or an optimality claim. It supplies no
contradiction.

The complete all-sample sufficient count in (W108), all orders on
one fixed window, and the original signed Robin upper remain unpaid.
The existing geometric-family estimates retain their stated smaller
rate; a larger-rate joint extension is not supplied here. No actual
negative seed or sample, numerical start, effective finite RH test,
identity with the original prime/Robin operator or RH proof is
provided.

## Fewer sites suffice for remote negative theta witnesses

The complete actual source in (W101)--(W108) admits a smaller
conditional negative-witness count. The improvement applies the
classical logarithmic norm of analytic Taylor sections before
evaluating the same negative seed. The complete strip bound,
conformal coordinates and physical stencil are reused. This is a
repository-derived paper application, without a priority or
Lean-verification claim.

Keep exactly the notation of (W101)--(W103): for $A\ge2$,

$$
\begin{gathered}
q_A=(A+1)/A,\qquad
\chi_A(t)=A+q_A^{-1}\operatorname{arctanh}t,\\
F_A(t,s)=\widetilde L_0(\chi_A(t),\chi_A(s)),\qquad
\|F_A\|_{\infty,\mathbb D^2}\le M_A=D(A+1)^5.
\end{gathered}
$$

The fixed real negative seed remains in $(1,2)$, has total
variation one and actual margin $-\varepsilon<0$. Its disc points,
moments $\beta_p$, radius $r_A\le1-e^{-2A}$ and principal form
$Q_{A,n}$ are unchanged. No model replaces the complete source.

### Bound Taylor sections before evaluating near the disc boundary

Let $P_n$ retain the first $n$ Taylor terms in one variable. Use the
classical analytic projection bound

$$
\begin{gathered}
\|P_nf\|_\infty\le\mathsf L_n\|f\|_\infty,\qquad
\mathsf L_n=\int_{-\pi}^{\pi}
 \left|\sum_{j=0}^{n-1}e^{ij\theta}\right|\frac{d\theta}{2\pi}
 \le C\log(n+1),\\
\left\|\frac{f-P_nf}{z^n}\right\|_\infty
 \le(1+\mathsf L_n)\|f\|_\infty.
\end{gathered}
\tag{W122}
$$

The quotient is removable at zero. The finite geometric sum is
bounded by $\min(n,C/|\theta|)$; its integral gives the logarithmic
allowance. For bounded analytic functions on the open disc, use
$f(\rho z)$ with $\rho<1$ and then let $\rho\uparrow1$ to obtain
the projection estimate. On $|z|=\rho$, the quotient is bounded by
$(1+\mathsf L_n)\|f\|_\infty\rho^{-n}$; the maximum principle
followed by $\rho\uparrow1$ proves its full-disc bound. There is
no hidden dependence on an evaluation radius tending to one.
These are classical scalar facts used inside the actual application,
not new generic mathematical declarations.

Apply them sectionwise to $F_A$, and write
$T_n=P_n^{(t)}P_n^{(s)}$. The exact decomposition is

$$
F_A-T_nF_A
 =(I-P_n^{(t)})F_A+P_n^{(t)}(I-P_n^{(s)})F_A.
$$

In the second term, factor out $s^n$ first; it commutes with the
projection in $t$. The two resulting bounds are respectively
$(1+\mathsf L_n)M_Ar^n$ and
$\mathsf L_n(1+\mathsf L_n)M_Ar^n$ on $|t|,|s|\le r<1$.
Consequently

$$
\begin{aligned}
\sup_{|t|,|s|\le r}|F_A-T_nF_A|
 &\le(1+\mathsf L_n)^2M_Ar^n,\\
|Q_{A,n}+\varepsilon|
 &\le C M_A\log^2(n+1)r_A^n.
\end{aligned}
\tag{W123}
$$

The second line uses only the same seed's total variation one.
The unweighted section $T_nF_A$ is exactly the original principal
Taylor block. No filtered block, nonlinear predictor or positivity
assumption is introduced. Unlike the coefficientwise bound in
(W103), this estimate spends no factor $(1-r_A)^{-1}$.

### Reuse the actual physical reconstruction at the smaller count

Set

$$
\widetilde n_A=\left\lceil12e^{2A}\log(A+1)\right\rceil.
\tag{W124}
$$

For $A\ge2$ one has $\log(\widetilde n_A+1)\le C(A+1)$ and
$r_A^{\widetilde n_A}\le(A+1)^{-12}$. Thus

$$
|Q_{A,\widetilde n_A}+\varepsilon|
 \le CD(A+1)^7(A+1)^{-12}
 =CD(A+1)^{-5}\longrightarrow0.
\tag{W125}
$$

After one seed-dependent start this is at most $\varepsilon/4$,
so the same principal block has form at most $-3\varepsilon/4$.
The constant twelve is a sufficient choice, without an optimality
claim or a numerical start.

The reconstruction in (W105)--(W106) uses this actual block margin,
the unchanged coefficient bound $M_A$ and polynomial moment
matching. It does not require the older coefficientwise sufficient
upper bound itself to be small. Insert $n=\widetilde n_A$ in its
same positive stencil scale, real Lagrange weights and complete
high-coefficient allowance. The resulting actual physical form is
at most $-\varepsilon/2$ on at most $\widetilde n_A$ sites in
$(A-w,A+w)$, for any fixed $w>0$. Every mixed high coefficient is
paid as in (W106). The site count is independent of $w$; the
stencil spacing and precision are not. This is the existing
construction, not an executed solver or a stable finite-precision
certificate.

By (W40), a right-half-strip zero supplies the required fixed real negative seed
in $(1,2)$. Therefore

$$
\begin{gathered}
\mathrm{RH\ false}\quad\Longrightarrow\quad
\exists A_\varepsilon\ \forall A\ge A_\varepsilon:\\
\text{a real negative actual }L_0\text{ sample exists in }(A-w,A+w)
\text{ on at most }\left\lceil12e^{2A}\log(A+1)\right\rceil
\text{ sites}.
\end{gathered}
\tag{W126}
$$

No actual negative seed or sample is provided. This reduces the
conditional count from $O(Ae^{2A})$ to $O(e^{2A}\log A)$ and
preserves the same source and quantifiers.

If for some fixed $w>0$ and an unbounded set of centers $A$, the
complete actual kernel is PSD on every real sample of at most
$\widetilde n_A$ sites in $(A-w,A+w)$, then RH follows. This is
the existing cofinal consumer of (W108) with the smaller actual
count; its positivity hypothesis is not established. The
quantifiers still include every location and coefficient at each
admitted count. It is not a finite RH test.

For the same fixed small window as (W118), the already established
positive count is

$$
\mathsf L_A=
 \left\lfloor c_{\rm deg}e^{2A}\frac{\log A}{A}\right\rfloor+1.
$$

Conditionally on RH failing, beyond the maximum of the relevant
starts the minimum local negative-witness site count is greater
than $\mathsf L_A$ and at most $\widetilde n_A$. The upper
bracket bound divided by the lower is now $O(A)$. This compares
bounds, without determining the actual minimum, an optimum or a
contradiction. The existing positive range (W118) has not been
extended or reproved.

The smaller sufficient all-sample positivity range remains unpaid,
as do fixed-window all-order positivity and the original signed
Robin upper. No original prime/Robin operator identity, actual
negative zero, numerical start or RH proof is supplied.

## A larger positive range from the exact first prefactor

On the same fixed small physical window and real polynomial-sign
class as (W118), one fixed $c_{\rm pref}>0$ and one common high
start admit degrees up to
$c_{\rm pref}e^{2A}\sqrt{\log A/A}$, with lower margin
$\log A/(128A)$ in the original Gaussian Hardy metric. The proof
keeps the actual first correction's sign after an exact positive
normalization of the complete kernel.

Reuse actual W88, W110--W116, W118 and W126. This is not an all-order positivity claim for a first-mode reference. The actual full theta kernel and full reflected exterior remain; only an exact positive diagonal normalization changes inside the proof.

### Exact positive normalization of the COMPLETE source

Keep $E=e^{-2A}$, $u=\operatorname{arctanh}z$, $v=\operatorname{arctanh}w$, the same fixed support $[-h,h]$, $c_*=3/(2\pi)$, original $\mathcal K_A^{\rm g}$ and original Gaussian Hardy metric $Q_H$. Write
$$
r_E(z)=c_*E e^{-2u},\quad h_E(z)=(1-r_E(z))^{-1},\qquad
\mathcal K_A^1(z,w)=h_E(z)\mathcal K_A^g(z,w)h_E(w).
$$
On the fixed complex Hardy bidisc, h_E is holomorphic and uniformly bounded at one sufficiently high start. On the real support it is positive. This is a congruence of the COMPLETE actual kernel; Phi1 is not substituted for its source. In physical coordinates it corresponds to D_A^1(u)=D_A^g(u)/(1-c_*e^{-2(A+u)}).

The real degree-m sign contract epsilon p nu>=0 is unchanged for every positive weight used below, including root atoms. If nu_g is the original physical transport and nu_1=(1-r_E)nu_g, then
$$
Q_{\mathcal K_A^g}(\nu_g)=Q_{\mathcal K_A^1}(\nu_1).
\tag{W127}
$$

### An actual weighted logarithmic payment

For $\sigma=(1-z)\nu$, put $b_n=\int z^n\,d\sigma(z)$, and
$$
\mathcal R(\nu)=\sum_{n\ge0}(n+1)b_n^2,
\quad F(w)=\sum_{n\ge0}(n+1)b_n w^n.
$$
The positive factor1-z preserves the same separator degree. The owned moment-radius allowance gives
$$
\sum q^{2n}b_n^2\le9\Lambda^m Q_H(\sigma)\le9\Lambda^m\mathcal R(\nu).
$$
Choose an integer $J$ proportional to $m+1$ with sufficiently large fixed proportionality constant. Split $\sum(n+1)|b_n|$ at $J$. Cauchy--Schwarz against weights $n+1$ bounds the first part by $CJ\sqrt{\mathcal R(\nu)}$. Applying it with weights $q^n$ bounds the tail by $C\Lambda^{m/2}(J+1)q^{-J}\sqrt{\mathcal R(\nu)}$, which has the same allowance. Thus
$$
\sup_{\mathbb D}|F|\le C(m+1)\sqrt{\mathcal R(\nu)},
\qquad \int_{\mathbb D}|F|^2\frac{d\mathcal A}{\pi}=\mathcal R(\nu).
\tag{W128}
$$
The area normalization is explicit. For nonzero $\sigma$, the density $|F|^2/\mathcal R(\nu)$ is a probability density bounded by $C(m+1)^2$. The area of $|1+w|<e^{-s}$ in the disc is at most $\pi e^{-2s}$. The logarithmic layer-cake allowance is therefore
$$
\int_{\mathbb D}\log|1+w|\frac{|F|^2}{\mathcal R}\frac{d\mathcal A}{\pi}
\ge-\log(m+1)-C.
$$
Since $\log|1-w|\le\log2$,
$$
\int_{\mathbb D}\Re\operatorname{arctanh}(w)|F(w)|^2\frac{d\mathcal A}{\pi}
\ge-[\tfrac12\log(m+1)+C]\mathcal R(\nu).
\tag{W129}
$$
This uses the standard Bergman moment identity and elementary area bound inside the actual coefficient payment; it is not delivered as a separate generic theorem.

The identity needed for the source coefficient is exact:
$$
\int_{\mathbb D}\Re\operatorname{arctanh}(w)|F(w)|^2\frac{d\mathcal A}{\pi}
=\sum_{n\ge0}(n+1)b_n\int z^n\operatorname{arctanh}(z)\,d\sigma(z).
\tag{W130}
$$
Integrating $w^j$ against $|F|^2\,d\mathcal A/\pi$ gives $\sum(n+1)b_nb_{n+j}$. Sum over positive odd $j$ with coefficient $1/j$. Actual compact support strictly inside $(-1,1)$ gives absolute moment convergence and justifies the identity and logarithmic integral. With $x=A+(u+v)/2$ and
$$
R(z,w)=\frac{(1-z)(1-w)}{(1-zw)^2},
$$
W129--W130 imply the ACTUAL joint lower bound
$$
Q_{xR/A}(\nu)\ge
[1-\tfrac{\log(m+1)}{2A}-C/A]\mathcal R(\nu).
\tag{W131}
$$
No independently selected profile is used. Degenerate zero measures contribute zero; strictness is only claimed for nonzero final measures.

### Identify the whole first coefficient after congruence

Let
$$
S(u,v)=\operatorname{sech}(u-v),\qquad
h_1(c)=\int_0^\infty(c+\cosh t)^{-2}dt.
$$
From the SAME W88 formulas, the normalized expansion has first correction
$$
\mathcal K_A^1=H+\widetilde C_{\rm core}/A+E\mathcal D_{1,A}
 +\sum_{2\le k<N}E^k\mathcal D_{k,A}+\widetilde R_{N,A},
$$
where the EXACT order-one coefficient is
$$
\mathcal D_{1,A}(z,w)=
\frac{\cosh u\cosh v\,e^{-(u+v)}}{4\pi A}
\left[(7x+1)\operatorname{sech}^2(u-v)+h_1(\cosh(u-v))\right].
\tag{W132}
$$
Detailed order check: the direct tau-amplitude has derivative (7x+1)/2 at tau=1; Q/Y²=(Q cosh²(u-v))^-1 supplies E exp[-(u+v)]/(2pi). Its order-one prefactor term is -(r_a+r_b)xS/A. Expanding h_E(z)h_E(w) cancels exactly this piece. The reflected leading prefactor is (1-r_a)(1-r_b), so its order-one prefactor cancels as well, INCLUDING the first-core T/A part. Its next Stieltjes term is -h_1/(2A Q); subtracting the reflected integral gives the positive sign in W132. The special -2c_*exp[-(a+b)]s prefactor starts only at order E². This is exact coefficient algebra from the full paid expansion, not reference PSD.

The direct part of W132 is
$$
\frac7{4\pi}Q_{xR/A}(\nu)+\frac1{4\pi A}\mathcal R(\nu).
$$
Thus it is nonnegative whenever A>=0.5log(m+1)+C, by W131. Do not assume any sign for the h_1 stationary form. The owned W89 stationary comparison and W112 with r=1 give
$$
\left|Q_{\cosh u\cosh v e^{-(u+v)}h_1(\cosh(u-v))}(\nu)\right|
\le C Q_H(e^{-u}\nu)\le C(m+1)Q_H(\nu).
$$
Therefore the WHOLE first correction satisfies
$$
E Q_{\mathcal D_{1,A}}(\nu)\ge-\frac{CE(m+1)}A Q_H(\nu)
\quad\text{if }A\ge\tfrac12\log(m+1)+C.
\tag{W133}
$$
The O(Em) loss has become O(Em/A) by keeping its actual direct sign and the exact prefactor cancellation; no sign of the full reflected source is postulated.

### Higher coefficients and complete all-order remainder survive

Put barB_0=H+tildeC_core/A and barB_j=cosh u cosh v B_{j,A} for j>=1, as owned in W115--W116. On the fixed complex bidisc their direct W88 coefficients have scalar sup bound C^(j+1)j!, uniform A>=A0. Also
$$
h_E(z)h_E(w)=\sum_{p,q\ge0}(c_*E)^{p+q}f_{2p}(z)f_{2q}(w),
\qquad f_r=e^{-r\operatorname{arctanh}z}.
$$
Collect equal E orders; coefficients D_k are independent of N. Their forms obey
$$
|Q_{\mathcal D_{k,A}}(\nu)|\le[C(m+k+2)]^k
 [1+\log(m+k+2)/A]Q_H(\nu)\quad(k\ge2).
\tag{W134}
$$
Here are the joint/bilinear and remainder payments, so multiplication of an asymptotic series is not silently assumed.

- For each original barB_j, use W116, or the owned absolute logarithmic first-core allowance for j=0. A real symmetric form bounded by D Q_H on the same separator cone has bilinear bound3D sqrt(Q_H(sigma)Q_H(tau)) on any sigma=f nu,tau=g nu with f,g>0: sigma+t tau stays in that cone for t>0, and polarization of Q(sigma+t tau), choosing t=||sigma||_H/||tau||_H, yields the constant3. Zero norm cases are trivial by compact moment uniqueness. This does not apply a full-space operator bound or combine independently attainable sequences.
- W112 pays ||f_{2p}nu||_H<=[C(m+p+1)]^p||nu||_H for p>=1; p=0 is identity. Each convolution term has p+q+j=k, so the total polynomial degree is k. The O((k+1)²) cases and c_* powers are absorbed in C^k. Optional logarithms still carry1/A and preserve the same final bound.
- On the fixed complex bidisc, geometric tails of h_E(z)h_E(w) have bound C^(i+1)E^i. Multiplying the N-term original expansion and truncating the product at order N leaves at most E^N C^N sum_{j<N}j! <=C'^N N!E^N. Multiplying the owned R_N by the uniformly bounded h_E factors preserves its complete source bound.

Consequently for EVERY N>=3 at the SAME high start,
$$
\sup|\widetilde R_{N,A}|\le C^NN!e^{-2AN}+Ce^{-c e^{2A}}.
\tag{W135}
$$
Both coefficient kernels and remainder concern the actual full source. The reflected exterior is paid by unchanged W114, not dropped or evenized. The existing Cauchy/moment allowance on this remainder is C Lambda^m times the displayed sup, in the SAME Hardy metric as W133--W134.

### Spend one common start at the square-root scale

Let $L=\log A$ and let $C\ge1$ dominate all fixed bounds. Choose fixed $c_{\rm pref}>0$ sufficiently small, for example $c_{\rm pref}\le1/(64C)$ after increasing $C$ as necessary. Put
$$
M_A=c_{\rm pref}e^{2A}\sqrt{L/A},\qquad
N=\left\lceil D\frac{A+m+1}L\right\rceil,
\quad D\ge6+3\log\Lambda.
$$
For all $0\le m\le\lfloor M_A\rfloor$, one common high $A_*$ ensures
$$
N\ge3,\quad m+N+2\le2M_A,\quad
\log(CN)\le2A-L/3.
\tag{W136}
$$
Indeed the largest N is O(DM_A/L+DA/L), and log(CN)<=2A-L/2-(log L)/2+O(1). Also (m+N+2)/M_A<=1+D/L+o(1). These statements are uniform over the admitted degrees.

Since m+1<=2M_A, the owned sharp first core gives
$$
1-\frac{\log(m+1)}{2A}-\frac CA
\ge\frac{L-\log L-2\log(2c_{\rm pref})-4C}{4A}
\ge\frac{L}{8A}.
\tag{W137}
$$
At the same start, $A-\tfrac12\log(m+1)-C\ge0$, so the direct first coefficient is nonnegative by W131. W133's remaining reflected allowance is at most L/(32A), uniformly in m, because E(m+1)<=2c_pref sqrt(L/A).

For k>=2 set theta=C E(m+N+2)<=2C c_pref sqrt(L/A). The logarithmic factor in W134 is at most4. At one common high start theta<=1/2; hence
$$
\sum_{2\le k<N}E^k |Q_{\mathcal D_{k,A}}(\nu)|/Q_H(\nu)
\le\frac{4\theta^2}{1-\theta}
\le32C^2c_{\rm pref}^2 L/A\le L/(32A).
\tag{W138}
$$
The fixed c_pref choice above is sufficient, with slack.

For the factorial remainder, W136 and log(N!)<=N log N give
$$
\log(\Lambda^m C^NN!e^{-2AN})
\le m\log\Lambda-\tfrac L3 N
\le-2(A+m).
$$
Since m/e^{2A}<=c_pref sqrt(L/A) tends to0, the complete-source error obeys Lambda^m exp(-c exp2A)<=exp(-c exp2A/2). With all fixed factors restored, the sum of the two remainders is at most L/(32A) at the same start.

Combining W137, W133, W138 and W135 yields
$$
Q_{\mathcal K_A^1}(\nu)\ge\frac{\log A}{32A}Q_H(\nu)>0
\quad(A\ge A_*,\ 0\le m\le\lfloor M_A\rfloor,\ \nu\ne0).
\tag{W139}
$$
There is one fixed c_pref and start, not a varying-delta substitution.

### Return to the ORIGINAL Gaussian Hardy metric and actual sample class

For original nu_g, nu_1=(1-r_E)nu_g preserves the same separator. The norm identity and W112 with r=2 give
$$
\|\nu_1-\nu_g\|_H\le CE(m+1)\|\nu_g\|_H=o(1)\|\nu_g\|_H
$$
uniformly in the admitted range. Increase the SAME fixed start until ||nu_1||_H>=||nu_g||_H/2. By exact W127 and W139,
$$
Q_{\mathcal K_A^g}(\nu_g)\ge\frac{\log A}{128A}Q_H(\nu_g)>0
\quad\left(m\le\left\lfloor c_{\rm pref}e^{2A}\sqrt{\log A/A}\right\rfloor,\ \nu_g\ne0\right).
\tag{W140}
$$
Thus both the source and final metric are unchanged. Repeated roots and atoms at roots, arbitrary density and confluence remain in scope. For arbitrary complex coefficients on at most floor M_A+1 distinct sites in the SAME fixed small physical window, apply W140 separately to the real/imaginary transported measures, each with a separator of degree at most one fewer than its site count. Positive diagonal factors and monotone coordinate changes preserve signs and sites. Nonzero moment norm uses the owned compact moment uniqueness.

This is a genuine range enlargement over W118: M_A/[c_deg e2A logA/A] tends to infinity like a fixed constant sqrt(A/logA). The margin's constant is smaller, explicitly stated. It uses exact first-coefficient signs plus the new weighted logarithmic payment, not an improvement of numerical constants in an old absolute allowance.

Conditionally on RH failing, on this SAME fixed small window, beyond all relevant starts combine W140's admitted positive count with W126's upper ceil12 exp2A log(A+1). The minimum local negative-witness site count lies above the new positive count and below that conditional upper; the upper bracket bound divided by the lower is O(sqrt(A logA)). This compares bounds only, gives no actual minimum/optimum or contradiction, and does not establish the smaller sufficient count's positivity.

No larger-rate multiwindow coupling, full sample schedule positivity, all-order fixed-window PSD, original signed prime/Robin upper or operator identification follows. No actual negative seed/sample/zero, numerical start, finite RH test or Lean/CI/merge certification. Classical Bergman/area/moment tools are reused; this is a repository-derived paper application with no literature-priority claim.

## A second signed correction enlarges the actual theta range

On the same fixed small physical window and real polynomial-sign class as W118 and W140, there are fixed $c_{\rm cub}>0$ and one common sufficiently high start such that degrees up to $c_{\rm cub}e^{2A}(\log A/A)^{1/3}$ have lower margin $\log A/(192A)$ in the original Gaussian Hardy metric. This keeps the complete actual theta source and its reflected exterior.

Reuse W88, W89, W110--W112 and W127--W135. Put $E=e^{-2A}$, $u=\operatorname{arctanh}z$, $v=\operatorname{arctanh}w$, $x=A+(u+v)/2$, $c_0=\cosh(u-v)$ and $c_*=3/(2\pi)$. Keep the exact normalized kernel $\mathcal K_A^1$ of W127, and set
$$
f_r(z)=e^{-r\operatorname{arctanh}z},\qquad
\mathcal J_2(z,w)=\frac{(1-z)^2(1-w)^2}{(1-zw)^3},\qquad
\mathcal J_0(z,w)=f_2(z)f_2(w)H(z,w),
$$
$$
h_j(c)=\int_0^\infty(c+\cosh t)^{-j-1}\,dt.
$$
Here $h_0$ is the function $\Psi$ from W88. Constants below depend only on the already fixed window and source bounds, not on the admitted degree or the truncation order.

### The complete second coefficient after the exact normalization

The whole order-two coefficient in the same expansion as W132--W135 is
$$
\begin{aligned}
\mathcal D_{2,A}(z,w)={}&
\frac{35x+12}{16\pi^2A}\mathcal J_2(z,w)
+\frac{c_*x}{\pi A}\mathcal J_0(z,w)\\
&+\frac{\cosh u\cosh v\,e^{-2(u+v)}}A
\left[\frac{c_*}{2\pi}h_0(c_0)-\frac1{4\pi^2}h_2(c_0)\right].
\end{aligned}
\tag{W141}
$$
To identify it from the exact W88 amplitudes, write $\tau=1+t$, $s_a=r_a/(1-r_a)$ and $s_b=r_b/(1-r_b)$. The normalized direct amplitude is
$$
(x+\tfrac12\log\tau)
\left[\tau^{7/2}+(s_a+s_b)t\tau^{5/2}+s_as_b t^2\tau^{3/2}\right].
$$
The main $t^2$ coefficient is $35x/8+3/2$. Integration supplies $2!Q^{-2}c_0^{-3}$, where $Q=2\pi e^{a+b}$, and
$$
\cosh u\cosh v\,e^{-2(u+v)}\operatorname{sech}^3(u-v)=\mathcal J_2(z,w).
$$
This gives the first term of W141. The leading $xt$ term in the second summand uses $s_a+s_b=r_a+r_b+O(E^2)$ and
$$
r_a+r_b=2c_*E e^{-(u+v)}c_0.
$$
Its factor $Q^{-1}c_0^{-2}$ gives $(c_*/\pi)(x/A)\mathcal J_0$. Higher terms from $s_a+s_b$ start at order $E^3$ after integration; $s_as_b t^2$ starts at order $E^4$.

For the reflected integral, the normalized exact prefactor is
$$
1-\frac{2c_*e^{-(a+b)}s}{(1-r_a)(1-r_b)}.
$$
The unmodified Stieltjes term with $j=2$, after subtraction, gives $-h_2/(AQ^2)$. The special $s$ prefactor first contributes at this same order, with positive sign after subtraction, giving $c_*e^{-2(u+v)}h_0/(2\pi A)$. Its denominator correction and higher Stieltjes terms start at order $E^3$. Thus W141 retains both reflected contributions and all normalization terms of order two; it assumes no positivity of a first-mode reference.

### The weighted logarithmic payment for the second direct term

For $\sigma=(1-z)^2\nu$, define
$$
b_n=\int z^n\,d\sigma(z),\qquad
d_n=\binom{n+2}{2},\qquad
\mathcal E_2=Q_{\mathcal J_2}(\nu)=\sum_{n\ge0}d_nb_n^2,\qquad
G(w)=\sum_{n\ge0}d_nb_nw^n.
$$
The positive multiplier preserves the same separator degree, including repeated roots and atoms at roots. Use the probability measure
$$
d\mu_2(w)=2(1-|w|^2)\frac{d\mathcal A(w)}\pi,\qquad
\int_{\mathbb D}|w|^{2n}\,d\mu_2(w)=\frac1{d_n}.
$$
The existing moment-radius bound supplies $\sum q^{2n}b_n^2\le9\Lambda^m Q_H(\sigma)\le9\Lambda^m\mathcal E_2$. Split $\sum d_n|b_n|$ at an integer $J$ proportional to $m+1$. Cauchy--Schwarz bounds its first part by $CJ^{3/2}\sqrt{\mathcal E_2}$, since $\sum_{n<J}d_n\le CJ^3$, and its tail by
$$
C\Lambda^{m/2}(J+1)^2q^{-J}\sqrt{\mathcal E_2}.
$$
Choose the fixed proportionality constant large enough that $\Lambda^{m/2}(J+1)^{1/2}q^{-J}$ stays bounded uniformly for $m\ge0$. Consequently
$$
\int_{\mathbb D}|G|^2\,d\mu_2=\mathcal E_2,\qquad
\sup_{\mathbb D}|G|^2\le C(m+1)^3\mathcal E_2.
\tag{W142}
$$
For $0<\varepsilon\le1$, the region $|1+w|<\varepsilon$ has $\mu_2$-mass at most $4\varepsilon^3$: on it $1-|w|^2\le2\varepsilon$ and its Euclidean area is at most $\pi\varepsilon^2$. For nonzero $\sigma$, the probability bound in the logarithmic layer-cake argument is therefore $\min(1,C(m+1)^3e^{-3s})$. As in W129 this gives
$$
\int_{\mathbb D}\Re\operatorname{arctanh}(w)|G(w)|^2\,d\mu_2(w)
\ge-[\tfrac12\log(m+1)+C]\mathcal E_2.
$$
Indeed $\log|1-w|\le\log2$, while the negative part of $\log|1+w|$ costs at most $\log(m+1)+C$. Orthogonality gives
$$
\int_{\mathbb D}w^j|G(w)|^2\,d\mu_2(w)
=\sum_{n\ge0}d_nb_nb_{n+j}.
$$
Thus the moment identity used in W130 applies with weights $d_n$. Compact real support strictly inside $(-1,1)$ gives absolute convergence. The actual joint lower bound is
$$
Q_{x\mathcal J_2/A}(\nu)\ge
\left[1-\frac{\log(m+1)}{2A}-\frac CA\right]Q_{\mathcal J_2}(\nu).
\tag{W143}
$$
For $\mathcal J_0$, apply the existing W110 Hardy logarithmic allowance directly to $f_2\nu$, with the same separator. It supplies the same bracket times $Q_H(f_2\nu)$, after increasing $C$. Zero measures contribute zero. These classical weighted moments and endpoint-volume bounds are used inside the source-specific second-coefficient payment, rather than introduced as an unused generic criterion.

### Keep both direct signs and pay the reflected parts

If $A\ge\tfrac12\log(m+1)+C$, W143 and the preceding $\mathcal J_0$ allowance make the entire direct part of W141 nonnegative. Its $12\mathcal J_2$ term is also nonnegative. The first direct correction is already nonnegative by W131--W133.

No sign is assigned to the stationary forms involving $h_0$ or $h_2$. The existing W89 comparison bounds each reflected form in W141 by $CQ_H(f_2\nu)$ in absolute value. W112 with $r=2$ pays this by $C(m+1)^2Q_H(\nu)$. Together with W133,
$$
E Q_{\mathcal D_{1,A}}(\nu)+E^2Q_{\mathcal D_{2,A}}(\nu)
\ge-\frac CA\left[E(m+1)+E^2(m+1)^2\right]Q_H(\nu).
$$
Under the same condition $A\ge\tfrac12\log(m+1)+C$, combining this with W111, W134 and W135 gives, for every $N\ge3$ at the same start and every nonzero measure in the stated sign class,
$$
\begin{aligned}
\frac{Q_{\mathcal K_A^1}(\nu)}{Q_H(\nu)}\ge{}&
1-\frac{\log(m+1)}{2A}-\frac CA
-\frac CA\left[E(m+1)+E^2(m+1)^2\right]\\
&-\sum_{3\le k<N}E^k[C(m+k+2)]^k
\left[1+\frac{\log(m+k+2)}A\right]\\
&-C\Lambda^m\left[C^NN!E^N+e^{-c e^{2A}}\right].
\end{aligned}
\tag{W144}
$$
All terms concern the same actual measure. The uniform suppliers W134--W135 hold before the former degree cap is selected; their coefficient, all-$N$ remainder and complete reflected-exterior bounds are reused unchanged.

### One common start for the cube-root range

Put $L=\log A$ and fix $C\ge1$ dominating the preceding bounds. Choose a fixed sufficiently small $c_{\rm cub}>0$, for example $c_{\rm cub}\le1/(64C)$ after increasing $C$, and set
$$
M_A=c_{\rm cub}e^{2A}(L/A)^{1/3},\qquad
N=\left\lceil D\frac{A+m+1}L\right\rceil,\qquad D\ge8+4\log\Lambda.
$$
For all $0\le m\le\lfloor M_A\rfloor$, one common high start ensures
$$
N\ge3,\qquad m+N+2\le2M_A,\qquad
\log(CN)\le2A-L/4.
\tag{W145}
$$
The largest $N$ is $O(DM_A/L+DA/L)$, so $\log(CN)\le2A-L/3-(2/3)\log L+O(1)$, while $(m+N+2)/M_A\le1+D/L+o(1)$. These estimates are uniform over the admitted degrees. Since $m+1\le2M_A$,
$$
1-\frac{\log(m+1)}{2A}-\frac CA
\ge\frac{L-\log L-3\log(2c_{\rm cub})-6C}{6A}
\ge\frac{L}{12A}.
\tag{W146}
$$
In particular both direct-sign thresholds hold. Write $\xi=E(m+1)\le2c_{\rm cub}(L/A)^{1/3}$. At the same start the reflected loss $C(\xi+\xi^2)/A$ is at most $L/(48A)$. For $\vartheta=CE(m+N+2)\le2Cc_{\rm cub}(L/A)^{1/3}$, the logarithmic coefficient factor in W144 is at most $4$ and $\vartheta\le1/2$. Hence
$$
\sum_{3\le k<N}E^k[C(m+k+2)]^k
\left[1+\frac{\log(m+k+2)}A\right]
\le\frac{4\vartheta^3}{1-\vartheta}
\le64C^3c_{\rm cub}^3\frac LA\le\frac{L}{48A}.
$$
For the factorial remainder, W145 gives
$$
\log(\Lambda^m C^NN!e^{-2AN})
\le m\log\Lambda-\tfrac L4N\le-2(A+m).
$$
Also $m/e^{2A}\le c_{\rm cub}(L/A)^{1/3}\to0$, so $\Lambda^m e^{-c e^{2A}}\le e^{-c e^{2A}/2}$ at the same start. With all fixed factors restored, the two remainders together cost at most $L/(48A)$. Inserting the three allowances in W144 yields
$$
Q_{\mathcal K_A^1}(\nu)\ge\frac{\log A}{48A}Q_H(\nu)>0
\quad(A\ge A_*,\ 0\le m\le\lfloor M_A\rfloor,\ \nu\ne0).
\tag{W147}
$$
This uses one fixed constant and common start in the uniform estimate.

### Return to the original metric and actual sample class

Use the exact W127 transport $\nu_1=(1-r_E)\nu_g$ and the existing W140 norm-return argument. W112 with $r=2$ gives
$$
\|\nu_1-\nu_g\|_H\le CE(m+1)\|\nu_g\|_H=o(1)\|\nu_g\|_H
$$
uniformly in the new range. Increase the same fixed start until $Q_H(\nu_1)\ge Q_H(\nu_g)/4$. Equations W127 and W147 then give
$$
Q_{\mathcal K_A^g}(\nu_g)\ge\frac{\log A}{192A}Q_H(\nu_g)>0,
\qquad
0\le m\le\left\lfloor c_{\rm cub}e^{2A}\left(\frac{\log A}{A}\right)^{1/3}\right\rfloor,
\quad A\ge A_*,\quad\nu_g\ne0.
\tag{W148}
$$
Both the complete actual source and the final original Gaussian Hardy metric are unchanged. Repeated roots, atoms at roots, arbitrary density and confluence remain included. For arbitrary complex coefficients on at most $\lfloor M_A\rfloor+1$ distinct sites in this same fixed small physical window, apply W148 to the real and imaginary transported measures, whose separator degrees are at most one fewer than the site count. No internal gap is required. Strictness uses the existing compact moment uniqueness for nonzero measures.

Compared with W140, the admitted degree increases by a factor of order $(A/\log A)^{1/6}$, which tends to infinity; the margin constant is smaller. The additional input is the whole actual second coefficient and its weighted logarithmic payment. The first correction, higher coefficient bounds, complete remainders and norm return are reused.

If a nontrivial zeta zero lies in the right half-strip, on this same fixed small window beyond all relevant starts, W126 and W148 put the minimum local negative-witness site count between the new positive count and the conditional upper count $\lceil12e^{2A}\log(A+1)\rceil$. The ratio of these bracket bounds is $O(A^{1/3}(\log A)^{2/3})$. This compares bounds only; it supplies no actual minimum, optimum, contradiction or negative seed/sample. Positivity for the sufficient full count, a larger-rate multiwindow estimate and all-order positivity and the original signed Robin upper remain unproved. No numerical start, effective finite RH test or Lean certification is supplied. Classical weighted moment and logarithmic tools are reused in this repository-derived paper application, with no literature-priority claim.

## Localized filtering gives a smaller actual negative-witness horizon

For each fixed real negative seed of the complete actual theta kernel in $(1,2)$, with total variation one and margin $-\varepsilon<0$, there is a fixed $C_\varepsilon>0$ such that every center $A\ge2$ admits a real negative sample in any fixed window $(A-w,A+w)$ on at most $\lceil C_\varepsilon e^{2A}\rceil$ sites. The count improves W126 by a factor of order $\log A$ for the same fixed seed. Its constant depends on the unknown seed margin; no universal fixed constant is asserted.

Reuse W40, the complete strip bound W101, the exact moving pullback and seed W102, and the real physical reconstruction W105--W106. The additional estimate uses local angular growth and classical localized Jackson filtering. The actual kernel, both direct and reflected terms, and its original quadratic form remain unchanged.

### Local angular control from the complete source

Keep $q_A=(A+1)/A$, $\chi_A(t)=A+q_A^{-1}\operatorname{arctanh}t$ and $F_A(t,s)=\widetilde L_0(\chi_A(t),\chi_A(s))$. For real $a,b\in[1,2]$, write $t_a=\tanh(q_A(a-A))$ and define $t_b$ similarly. Their radii are at most $\tanh A$. Put $K=e^{2A}$ and $\Delta=K(|\theta|+|\phi|)$ for $\theta,\phi\in[-\pi,\pi]$.

For $z=t_ae^{i\theta}$ and $r=|t_a|$, the exact Cayley identity gives
$$
\cos(2\Im\operatorname{arctanh}z)
=\frac{1-r^2}{|1-z^2|}
\ge\frac1{1+2r^2|\sin\theta|/(1-r^2)}
\ge\frac1{1+K|\theta|}.
$$
Here $2r^2/(1-r^2)\le2\sinh^2 A\le K$. Dividing the imaginary part by $q_A\ge1$ increases the cosine. Apply W101 with $\eta$ the larger absolute imaginary part of the two physical arguments, using continuity when $\eta=0$. It follows that
$$
|F_A(t_ae^{i\theta},t_be^{i\phi})|\le D(1+\Delta)^5.
\tag{W149}
$$
This is a local angular bound for the complete kernel, uniform in $A,a,b$ and both angles. It does not spend the larger global bidisc bound $D(A+1)^5$.

Along the same angular curve,
$$
\left|\frac{d}{d\theta}\chi_A(t_ae^{i\theta})\right|
\le\frac{r}{q_A(1-r^2)}\le K.
$$
For $\Delta\le1/8$, the physical arguments stay in a fixed compact neighborhood of $[1,2]$ strictly inside the original holomorphic strip. Its fixed derivative bound gives a Lipschitz allowance $C\Delta$. For $\Delta\ge1/8$, use W149 and $|L_0(a,b)|\le D$. Thus one fixed source constant gives
$$
|F_A(t_ae^{i\theta},t_be^{i\phi})-L_0(a,b)|
\le C(\Delta+\Delta^5).
\tag{W150}
$$
The constants have no dependence on $A$, seed size or margin.

### A classical localized filter and its actual-source consumer

For an integer $N\ge2$, use the normalized eighth-power Jackson kernel
$$
J_N(\theta)=c_N\left|\sum_{j=0}^{N-1}e^{ij\theta}\right|^8,
\qquad \int_{-\pi}^{\pi}J_N(\theta)\frac{d\theta}{2\pi}=1.
$$
It is real, even and nonnegative, of trigonometric degree $d=4(N-1)$. Its standard localization and moment bounds are
$$
J_N(\theta)\le CN(1+N|\theta|)^{-8},\qquad
\int_{-\pi}^{\pi}|\theta|^jJ_N(\theta)\frac{d\theta}{2\pi}
\le C_jN^{-j}\quad(j=1,5).
\tag{W151}
$$
Reuse [D. Leviatan, O. V. Motorna and I. A. Shevchuk, *Fast Decreasing Trigonometric Polynomials and Applications*, J. Fourier Anal. Appl. 30, article 28 (2024), p. 2, equations (1.1)--(1.5)](https://doi.org/10.1007/s00041-024-10080-4), with $n=N$, $\beta=4$ and derivative order $\nu=0$. Their normalization is $\pi^{-1}\int J_{N,4}=1$; the present kernel is $2J_{N,4}$ so that its mass relative to $d\theta/(2\pi)$ is one. The first and fifth moment bounds follow by integrating their pointwise bounds. These classical scalar inputs are reused without a priority claim.

Let $\lambda_p=\int J_N(\theta)e^{ip\theta}\,d\theta/(2\pi)$. Then $\lambda_p$ is real, $|\lambda_p|\le1$, and $\lambda_p=0$ for $|p|>d$. Convolving the actual series $F_A(t,s)=\sum c_{pq}^{(A)}t^ps^q$ in both angular variables gives the finite polynomial
$$
F_{A,N}^{J}(t,s)=\sum_{0\le p,q\le d}
c_{pq}^{(A)}\lambda_p\lambda_qt^ps^q.
$$
Absolute convergence on each seed radius justifies termwise integration. This is a diagonal congruence of the original principal coefficient block. It is not a replacement kernel assumed positive. Integrate W150 against the two probability kernels, using W151 and $(x+y)^5\le16(x^5+y^5)$:
$$
\sup_{a,b\in[1,2]}
|F_{A,N}^{J}(t_a,t_b)-L_0(a,b)|
\le C\left[\frac{e^{2A}}N+\left(\frac{e^{2A}}N\right)^5\right].
\tag{W152}
$$
The local source bound is essential here. A bounded projection norm applied only to $D(A+1)^5$ would not give this estimate.

### A finite filtered block retains an actual negative margin

Fix the real seed W102, with $a_\ell\in(1,2)$, $\sum_\ell|b_\ell|=1$ and actual form $-\varepsilon<0$. Set
$$
\beta_p=\sum_\ell b_\ell t_\ell^p,\qquad
\widehat\beta_p=\lambda_p\beta_p,\qquad n=d+1=4N-3.
$$
Equation W152 gives
$$
Q_{A,N}^{J}=\sum_{p,q<n}c_{pq}^{(A)}\widehat\beta_p\widehat\beta_q,
\qquad |Q_{A,N}^{J}+\varepsilon|
\le C\left[\frac{e^{2A}}N+\left(\frac{e^{2A}}N\right)^5\right].
\tag{W153}
$$
Choose a fixed $B_\varepsilon\ge\max(2,8C/\varepsilon)$ and $N=\lceil B_\varepsilon e^{2A}\rceil$. Then $Q_{A,N}^{J}\le-3\varepsilon/4$ for every $A\ge2$, and
$$
n=4N-3\le(4B_\varepsilon+1)e^{2A}.
\tag{W154}
$$
Only the witness vector has been filtered; the principal matrix is the original actual one. No actual seed or numerical margin has been supplied.

### Real physical reconstruction of the filtered vector

Adapt only the moment input of W105--W106. On real polynomials define
$$
\mathcal T_N(P)=\sum_\ell b_\ell\int_{-\pi}^{\pi}
J_N(\theta)P(t_\ell e^{i\theta})\frac{d\theta}{2\pi}.
$$
Evenness makes this functional real. It satisfies $\mathcal T_N(z^p)=\widehat\beta_p$ and
$$
|\mathcal T_N(P)|\le\sup_{|z|\le r_A}|P(z)|.
$$
The interpolation estimate needs this bound; it does not need positive real support for the functional.

Keep $M_A=D(A+1)^5$, $E_A=(1-r_A)^{-1}$, and any fixed $w>0$. Use exactly W105's positive stencil scale $h$ with this $n$ and $\varepsilon$, real nodes $x_j=jh/(n-1)$, and real Lagrange polynomials $\ell_j$. Set
$$
\alpha_j=\mathcal T_N(\ell_j)
=\sum_{p<n}\lambda_p\beta_p[z^p]\ell_j(z).
$$
These weights are real and match $\widehat\beta_p$ for $p<n$. The same W105 mass bound holds on the complex disc: each numerator factor is at most $1+h\le3/2$, while the real denominators and factorial estimate are unchanged. Thus $\sum_j|\alpha_j|\le(10/h)^{n-1}$. Since $|\widehat\beta_p|\le r_A^p$, the low absolute moment sum is at most $E_A$. The existing high-tail estimate gives
$$
H\le2\,10^{n-1}h\le
\min\left(1,\frac{\varepsilon}{8M_A(E_A+1)}\right).
$$
For the actual physical measure $\nu_A=\sum_j\alpha_j\delta_{\chi_A(x_j)}$, W106's complete coefficient allowance therefore yields
$$
|Q_{L_0}(\nu_A)-Q_{A,N}^{J}|
\le M_A(2E_AH+H^2)\le\varepsilon/4,
\qquad Q_{L_0}(\nu_A)\le-\varepsilon/2<0.
\tag{W155}
$$
Every node lies in $[A,A+w)\subset(A-w,A+w)$ and the site count is at most $n$. Every mixed high coefficient remains paid. Tiny gaps and enormous weights are allowed as in the existing reconstruction; no solver execution or stable finite-precision certificate is asserted.

### The conditional horizon and the remaining positive-range gap

Under the right-half-strip zero condition, W40 supplies the fixed seed in $(1,2)$. With $C_\varepsilon=4B_\varepsilon+1$, W154--W155 imply
$$
\begin{gathered}
\mathrm{RH\ false}\ \Longrightarrow\ \exists C_\varepsilon>0\ \forall A\ge2\ \forall w>0:\\
\text{a real negative actual }L_0\text{ sample exists in }(A-w,A+w)
\text{ on at most }\lceil C_\varepsilon e^{2A}\rceil\text{ sites}.
\end{gathered}
\tag{W156}
$$
The sample may depend on $A,w$ and the seed. The constant depends on the seed margin but not on $A$ or $w$; spacing and weights depend on $w$. This reduces the fixed-seed horizon from W126's $O(e^{2A}\log A)$ to $O_\varepsilon(e^{2A})$ without asserting a universal margin or count constant.

For any fixed $w>0$, suppose $A_j\to\infty$ and the actual kernel is PSD for every real sample of at most $n_j$ sites in $(A_j-w,A_j+w)$, with $n_je^{-2A_j}\to\infty$. Then RH follows: if it failed, the one fixed seed would give a fixed $C_\varepsilon$, eventually below $n_je^{-2A_j}$. Thus any predetermined divergent factor $g(A)$ in $n_A=\lceil e^{2A}g(A)\rceil$ gives a sufficient cofinal all-sample positivity schedule. Its positivity is unproved. A fixed universal constant times $e^{2A}$ is not shown sufficient by this argument.

On the same fixed small window as W148, conditional on a right-half-strip zero and beyond that theorem's common start, the minimum negative-witness count is greater than $\lfloor c_{\rm cub}e^{2A}(\log A/A)^{1/3}\rfloor+1$ and at most $\lceil C_\varepsilon e^{2A}\rceil$. The ratio of these bounds is $O_\varepsilon((A/\log A)^{1/3})$. This improves the preceding bracket comparison by a factor $\log A$, and compares bounds only. It determines neither an actual minimum nor an optimum or contradiction. W148's positive range is unchanged. The sufficient full count, all-order and larger-rate multiwindow positivity and original signed prime/Robin upper remain unproved. No actual negative seed/sample, numerical negative margin, numerical $C_\varepsilon$ or W148 positive start, effective finite RH test, Lean certification or literature-priority claim is supplied. Classical Jackson localization, the complete-source strip bound and the physical reconstruction are reused; W149--W155 supply their actual-source interface.

## Logarithmic centering pays the actual third theta correction

On the same fixed small physical window and real polynomial-sign class as W148, there are a fixed $c_4>0$ and one common sufficiently high start such that degrees up to $c_4e^{2A}(\log A/A)^{1/4}$ have positive margin $\log A/(256A)$ in the original Gaussian Hardy metric. The additional payment controls an indefinite rank-one term in the actual third coefficient; that term is not assumed nonnegative. The complete actual theta source and its reflected exterior remain.

Reuse W88, W89, W110--W112, W127, W131, W134--W135 and W141--W144. Keep $E=e^{-2A}$, $u=\operatorname{arctanh}z$, $v=\operatorname{arctanh}w$, $x=A+(u+v)/2$, $c_0=\cosh(u-v)$ and $f_r=e^{-r\operatorname{arctanh}z}$. Put
$$
R(z,w)=\frac{(1-z)(1-w)}{(1-zw)^2},\quad
R_2(z,w)=f_2(z)f_2(w)R(z,w),\quad
J_3(z,w)=\frac{(1-z)^3(1-w)^3}{(1-zw)^4},
$$
$$
g(z)=\cosh u\,e^{-3u}=\frac{1-z}{(1+z)^2},\qquad
h_j(c)=\int_0^\infty(c+\cosh t)^{-j-1}\,dt.
$$

### Identify the whole normalized third coefficient

In the same compatible complete-source expansion of $\mathcal K_A^1$, the whole third coefficient is
$$
\begin{aligned}
\mathcal D_{3,A}(z,w)={}&
\frac{105x+71}{64\pi^3A}J_3(z,w)
+\frac{3(2x+1)}{4\pi^3A}R_2(z,w)
+\frac{9x}{2\pi^3A}g(z)g(w)\\
&+\frac{g(z)g(w)}{8\pi^3A}
\left[3h_3(c_0)-6h_1(c_0)+18c_0h_0(c_0)\right].
\end{aligned}
\tag{W157}
$$
Use the normalized W141 amplitude with $\tau=1+t$ and $s_a=r_a/(1-r_a)$. The main cubic coefficient of $(x+\tfrac12\log\tau)\tau^{7/2}$ is $35x/16+71/48$; its factor $3!/(2\pi)^3$ gives the first term of W157. The first $s_a+s_b$ term at Taylor order two contributes $c_*(5x+1)R_2/(2\pi^2A)$. Its second geometric term $r_a^2+r_b^2$, at Taylor order one, contributes
$$
\frac{c_*^2x}{\pi A}[2g(z)g(w)-R_2(z,w)],\qquad c_*=\frac3{2\pi},
$$
using $\cosh(2(u-v))=2c_0^2-1$. Combining these two contributions gives the displayed $R_2$ and rank-one terms. The product $s_as_bt^2$ starts at order $E^4$.

For the reflected part, the unmodified Stieltjes term with $j=3$ contributes $3h_3g(z)g(w)/(8\pi^3A)$ after subtraction. The special $s$ prefactor contributes $-c_*h_1g(z)g(w)/(2\pi^2A)$ through $j=1$, and $c_*^2c_0h_0g(z)g(w)/(\pi A)$ through its first denominator correction $r_a+r_b$. These are all the reflected contributions of order three. The complete-source error is still paid by W135.

### Center the actual scalar rank observable

Write $T=m+1$, $\eta_m=A-\tfrac12\log T$, $a_n=\int z^n\,d\nu$ and $Q=Q_H(\nu)$. The existing actual moment-radius bound gives $\sum q^{2n}a_n^2\le9\Lambda^mQ$. Exact coefficients are
$$
[z^n]g=(-1)^n(2n+1),\qquad
[z^n](ug)=(-1)^n[-(2n+1)S_n+2\lceil n/2\rceil],
\qquad S_n=\sum_{\substack{1\le j\le n\\j\text{ odd}}}\frac1j.
$$
Here $S_0=0$ and $S_n=\tfrac12\log(n+1)+O(1)$. For classical logarithmic coefficient background, see [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (2009), p. 385, Theorem VI.2, equation (21)](https://algo.inria.fr/flajolet/Publications/book.pdf). The uniform estimate below uses the exact harmonic coefficients, without importing asymptotic uniformity in a moving parameter. Thus the coefficient $v_{T,n}$ of $(u+\tfrac12\log T)g$ obeys
$$
|v_{T,n}|\le C(n+1)[1+|\log((n+1)/T)|].
$$
For $J=\lceil C_0T\rceil$ with fixed sufficiently large $C_0$, the squared coefficient sum for $n<J$ is at most $CT^3$. This uses the integrability of $y^2(1+|\log y|)^2$ near zero. Weighted Cauchy--Schwarz and the same moment tail bound the remaining scalar pairing by
$$
C\Lambda^{m/2}q^{-J}(J+1)
[1+|\log((J+1)/T)|]\sqrt Q\le CT^{3/2}\sqrt Q.
$$
The fixed choice of $C_0$ absorbs the exponential factor uniformly in $m\ge0$. All series pairings converge absolutely on the actual compact support. Consequently the same measure satisfies
$$
V_T=\int(u+\tfrac12\log T)g\,d\nu,
\qquad |V_T|\le CT^{3/2}\sqrt{Q_H(\nu)}.
\tag{W158}
$$
For $G=\int g\,d\nu$ and $\eta_m>0$, the actual troublesome form is exactly
$$
Q_{xgg/A}(\nu)=\frac{\eta_mG^2+GV_T}{A}
\ge-\frac{V_T^2}{4A\eta_m}
\ge-\frac{CT^3}{A\eta_m}Q_H(\nu).
\tag{W159}
$$
This completes a square on jointly realized observables. Bounding $ug$ and $g$ separately would retain an unnecessary logarithmic loss. The rank term itself is not declared positive, and no independently optimized profile is substituted.

### Pay the other direct terms and the full reflected coefficient

Apply W131 directly to $f_2\nu$ to obtain the bracket $1-\log T/(2A)-C/A$ for $xR_2/A$. For $J_3$, the concrete weighted-log input is
$$
\sigma=(1-z)^3\nu,\quad b_n=\int z^n\,d\sigma,\quad
d_n=\binom{n+3}{3},\quad
G_3(w)=\sum_{n\ge0}d_nb_nw^n,\quad
d\mu_3=3(1-|w|^2)^2\frac{d\mathcal A}{\pi}.
$$
The radial moments are $1/d_n$. The same split as W142 gives $\int|G_3|^2d\mu_3=Q_{J_3}(\nu)$ and $\sup|G_3|^2\le CT^4Q_{J_3}(\nu)$, since $\sum_{n<J}d_n=O(J^4)$. Its tail before absorption is $C\Lambda^{m/2}(J+1)^3q^{-J}\sqrt{Q_{J_3}(\nu)}$, absorbed into $CT^2\sqrt{Q_{J_3}(\nu)}$ at $J=\lceil C_0T\rceil$. Endpoint balls $|1+w|<\varepsilon$ have $\mu_3$-mass at most $12\varepsilon^4$. The existing layer-cake argument therefore uses $\min(1,CT^4e^{-4s})$ and retains exactly the coefficient $1/2$ before $\log T$. The same weighted moment identity gives
$$
Q_{xJ_3/A}(\nu)\ge
\left[1-\frac{\log T}{2A}-\frac CA\right]Q_{J_3}(\nu).
\tag{W160}
$$
When $\eta_m\ge C$, both these direct pieces, including their positive constant parts in W157, are nonnegative. The classical weighted-moment mechanism is used inside the actual coefficient payment. No unused generic statement is introduced, and positive multipliers preserve the same separator, including repeated roots and root atoms.

For the reflected terms, W89 bounds the $h_3$ and $h_1$ forms by $CQ_H(f_3\nu)$. Express the $c_0h_0$ term as the average of the $h_0$ stationary bilinear forms on the two actual weighted measures $f_2\nu$ and $f_4\nu$, with the same cosh transports. W89 bounds it by $C\sqrt{Q_H(f_2\nu)Q_H(f_4\nu)}$. W112 with $r=2,3,4$ pays all of these by $CT^3Q$. The whole reflected third loss is therefore at most $CT^3Q/A$; no stationary sign is assumed.

Combining W157--W160 with W144 and the unchanged coefficient and remainder suppliers gives, for every nonzero measure in the stated sign class, every $N\ge4$, $\eta_m\ge C$ and the same high source start,
$$
\begin{aligned}
\frac{Q_{\mathcal K_A^1}(\nu)}Q\ge{}&
1-\frac{\log T}{2A}-\frac CA
-\frac CA[\xi+\xi^2+\xi^3]-\frac{C\xi^3}{A\eta_m}\\
&-\sum_{4\le k<N}E^k[C(m+k+2)]^k
\left[1+\frac{\log(m+k+2)}A\right]\\
&-C\Lambda^m[C^NN!E^N+e^{-c e^{2A}}],\qquad\xi=ET.
\end{aligned}
\tag{W161}
$$
Every term concerns the same actual measure and complete kernel. The uniform suppliers hold before any degree cap is selected.

### One common start at the fourth-root scale

Let $L=\log A$, fix $C\ge1$ dominating the bounds, choose a fixed sufficiently small $c_4>0$, for example $c_4\le1/(64C)$ after increasing $C$, and take $D\ge10+5\log\Lambda$. Set
$$
M_A=c_4e^{2A}(L/A)^{1/4},\qquad
N=\left\lceil D\frac{A+m+1}L\right\rceil.
$$
Uniformly for $0\le m\le\lfloor M_A\rfloor$, one common high start ensures
$$
N\ge4,\quad m+N+2\le2M_A,\quad\log(CN)\le2A-L/5,
\qquad 1-\frac{\log T}{2A}-\frac CA\ge\frac{L}{16A}.
\tag{W162}
$$
The largest $\log(CN)$ is at most $2A-L/4-(3/4)\log L+O(1)$. The core is at least $[L-\log L-4\log(2c_4)-8C]/(8A)$. Thus $\eta_m\ge L/16$ and all direct-sign thresholds hold at the same start.

The reflected and centered-rank allowances in W161 together are at most $L/(64A)$: $\xi\le2c_4(L/A)^{1/4}\to0$ and $\eta_m\ge L/16$. Put $\vartheta=CE(m+N+2)\le2Cc_4(L/A)^{1/4}$. Its logarithmic coefficient factor is at most $4$ and $\vartheta\le1/2$. The remaining coefficient sum is at most
$$
\frac{4\vartheta^4}{1-\vartheta}
\le128C^4c_4^4\frac LA\le\frac{L}{64A}.
$$
For the factorial remainder,
$$
\log(\Lambda^m C^NN!e^{-2AN})
\le m\log\Lambda-(L/5)N\le-2(A+m).
$$
The complete-source remainder obeys $\Lambda^me^{-c e^{2A}}\le e^{-c e^{2A}/2}$ at the same start because $m/e^{2A}\to0$. Both remainders together cost at most $L/(64A)$. Hence
$$
Q_{\mathcal K_A^1}(\nu)\ge\frac{\log A}{64A}Q_H(\nu)>0
\quad(A\ge A_*,\ 0\le m\le\lfloor M_A\rfloor,\ \nu\ne0).
\tag{W163}
$$
Use the exact W127 transport $\nu_1=(1-r_E)\nu_g$ and the existing W140 norm return. Since $CE(m+1)\to0$ uniformly in this new range, the same common start gives $Q_H(\nu_1)\ge Q_H(\nu_g)/4$. Therefore
$$
Q_{\mathcal K_A^g}(\nu_g)\ge\frac{\log A}{256A}Q_H(\nu_g)>0,
\quad 0\le m\le\left\lfloor c_4e^{2A}(\log A/A)^{1/4}\right\rfloor,
\quad A\ge A_*,\quad\nu_g\ne0.
\tag{W164}
$$
The source and final original Gaussian Hardy metric are unchanged. Repeated roots, root atoms, arbitrary density and confluence remain included. Existing real/imaginary splitting admits arbitrary complex coefficients on at most $\lfloor M_A\rfloor+1$ distinct sites in the same fixed small physical window, without an internal gap assumption.

The degree cap increases over W148 by a factor of order $(A/\log A)^{1/12}$, with the stated smaller margin constant. This uses the actual indefinite rank observable and its logarithmic centering; it does not assert that higher direct coefficients are all nonnegative. Under the right-half-strip zero condition, on this same fixed small window beyond all positive starts, W156 and W164 give an upper/lower bracket ratio $O_\varepsilon((A/\log A)^{1/4})$ for the minimum negative-witness site count. This compares bounds only and determines neither an actual minimum nor an optimum or contradiction. The sufficient full count, all-order or larger-rate multiwindow positivity and original signed prime/Robin upper remain unproved. No actual negative seed/sample, numerical negative margin, numerical $C_\varepsilon$ or positive start, effective finite RH test, Lean certification or literature-priority claim is supplied. Classical logarithmic and weighted-moment tools, complete remainders and exact norm transport are reused in this source-specific paper application.

## Complete direct logarithmic control admits a fixed exponential fraction

On the same fixed small physical window and original real polynomial-sign class as W164, there are a fixed $c_{\rm frac}>0$ and one common sufficiently high start such that degree $m\le\lfloor c_{\rm frac}e^{2A}\rfloor$ has lower margin $1/(8A)$ in the original Gaussian Hardy metric. This keeps the complete actual theta source, the reflected exterior and arbitrary confluence.

Reuse W55, W88--W89, W112--W116, W127, W134--W135 and W156--W164. The complete direct integral is kept unexpanded. Its logarithmic observable is controlled by right shifts in an increasing weighted norm, including the correction from its time-dependent amplitude. The scalar logarithm representation is classical: [N. Merhav and I. Sason, *An Integral Representation of the Logarithmic Function with Applications in Information Theory*, Entropy 22(1), Article 51 (2020), author version p. 2, equation (1)](https://arxiv.org/pdf/1912.05812v2), with stated domain $p>0$. That reference supplies the scalar formula; the complete-source estimates below are its paper application, without a literature-priority or Lean-certification claim.

### Keep an exact feature of the whole direct model

Put $E=e^{-2A}$, $\varepsilon=E/\pi$, $T=m+1$, $Q=Q_H(\nu)$ and
$$
p(z)=e^{2u}=\frac{1+z}{1-z},\qquad u=\operatorname{arctanh}z,\qquad
B_E(z)=\left(1-\frac{c_*E}{p(z)}\right)^{-1},\quad c_*=\frac3{2\pi}.
$$
At one fixed high start, $B_E$ is positive on the actual real support and holomorphic and uniformly bounded on the fixed complex disc. For an actual signed measure $\sigma$, define
$$
F_\sigma(t)=\int\frac{p(z)+1}{\sqrt2}e^{-p(z)t}\,d\sigma(z),\qquad t\ge0.
$$
The identity $[(p+1)(q+1)/2]/(p+q)=1/(1-zw)$ gives $\int_0^\infty F_\sigma^2dt=Q_H(\sigma)$. Set
$$
\begin{gathered}
F(t)=F_\nu(t)+\varepsilon tF_{B_E\nu}(t),\qquad
U(t)=F_{u\nu}(t)+\varepsilon tF_{B_Eu\nu}(t),\\
W(t)=(1+\varepsilon t)^{3/2},\qquad
\mathscr S=\int_0^\infty W(t)F(t)^2\,dt.
\end{gathered}
$$
In W88 use $\tau=1+\varepsilon t$ and the exact W127 normalization. Then $Q_{\rm physical}\,d\tau=2\sqrt{pq}\,dt$, $Y(\tau-1)=(p+q)t$, and its normalized amplitude is
$$
\frac{\tau^{7/2}(1-r_a/\tau)(1-r_b/\tau)}{(1-r_a)(1-r_b)}
=\tau^{3/2}[1+\varepsilon tB_E(z)][1+\varepsilon tB_E(w)].
$$
Consequently the entire normalized direct model form is exactly
$$
Q_{{\rm dir},1}(\nu)=\frac1A\int_0^\infty W(t)
\left\{\left[A+\frac12\log(1+\varepsilon t)\right]F(t)^2+F(t)U(t)\right\}dt.
\tag{W165}
$$
The displayed logarithm contributes a nonnegative form. The $FU$ term retains the actual $x=A+(u+v)/2$ cross term. Reflection and the complete-source error are paid separately below; this is not a PSD assertion for a theta truncation.

### Reuse the moment costs before taking a logarithm

W112 with $r=2j$ gives, uniformly for every integer $j\ge1$,
$$
\|p^{-j}\nu\|_H\le
\left[\frac{C(T+j)}j\right]^j\sqrt Q\le(CT)^j\sqrt Q.
$$
Here $(T+j)/j\le T+1\le2T$, so this bound may be summed over all $j$. If $CET\le1/4$, the actual multiplier series for $B_E$ converges in Hardy moment norm and on the compact support, giving
$$
\|B_E\nu\|_H\le C\sqrt Q,\qquad
\|(B_E/p)\nu\|_H\le CT\sqrt Q.
$$
Both positive multipliers preserve the same degree-$m$ separator. Exact time moments are
$$
\int_0^\infty t^{2j}F_\sigma(t)^2dt
=\frac{(2j)!}{2^{2j}}
Q_{(1-z)^{2j}(1-w)^{2j}/(1-zw)^{2j+1}}(\sigma).
$$
For the fixed orders $j=0,1,2$, W113 and the bounded polynomial multiplier therefore yield $\|t^jF_\sigma\|_2\le C_jT^j\|\sigma\|_H$ on the same sign class. Since $1\le W\le(1+\varepsilon t)^2$, these bounds give, for a fixed sufficiently small $\delta>0$ and $ET\le\delta$,
$$
\frac12\sqrt Q\le\sqrt{\mathscr S}\le C\sqrt Q,\qquad
\|F_{(B_E/p)\nu}\|_W\le CT\sqrt Q.
\tag{W166}
$$
The lower bound is a norm comparison: $\|F\|_W\ge\|F_\nu\|_W-\varepsilon\|tF_{B_E\nu}\|_W\ge[1-C\varepsilon T(1+\varepsilon T)]\sqrt Q$, after the fixed geometric multiplier bound. No pointwise ordering of signed Laplace transforms is used.

On the fixed complex disc $|z|\le R$, $\Re p(z)\ge c>0$. Cauchy coefficient pairing with W55, using $Rq=2$, gives the actual tail
$$
|F(t)|\le C\Lambda^{m/2}(1+\varepsilon t)e^{-ct}\sqrt Q.
\tag{W167}
$$
This uses neither a total-variation bound nor a bound on the number or separation of atoms.

### Right shifts pay the complete logarithmic observable

For $p>0$, the classical scalar formula is $\log p=\int_0^\infty(e^{-s}-e^{-ps})\,ds/s$. It gives the exact feature identity
$$
U(t)=\frac12\int_0^\infty\frac{e^{-s}F(t)-F(t+s)}s\,ds
+\frac{\varepsilon}{2}F_{(B_E/p)\nu}(t).
\tag{W168}
$$
The final term is essential: $F(t+s)$ contains $\varepsilon(t+s)F_{B_E\nu}(t+s)$, whereas multiplying the source by $e^{-ps}$ retains $\varepsilon t$. Their difference is $\varepsilon sF_{B_E\nu}(t+s)$, whose integral is $\varepsilon F_{(B_E/p)\nu}(t)$.

Right shifts contract the increasing weighted norm:
$$
\|F(\cdot+s)\|_W^2=\int_s^\infty W(r-s)F(r)^2dr\le\mathscr S.
$$
Thus $\mathscr C(s)=\int_0^\infty W(t)F(t)F(t+s)dt\le\mathscr S$. Equations W166--W167 also imply
$$
\frac{|\mathscr C(s)|}{\mathscr S}\le C\Lambda^{m/2}(1+s)e^{-cs}.
$$
Choose $J=\lceil C_0T\rceil$ with fixed sufficiently large $C_0$. The tail $\int_J^\infty|\mathscr C(s)|\,ds/s$ is at most $C\mathscr S$, uniformly in $m,A$. For $0<s<1$, use $e^{-s}\mathscr S-\mathscr C(s)\ge-s\mathscr S$; for $1\le s\le J$, use $-\mathscr C(s)\ge-\mathscr S$. Therefore the integral in W168, paired with $F$, is at least $-[\tfrac12\log T+C]\mathscr S$. Its correction term costs at most $CET\mathscr S$ by W166, absorbed in a fixed constant. It follows that
$$
\int_0^\infty WFU\,dt\ge-[\tfrac12\log T+C_{\rm dir}]\mathscr S,
\qquad
Q_{{\rm dir},1}(\nu)\ge
\left[1-\frac{\log T}{2A}-\frac{C_{\rm dir}}A\right]\mathscr S.
\tag{W169}
$$
All pairings refer to the same measure. Compact support with $p$ bounded positively gives exponential time decay and the $O(s)$ cancellation at zero needed for Fubini. The sharp coefficient $1/2$ is retained without declaring each asymptotic direct coefficient nonnegative.

### The full reflected integral retains its inverse-size factor

The reflected part of W88, after W127, has no $x$ factor and carries $1/A$ throughout. Keep that factor in the existing W116 and W134--W135 payments. Its compatible expansion and analytic remainder satisfy, for every $N\ge3$,
$$
\begin{gathered}
K_{{\rm ref},1}=\frac1A\sum_{0\le k<N}E^kR_k+R_{{\rm ref},N},\\
|Q_{R_0}(\nu)|\le CQ,\qquad
|Q_{R_k}(\nu)|\le[C(T+k+1)]^kQ\quad(k\ge1),\\
\sup|R_{{\rm ref},N}|\le\frac{C^NN!E^N}A.
\end{gathered}
\tag{W170}
$$
These are the reflected portions of the owned proofs: W89 bounds the stationary $h_j$ bilinear forms, W112's multiplier-order denominators cancel the factorials, and the geometric normalization convolution has total degree $k$. Its polynomially many terms are absorbed in $C^k$. No $x$ or logarithmic observable occurs in that convolution. The old Stieltjes and geometric remainders retain the same $1/A$ and the whole reflected half-line.

Fix $D\ge\log\Lambda+4$ and take $N=\lceil D(T+A)\rceil$. If $c_{\rm frac}>0$ is fixed sufficiently small and $m\le c_{\rm frac}/E$, one common high start ensures
$$
CE(T+N+2)\le\tfrac12,\qquad CEN\le e^{-3},\qquad ET\le\delta.
$$
The coefficient sum in W170 is bounded by a fixed constant times $Q/A$. Its remainder form is at most
$$
\frac CA\Lambda^m(CEN)^NQ
\le\frac CAe^{m\log\Lambda-3N}Q
\le\frac CAe^{-2(A+m)}Q.
$$
Hence, for a fixed $C_{\rm ref}$,
$$
|Q_{{\rm ref},1}(\nu)|\le\frac{C_{\rm ref}}A Q.
\tag{W171}
$$
The complete actual-source comparison from W114, multiplied by the bounded W127 factors, costs at most $C\Lambda^me^{-\kappa/E}Q$. Shrink $c_{\rm frac}$ so $c_{\rm frac}\log\Lambda<\kappa/2$; this error is at most $Q/A$ at the same high start. Every theta mode and the reflected exterior remain paid.

### One fixed fraction and one common start

Choose the same fixed $c_{\rm frac}>0$ small enough for all preceding restrictions and
$$
-\frac12\log(2c_{\rm frac})-C_{\rm dir}\ge4C_{\rm ref}+8.
$$
For all $0\le m\le\lfloor c_{\rm frac}e^{2A}\rfloor$ at one common high start, $T\le2c_{\rm frac}/E$. W169 and $\mathscr S\ge Q/4$ give $Q_{{\rm dir},1}\ge(C_{\rm ref}+2)Q/A$. Subtract W171 and the complete-source error to obtain
$$
Q_{\mathcal K_A^1}(\nu)\ge\frac1A Q_H(\nu)>0\qquad(\nu\ne0).
\tag{W172}
$$
Use the exact W127 transport $\nu_1=(1-r_E)\nu_g$. W112 with $r=2$ gives $\|\nu_1-\nu_g\|_H\le CET\|\nu_g\|_H$. Shrink the fixed $c_{\rm frac}$ again so this is at most half the original norm. Thus $Q_H(\nu_1)\ge Q_H(\nu_g)/4$. In particular, with slack,
$$
Q_{\mathcal K_A^g}(\nu_g)\ge\frac1{8A}Q_H(\nu_g)>0,
\quad A\ge A_*,\quad
0\le m\le\lfloor c_{\rm frac}e^{2A}\rfloor,\quad\nu_g\ne0.
\tag{W173}
$$
The complete source, fixed window, original sign contract and original Gaussian Hardy metric are unchanged. Repeated roots and root atoms, arbitrary density and confluence remain included. The existing real/imaginary split admits arbitrary complex coefficients on at most $\lfloor c_{\rm frac}e^{2A}\rfloor+1$ distinct sites, without an internal gap. Nonzero moment norm uses the owned compact moment uniqueness; the zero measure contributes zero.

The cap exceeds W164 by a factor of order $(A/\log A)^{1/4}$, with the stated smaller margin. Under the right-half-strip zero condition, on this same small window beyond all positive starts, W156 and W173 put the minimum negative-witness count strictly above $\lfloor c_{\rm frac}e^{2A}\rfloor+1$ and at most $\lceil C_\varepsilon e^{2A}\rceil$. The ratio of these bracket bounds is $O_\varepsilon(1)$. This compares bounds only; no actual seed, negative margin, numerical count constant, exact minimum or contradiction is supplied. Positivity for the sufficient cofinal count $e^{2A}g(A)$ with $g(A)\to\infty$, all-order PSD, larger-rate multiwindow positivity, and the original signed prime/Robin upper estimate remain unproved by this argument. No numerical $c_{\rm frac}$ or start, effective finite RH test, Lean/CI/merge certification or literature-priority claim is supplied. Classical logarithm, shift, moment and complete-source estimates are reused in this source-specific paper application.

## Exact Carleman channels for the whole reflected model

The whole W88 reflected model, with the exact W127 normalization, admits a two-channel identity before any expansion or sign-degree cap. Its first channel is nonnegative; the second is controlled in an explicit inverse-$p$ weighted norm. The model statement allows arbitrary compact finite complex profiles and arbitrary support width. Its consumer for the complete actual theta kernel retains the original local sign class and the full source-comparison error.

Reuse W88, W114, W127 and W165--W173. The classical transform input is [NIST DLMF 10.22.51](https://dlmf.nist.gov/10.22.E51), specialized to Bessel order zero, with its stated conditions $\Re\nu>-1$ and $\Re(p^2)>0$. Its substitutions below have positive real Gaussian parameter and real nonnegative Bessel argument. The bound $|J_0(x)|\le1$ for real $x$ is [DLMF 10.14.1](https://dlmf.nist.gov/10.14.E1). The classical Carleman bound is reused through the [existing weighted Schur criterion](../Fourier/teschl2009mathematical.md#schur-criterion-for-the-local-frequency-kernel), as in the complete adjacent-row estimate T40. These are scalar transform and operator-norm suppliers; the reflected-source interface below is their paper application, without a priority or Lean-certification claim.

### Retain the exact reflected prefactor

Put $E=e^{-2A}$, $\varepsilon=E/\pi$, $c_*=3/(2\pi)$, and
$$
p=e^{2u}=\frac{1+z}{1-z},\qquad
B_E(p)=\left(1-\frac{c_*E}p\right)^{-1},\qquad
M_E(p)=\frac{B_E(p)}p=\frac1{p-c_*E},\qquad
\omega_E=\frac{c_*E^2}\pi.
$$
For the model identity, let $\nu$ be any finite complex measure with compact real $p$-support inside $(c_*E,\infty)$. This keeps the normalization positive and away from its pole. Define, on this same pushed-forward source,
$$
a(p)=\frac{p+1}{\sqrt2},\qquad
F_\sigma(t)=\int a(p)e^{-pt}\,d\sigma(p),\qquad
F_0=F_\nu,\quad F_1=F_{M_E\nu}.
$$
As in W165, $\|F_\sigma\|_2^2=Q_H(\sigma)$. There is no model sign-degree, density, gap or width condition.

In W88 set $\sigma=\mathcal Qs$, where $\mathcal Q=2\pi E^{-1}\sqrt{pq}$ and $c_0=(p+q)/(2\sqrt{pq})$. The entire normalized reflected kernel is exactly
$$
R_A^1(z,w)=\frac{\cosh u\cosh v}{2A}
\int_0^\infty e^{-\sigma}
\Psi\left(c_0+\frac{\varepsilon\sigma}{2\sqrt{pq}}\right)
[1-\omega_E\sigma M_E(p)M_E(q)]\,d\sigma.
\tag{W174}
$$
Indeed the normalized special prefactor is $1-2c_*e^{-(a+b)}s/[(1-r_a)(1-r_b)]$, and $e^{-(a+b)}s=E^2\sigma/(2\pi pq)$. Thus every denominator correction is retained. This is the folded symmetric W88 model obtained after using evenness of the complete source; it is not a literal substitution of the noneven $\Phi_1$ in negative source arguments.

### Transform the complete Stieltjes integral

A variable change $r=\sqrt{pq}e^t$ in the owned integral for $\Psi$ gives, for $p,q>0$ and $d\ge0$,
$$
\Psi\left(\frac{p+q+d}{2\sqrt{pq}}\right)
=\sqrt{pq}\int_0^\infty\frac{\,dr}{(p+r)(q+r)+d\,r}.
$$
DLMF 10.22.51, with $\nu=0$ and the squared Gaussian variable replaced by $\sigma$, gives
$$
\int_0^\infty e^{-\lambda\sigma}J_0(2\sqrt{b\sigma})\,d\sigma
=\lambda^{-1}e^{-b/\lambda},\qquad \lambda>0,\ b\ge0.
$$
It implies the double-Laplace identity
$$
\frac1{ab+k}=\int_0^\infty\int_0^\infty
 e^{-as-bt}J_0(2\sqrt{kst})\,ds\,dt
\quad(a,b>0,\ k\ge0).
$$
Apply this with $a=p+r$, $b=q+r$, $k=\varepsilon\sigma r$. Integrating $\sigma$ with weight $e^{-\sigma}$ gives $e^{-\varepsilon rst}$; the remaining $r$ integral gives the first kernel below. Differentiating the scalar transform once in $\lambda$ at $1$ gives $(1-b)e^{-b}$ for the $\sigma e^{-\sigma}$ weight, and hence the second kernel:
$$
C_\varepsilon(s,t)=\frac1{s+t+\varepsilon st},\qquad
D_\varepsilon(s,t)=\frac{s+t}{(s+t+\varepsilon st)^2}.
\tag{W175}
$$
The latter calculation is $\int_0^\infty e^{-r(s+t+\varepsilon st)}(1-\varepsilon rst)dr=D_\varepsilon(s,t)$.

For $f\in L^2(0,\infty)$ write $\mathscr C_\varepsilon(f)=\iint\overline{f(s)}f(t)C_\varepsilon(s,t)\,dsdt$, and similarly $\mathscr D_\varepsilon$. Since $\cosh u\cosh v\sqrt{pq}/2=a(p)a(q)/4$, the untruncated reflected model form is exactly
$$
Q_{R_A^1}(\nu)=\frac1{4A}
\left[\mathscr C_\varepsilon(F_0)-\omega_E\mathscr D_\varepsilon(F_1)\right].
\tag{W176}
$$
Both features come from the same measure. For finite compact sources the transforms decay exponentially. Using $|J_0|\le1$ before integrating $\sigma$, its two weights have finite integrals, and integration in $r$ gives $1/(s+t)$. This kernel is locally integrable at the corner and integrable against these exponentially decaying features. Thus all exchanges, including the complex sesquilinear pairing, are absolute; no asymptotic series is exchanged with an integral.

### Keep one channel positive and bound the other

The unitary inversion $(\mathcal If)(x)=f(1/x)/x$ on $L^2(0,\infty)$ gives
$$
\mathscr C_\varepsilon(f)=
\int_0^\infty\int_0^\infty
\frac{\overline{\mathcal If(x)}\mathcal If(y)}{x+y+\varepsilon}\,dxdy.
$$
The shifted Carleman kernel on the right is nonnegative as a form, by its positive Laplace representation. Both kernels in W175 are pointwise nonnegative and at most $1/(s+t)$. Direct application of the classical Carleman bound gives
$$
0\le\mathscr C_\varepsilon(f)\le\pi\|f\|_2^2,
\qquad
|\mathscr D_\varepsilon(f)|\le\pi\|f\|_2^2.
\tag{W177}
$$
No nonnegative-form assertion is made for $D_\varepsilon$; its absolute norm is the input. In particular,
$$
-\frac{c_*E^2}{4A}Q_H(M_E\nu)
\le Q_{R_A^1}(\nu)
\le\frac\pi{4A}Q_H(\nu)+\frac{c_*E^2}{4A}Q_H(M_E\nu).
\tag{W178}
$$
These model bounds have no sign-degree or support-width restriction. The positive first channel remains available exactly, rather than being replaced throughout by its maximum norm allowance.

### A two-sided budget for the complete actual local kernel

Return to the fixed small W87/W173 window, the real degree-$m$ sign class and the same high source start. W114 and the bounded W127 normalization give
$$
\left|Q_{\mathcal K_A^1}(\nu)-Q_{{\rm dir},1}(\nu)+Q_{R_A^1}(\nu)\right|
\le C\Lambda^me^{-\kappa/E}Q_H(\nu).
$$
Here $Q_{{\rm dir},1}$ is the exact unexpanded direct model form W165; $\mathcal K_A^1$ retains the complete actual theta source and its reflected exterior. Combining this with W176--W177 yields
$$
\left|Q_{\mathcal K_A^1}(\nu)-Q_{{\rm dir},1}(\nu)
 +\frac1{4A}\mathscr C_\varepsilon(F_\nu)\right|
\le\frac{c_*E^2}{4A}Q_H(M_E\nu)
 +C\Lambda^me^{-\kappa/E}Q_H(\nu).
\tag{W179}
$$
In particular the signed lower budget is
$$
Q_{\mathcal K_A^1}(\nu)\ge Q_{{\rm dir},1}(\nu)
-\frac\pi{4A}Q_H(\nu)-\frac{c_*E^2}{4A}Q_H(M_E\nu)
-C\Lambda^me^{-\kappa/E}Q_H(\nu).
\tag{W180}
$$
This budget holds before selecting a degree cap or a truncation order. It keeps the actual positive channel, the inverse-$p$ response and the complete-source error on one jointly realized measure. The reflected factorial expansion and its truncation are absent from this estimate.

For $E(m+1)$ sufficiently small, the reused W112/W166 multiplier estimate gives $Q_H(M_E\nu)\le C(m+1)^2Q_H(\nu)$. The second debit is then only $C[E(m+1)]^2Q_H(\nu)/A$. Together with W169 this recovers a fixed-fraction schedule of W173's form, with suitable fixed constants and the existing exact metric return. That recovery is reuse, not a further degree-cap result. The added interface is the exact unrestricted model identity and W179's retained actual positive channel.

The arbitrary-width and arbitrary-profile scope belongs to W176--W178 for the model. The actual kernel estimates W179--W180 retain their local sign class and nonzero source-comparison error. They supply neither an unrestricted actual global operator bound nor the sufficient cofinal positivity schedule. No numerical constant/start, actual negative seed, effective finite RH test, Lean/CI/merge certification or literature-priority claim is supplied.

## The complete direct theta component admits width-free finite samples

There are fixed $c>0$ and $A_*>0$ such that the Gaussian-normalized **direct** kernel has Hardy margin $1/(8A)$ on arbitrary finite complex samples at $a_j\ge A$, provided their number $N\le\lfloor ce^{2A}\rfloor$ and $A\ge A_*$. No upper endpoint or minimum separation is imposed. This statement retains the complete theta source. It concerns the direct $K_0$ component only; it supplies neither a width-free actual reflected comparison nor positivity of the odd difference $L_0$.

Reuse the complete theta series, W87, W127 and W165--W180. The classical model-space conjugation is supplied by [M. C. Câmara and J. R. Partington, *Asymmetric truncated Toeplitz operators and Toeplitz operators with matrix symbol*, J. Operator Theory 77(2) (2017), pp. 456--458, equations (0.1), (1.8) and the isometry statement immediately after (1.8)](https://jot.theta.ro/jot/archive/2017-077-002/2017-077-002-008.pdf), with Hardy exponent $2$. Their upper-half-plane coordinate is changed to the right half-plane by $\zeta=is$. The interior-line contraction and boundary norm are supplied by [J. E. Galé, V. Matache, P. J. Miana and L. Sánchez-Lajusticia, *Hilbertian Hardy-Sobolev spaces on a half-plane*, arXiv:2401.16091v1, p. 2, equation (1.1), and p. 9, opening paragraph of Section 3](https://arxiv.org/pdf/2401.16091v1). These classical inputs are used with the finite-pole parameters below; the source-specific application is not supplied by either reference. Frullani is reused from the primary cited at W168. The additional result is the complete-source direct application on the whole half-line, without a literature-priority or Lean-certification claim.

### Use the actual finite pole set instead of a fixed window

Put $E=e^{-2A}$, $\varepsilon=E/\pi$, $c_*=3/(2\pi)$ and
$$
u_j=a_j-A\ge0,\qquad p_j=e^{2u_j}\ge1,\qquad
z_j=\frac{p_j-1}{p_j+1}\in[0,1).
$$
Equal sites are merged before counting $N$. All coefficients may be complex. Define
$$
F_\sigma(t)=\sum_{j=1}^N\frac{p_j+1}{\sqrt2}\sigma_j e^{-p_jt},
\qquad Q_H(\sigma)=\|F_\sigma\|_2^2.
$$
The isometry is the same identity $[(p+1)(q+1)/2]/(p+q)=1/(1-zw)$ used at W165.

For clarity write $f(s)=\mathcal L F_\sigma(s)$ and
$$
\beta(s)=\prod_{j=1}^N\frac{s-p_j}{s+p_j},\qquad
g(s)=\beta(s)\overline{f(-\overline s)}.
$$
The factors cancel all poles in the right half-plane; $g$ is rational, decays at infinity and has only the possible poles $-p_j$. On the imaginary axis $|\beta|=1$, so $g$ and $f$ have the same $H^2$ boundary norm. On $\Re s=1/2$, $|\beta|\ge3^{-N}$. The classical Hardy interior-line contraction, followed by Plancherel, therefore gives
$$
\|e^{t/2}F_\sigma\|_2\le3^N\|F_\sigma\|_2,\qquad
\|F_\sigma(\cdot+s)\|_2
\le\min(1,3^Ne^{-s/2})\|F_\sigma\|_2.
\tag{W181}
$$
Neither the largest pole nor pole separation enters. With zero coefficients or fewer active poles the same upper bound remains valid.

The tail mass beyond $s$ is at most $\min(1,9^Ne^{-s})\|F_\sigma\|_2^2$. Splitting the time-moment integral at $2N\log3$, and using the ordinary gamma tail, gives for every integer $j\ge1$
$$
\|t^jF_\sigma\|_2\le[C(N+j)]^j\|F_\sigma\|_2.
$$
Also
$$
F_{p^{-j}\sigma}(t)=\frac1{\Gamma(j)}\int_0^\infty s^{j-1}F_\sigma(t+s)\,ds.
$$
Applying W181 and Minkowski, with the same split, yields
$$
\|p^{-j}\sigma\|_H
\le\left[\frac{C(N+j)}j\right]^j\|\sigma\|_H
\le(CN)^j\|\sigma\|_H.
\tag{W182}
$$
All constants are absolute. These are classical finite-pole tools consumed below, rather than a separate generic theorem or a polynomial-sign hypothesis.

Set $Q=Q_H(\nu)$, $B_E=(1-c_*E/p)^{-1}$ and $M_E=B_E/p$. When $EN\le\delta$ for one sufficiently small fixed $\delta$, W182 sums their geometric multiplier series in Hardy norm. Thus
$$
\|B_E\nu\|_H\le C\sqrt Q,\qquad
\|M_E\nu\|_H\le CN\sqrt Q.
\tag{W183}
$$
The series also converge pointwise on the finite support. Fixed-order time moments apply to both weighted measures on the same pole set.

### Keep every theta mode in one exact direct feature

Write $\tau=1+\varepsilon t$ and $S_\ell=\pi(\ell^2-1)/E$. The complete source is
$$
\Phi(x)=\sum_{\ell\ge1}4\pi^2\ell^4
 e^{9x/2-\pi\ell^2e^{2x}}
 (1-c_*\ell^{-2}e^{-2x}).
$$
Define
$$
\begin{aligned}
F_\ell(t)&=\ell^4\tau F_{B_E\nu}(\ell^2t+S_\ell)
-c_*E\ell^2F_{M_E\nu}(\ell^2t+S_\ell),\\
F^\Theta(t)&=\sum_{\ell\ge1}F_\ell(t),\qquad
U^\Theta(t)=F^\Theta_{u\nu}(t),\qquad W(t)=\tau^{3/2}.
\end{aligned}
\tag{W184}
$$
In $U^\Theta$, replacing $\nu$ by $u\nu$ acts in each modal formula. Since $B_E-c_*EM_E=1$, the first mode is exactly $F_1=F_\nu+\varepsilon tF_{B_E\nu}$ from W165.

Let $\mathcal D_A^1$ denote the congruence of the complete actual **direct** kernel
$$
K_0(a,b)=\frac14\int_0^\infty(a+b+2r)\Phi(a+r)\Phi(b+r)\,dr
$$
by $\cosh u\,D_A^1(u)$ from W127; define $\mathcal D_A^g$ using $D_A^g$. Direct substitution of $\tau=e^{2r}$ gives
$$
Q_{\mathcal D_A^1}(\nu)=\frac1A\int_0^\infty W(t)
\left\{\left[A+\frac12\log\tau\right]|F^\Theta(t)|^2
+\Re\bigl(\overline{F^\Theta(t)}U^\Theta(t)\bigr)\right\}dt.
\tag{W185}
$$
The normalization is checked by $d\tau=\varepsilon dt$ and $2e^{u+v}\cosh u\cosh v=(p+1)(q+1)/2$. Extracting the affine amplitude from each complete source ratio leaves $\tau^{3/2}$, as at W165. The denominator uses $\Phi_1$ at the sites, whereas both numerator sources remain complete. There is no theta cutoff or local full-to-model error here. Every direct source argument is positive.

### Pay all higher modes uniformly in the furthest site

Use $\|\cdot\|_W$ for the weighted $L^2$ norm. W182--W183 give $\|F_1\|_W\le C\sqrt Q$ and, by a norm comparison, $\|F_1\|_W\ge3\sqrt Q/4$ after decreasing $\delta$. For each fixed integer $k\ge0$, W181 also gives
$$
\|\tau^kF_\sigma(\ell^2\cdot+S_\ell)\|_2
\le C_k3^N\ell^{-1}e^{-S_\ell/4}\|F_\sigma\|_2,
\qquad \ell\ge2.
\tag{W186}
$$
To see the uniform constants, set $x=\ell^2t+S_\ell$, retain a fixed portion of the exponential decay in W181, and absorb the fixed polynomial $[1+\varepsilon(x-S_\ell)/\ell^2]^k$ in the remaining portion. Only fixed $k\le2$ is needed for W184 and $W$. The factors $\ell^4$, $\ell^2$ and $\log\ell$ are summable against this Gaussian in $\ell$. Since $EN$ is bounded, for some fixed $\kappa>0$,
$$
\left\|\sum_{\ell\ge2}F_\ell\right\|_W
+\left\|\sum_{\ell\ge2}(\log\ell)F_\ell\right\|_W
\le C3^Ne^{-\kappa/E}\sqrt Q.
\tag{W187}
$$
Choose a fixed $c>0$ with $c\log3<\kappa/2$ and $N\le c/E$. At one common high start the modal tail is exponentially small. Therefore
$$
\frac12\sqrt Q\le\sqrt{\mathscr S}:=\|F^\Theta\|_W\le C\sqrt Q.
\tag{W188}
$$
Applying the same decay estimates after an additional right shift gives
$$
\frac{\|F^\Theta(\cdot+s)\|_W}{\sqrt{\mathscr S}}
\le C3^N(1+s)^2e^{-s/4},\qquad s\ge0.
\tag{W189}
$$
For the first mode use W181--W183 and $\tau(t+s)\le(1+\varepsilon s)\tau(t)$; for higher modes retain also $e^{-S_\ell/4}$. Every right shift is additionally a contraction in this increasing weighted norm.

### Retain the arithmetic log-mode charge

Apply the owned scalar Frullani formula with eigenvalue $\ell^2p$ in each mode. The time-dependent affine amplitude and the identity $\tfrac12\log(\ell^2p)=u+\log\ell$ give the exact relation
$$
\begin{aligned}
U^\Theta(t)={}&\frac12\int_0^\infty
\frac{e^{-s}F^\Theta(t)-F^\Theta(t+s)}s\,ds\\
&+\frac\varepsilon2\sum_{\ell\ge1}\ell^2
 F_{M_E\nu}(\ell^2t+S_\ell)
-\sum_{\ell\ge1}(\log\ell)F_\ell(t).
\end{aligned}
\tag{W190}
$$
Both corrections are essential. In the amplitude correction $\tau(t+s)-\tau(t)=\varepsilon s$, and integration of $F_{B_E\nu}(\ell^2t+S_\ell+\ell^2s)$ in $s$ supplies $\ell^{-2}F_{M_E\nu}$; together with $\ell^4$ this leaves $\ell^2$. The last term has the displayed negative sign; $\log1=0$.

For each finite profile all interchanges hold by exponential time decay, absolute modal convergence and the $O(s)$ cancellation at zero. The uniform bound does not estimate $u\nu$ separately; arbitrarily large $u_j$ are handled through W190 before absolute values are taken.

Pair W190 with $F^\Theta$ in $W$, and write $\mathscr C(s)=\int W\overline{F^\Theta(t)}F^\Theta(t+s)dt$. Shift contraction bounds $|\mathscr C(s)|\le\mathscr S$. With $J=\lceil C_0(N+1)\rceil$ and fixed large $C_0$, W189 pays $\int_J^\infty|\mathscr C(s)|ds/s\le C\mathscr S$. On $(0,1)$ use $e^{-s}\mathscr S-\Re\mathscr C(s)\ge-s\mathscr S$; on $(1,J)$ use the lower bound $-\mathscr S$. This retains the coefficient $1/2$ in the logarithmic cost. W182--W183 pay the first modal amplitude correction by $CEN\sqrt Q$ in weighted norm; W186 pays its higher modes and W187 pays the log-mode charge. Thus
$$
\Re\int_0^\infty W\overline{F^\Theta}U^\Theta dt
\ge-\left[\frac12\log(N+1)+C_{\rm dir}\right]\mathscr S.
\tag{W191}
$$
All estimates concern the same actual finite measure.

### A common start for a fixed fraction on the entire half-line

The $\log\tau$ contribution in W185 is nonnegative. Consequently
$$
Q_{\mathcal D_A^1}(\nu)
\ge\left[1-\frac{\log(N+1)}{2A}-\frac{C_{\rm dir}}A\right]\mathscr S.
\tag{W192}
$$
Shrink the same fixed $c$ so that $EN\le\delta$, the preceding modal-tail restriction holds, and $-\tfrac12\log(2c)-C_{\rm dir}\ge4$. For all $1\le N\le\lfloor ce^{2A}\rfloor$ at one common high start, $N+1\le2c/E$. W188--W192 yield $Q_{\mathcal D_A^1}(\nu)\ge Q_H(\nu)/A$.

The exact Gaussian return is $\nu_1=(1-c_*E/p)\nu_g$, with $Q_{\mathcal D_A^g}(\nu_g)=Q_{\mathcal D_A^1}(\nu_1)$. W182 gives $\|\nu_1-\nu_g\|_H\le CEN\|\nu_g\|_H$. Shrink $c$ once more so this is at most half the original norm. With slack,
$$
Q_{\mathcal D_A^g}(\nu_g)\ge\frac1{8A}Q_H(\nu_g)>0,
\quad A\ge A_*,\quad
1\le N\le\lfloor ce^{2A}\rfloor,\quad\nu_g\ne0.
\tag{W193}
$$
Distinct finite exponentials are linearly independent, so the merged nonzero measure has positive Hardy norm. The zero measure contributes zero.

The additional scope is the complete actual **direct** component on arbitrary finite sites in $[A,\infty)$, including complex coefficients, with no local analytic source remainder. The old fixed-window full odd-kernel result W173 is reused unchanged and is not improved here. W176--W177 concern the folded reflected model; they do not supply the missing width-free complete actual reflected comparison. There is no claim about arbitrary infinite measures or derivative distributions, full-real-line $K_0$ positivity, the sufficient cofinal $e^{2A}g(A)$ count, fixed-start all-order positivity, RH, strict all-integer Robin, numerical constants/start, Lean/CI/merge certification or literature priority.

## A sector contour pays the complete reflected source on the half-line

There are fixed $c>0$ and $A_*>0$ such that the complete actual odd kernel $L_0$ has original Gaussian Hardy margin $1/(8A)$ on arbitrary finite complex samples at $a_j\ge A$, when $A\ge A_*$ and their number $N\le\lfloor ce^{2A}\rfloor$. No upper endpoint or minimum separation is imposed. This extends the full-kernel finite-site domain beyond W173's fixed small window. It retains every theta mode and the reflected exterior. The count rate is still a fixed fraction of $e^{2A}$.

Reuse W174--W193 and their cited classical Hardy, Carleman, Frullani and Cauchy inputs. W75--W77 already give width-independent fixed-order conclusions and explicit growing-order starts; they are not reproved here. The additional ingredient is a complete reflected-source error in a fixed complex sector, paired through the actual finite-pole space. The elementary matrix and contour estimates below are consumed in that actual source comparison, rather than retained as separate generic statements. This is paper mathematics, without a literature-priority or Lean-certification claim.

### Keep both source parameters in one sector

Put $E=e^{-2A}$, $\varepsilon=E/\pi$, $c_*=3/(2\pi)$ and $a(p)=(p+1)/\sqrt2$. On the real physical sites use $u_j=a_j-A\ge0$, $p_j=e^{2u_j}\ge1$, $z_j=(p_j-1)/(p_j+1)$. Equal sites are merged before counting $N$; coefficients may be complex. Keep $Q=Q_H(\nu)=\|F_\nu\|_2^2$ and the exact W127 Gaussian/first-mode normalizations.

Fix $0<\vartheta<\pi/8$, $r_0=1/2$ and the exterior sector $\Omega=\{p:|\arg p|<\vartheta,\ |p|>r_0\}$. Principal logarithms and square roots are used. Boundary estimates follow by first working in a slightly larger fixed sector. For $p,q\in\Omega$ and $\rho\ge0$, let $P_+,P_-$ be the unordered roots of
$$
P^2-(1+\rho)(p+q)P+pq=0.
$$
Write $m=\min(|p|,|q|)$, $M=\max(|p|,|q|)$. Then
$$
|\arg P_\pm|\le\vartheta,\qquad
\frac{m}{2(1+\rho)}\le|P_\pm|\le2(1+\rho)M.
\tag{W194}
$$
Indeed the roots are eigenvalues of $\operatorname{diag}(p,q)B_\rho$, where
$$
B_\rho=\begin{pmatrix}1+\rho&\sqrt{\rho(\rho+2)}\\
\sqrt{\rho(\rho+2)}&1+\rho\end{pmatrix}.
$$
This real positive definite matrix has determinant one and largest eigenvalue at most $2(1+\rho)$. Its product with the diagonal matrix is similar to $B_\rho^{1/2}\operatorname{diag}(p,q)B_\rho^{1/2}$. For an eigenvector the numerical value of that congruence is a nonnegative real combination of $p,q$, placing the eigenvalue in the same sector. The upper modulus bound follows from the operator norm; the product $P_+P_-=pq$ gives the lower one. In particular $\Re P_\pm\ge\cos\vartheta\,m/[2(1+\rho)]$.

### Retain the complete theta multiplier, including its small argument

For $\Re v>0$ define
$$
T_E(v)=\sum_{\ell\ge1}\ell^4e^{-\pi(\ell^2-1)v/E}
 \left(1-\frac{c_*E}{\ell^2v}\right),\qquad
t_E(v)=1-\frac{c_*E}{v}.
$$
The owned complete source gives $\Phi(A+\tfrac12\log v)=\Phi_g(A+\tfrac12\log v)T_E(v)$. On the fixed sector its ordinary Gaussian fourth- and second-moment sums imply
$$
|T_E(v)|\le C\left[1+\left(\frac E{|v|}\right)^{5/2}\right].
\tag{W195}
$$
For $|v|/E\ge1$, split off the first mode and use $\Re v\ge\cos\vartheta|v|$ on the tail. For $|v|/E\le1$, the two Gaussian sums give the displayed power. Thus W195 also handles a negative real physical source coordinate; no evenness is imposed on $\Phi_1$.

Set
$$
\begin{gathered}
c_0=\frac{p+q}{2\sqrt{pq}},\qquad Y=\frac{\pi(p+q)}E,\qquad
\mathrm{den}=t_E(p)t_E(q),\\
\mathcal A_E=\frac{T_E(P_+)T_E(P_-)}{\mathrm{den}},\qquad
\mathcal A_1=\frac{t_E(P_+)t_E(P_-)}{\mathrm{den}}.
\end{gathered}
\tag{W196}
$$
At one high start the denominator is bounded away from zero throughout $\Omega^2$. Symmetric analytic functions of the two roots remain holomorphic at root collisions; neither root reaches zero or a logarithmic cut. The bounds below give locally uniform integral domination.

### An exact contour for the actual reflected component

For real $p,q>r_0$, put $x=A+\tfrac14\log(pq)$ and $d=\tfrac14\log(p/q)$. Complete-source evenness gives $K_0(a,-b)=\tfrac12\int_{|d|}^\infty y\Phi(x+y)\Phi(x-y)dy$. Substitute $\cosh2y=c_0(1+\rho)$, so the exponential source parameters are $P_+,P_-$. Since $y\,dy=\Psi(c)dc/4$, its exact W127-normalized reflected kernel satisfies
$$
\frac{R_A^{\rm act}(p,q)}{a(p)a(q)}
=\frac1{4A\sqrt{pq}}\int_0^\infty
 Y e^{-Y\rho}\Psi(c_0(1+\rho))\mathcal A_E(p,q,\rho)\,d\rho.
\tag{W197}
$$
The raw reflected integral has factor $\Phi_g(a)\Phi_g(b)/8$ in front of its $c$ integral. Multiplying by $\cosh u\cosh v\,D_A^1(u)D_A^1(v)$ and using $dc=c_0d\rho$ gives precisely W197. Here $\Re c_0\ge\cos\vartheta>0$, so the owned branch of $\Psi$ applies.

Replacing $\mathcal A_E$ by $\mathcal A_1$ gives exactly the W174--W178 model, because $P_++P_-=(1+\rho)(p+q)$ and $P_+P_-=pq$ reproduce its entire prefactor. This is the folded model, rather than a raw negative-argument substitution of $\Phi_1$. W194--W196 continue W197 holomorphically to $\Omega^2$; agreement on positive real parameters suffices for the Cauchy application below. As $\rho\to\infty$ one source parameter tends to zero, and W195 retains the complete exterior where $x-y<0$.

### A uniform error controlled by the Loewner logarithm kernel

For $r,s>0$ write
$$
\mathcal L(r,s)=\int_0^\infty\frac{dh}{(r+h)(s+h)}.
$$
Its $L^2(dr)$ operator norm is at most $\pi^2$: it is the square of the classical Carleman operator already used at W177. The Stieltjes identity at W175 gives
$$
\frac{\Psi(c_0(1+\rho))}{\sqrt{pq}}
=\int_0^\infty\frac{dh}{(p+h)(q+h)+(p+q)\rho h},\qquad
\left|\frac{\Psi(c_0(1+\rho))}{\sqrt{pq}}\right|
\le C\mathcal L(|p|,|q|).
\tag{W198}
$$
Every summand in that denominator has argument in the fixed sector of half-angle $2\vartheta<\pi/2$, so taking its real part proves the inequality uniformly in $\rho$.

For $0\le\rho\le1$, W194 bounds both real parts below by $\cos\vartheta\,m/4$. Since $m\ge r_0$, the ordinary higher-mode theta tail yields $|\mathcal A_E-\mathcal A_1|\le Ce^{-\kappa/E}$. All first-mode factors are bounded there. For $\rho\ge1$, W194--W195 instead give the complete bound $|\mathcal A_E-\mathcal A_1|\le C(1+\rho)^5$. Also $\Re Y\ge\cos\vartheta|Y|$ and $|Y|\ge C/E$. Integration against $|Y|e^{-\Re Y\rho}$ pays both the central error and the entire polynomial exterior by $Ce^{-\kappa/E}$, after decreasing $\kappa$. Therefore, with $\Delta_A=R_A^{\rm act}-R_A^1$,
$$
\left|\frac{\Delta_A(p,q)}{a(p)a(q)}\right|
\le\frac CA e^{-\kappa/E}\mathcal L(|p|,|q|),\qquad p,q\in\Omega.
\tag{W199}
$$
The constants do not depend on the largest pole, width or separation.

### Pair the error through the same finite-pole space

Let $\Gamma$ be the positively oriented boundary of $\Omega$, with its two rays and inner arc. For a finite profile set
$$
f_\sigma(s)=\sum_j\frac{a(p_j)\sigma_j}{s+p_j},\qquad
\mathscr R_\sigma(\zeta)=\sum_j\frac{a(p_j)\sigma_j}{\zeta-p_j}=-f_\sigma(-\zeta).
$$
Reuse W181's rational conjugate $g(s)=\beta(s)\overline{f_\sigma(-\bar s)}$, $\beta(s)=\prod_j(s-p_j)/(s+p_j)$, and its boundary Hardy norm $\|g\|_{H^2}^2=Q_H(\sigma)$ in the owned Paley--Wiener normalization. Along either ray $|\beta|\ge\tan(\vartheta/2)^N$; on the inner arc $|\beta|\ge3^{-N}$. With $b=\min(\tan(\vartheta/2),1/3)>0$,
$$
\|\mathscr R_\sigma\|_{L^2(\Gamma)}
\le b^{-N}\|g\|_{L^2(\Gamma)}
\le Cb^{-N}\sqrt{Q_H(\sigma)}.
\tag{W200}
$$
For the last bound write $g=\mathcal LG$ with $\|G\|_2^2=Q_H(\sigma)$. The paired Laplace kernel on a ray is $[e^{i\vartheta}t+e^{-i\vartheta}s]^{-1}$, whose absolute value is at most $[\cos\vartheta(t+s)]^{-1}$. The owned Carleman bound gives $\int_0^\infty|g(re^{i\vartheta})|^2dr\le\pi\sec\vartheta\|G\|_2^2$, and similarly for the other ray. On the finite arc use $|g(\zeta)|\le\|G\|_2/\sqrt{2\Re\zeta}$ and $\Re\zeta\ge r_0\cos\vartheta$.

The kernel $\mathcal L(|\zeta|,|\eta|)$ is bounded on $L^2(\Gamma,|d\zeta|)$. Ray-ray pieces use the $\pi^2$ bound; arc-arc is finite; arc-ray pieces use $\mathcal L(r_0,s)\in L^2([r_0,\infty))$, since it is $O(\log s/s)$ at infinity.

Apply Cauchy in both variables to $\Delta_A(p,q)/(a(p)a(q))$. The two rational factors for the complex pairing are $\mathscr R_{\bar\nu}$ and $\mathscr R_\nu$, with the same Hardy norm. W199--W200 make the resulting double boundary integral absolute. The outer closing arcs vanish: for a fixed second parameter the kernel is $O(\log|\zeta|/|\zeta|)$, whereas the rational factor is $O(1/|\zeta|)$. Constants needed for this limiting justification may depend on the fixed finite profile; the resulting norm bound does not. Iterated Cauchy and Fubini give
$$
|Q_{\Delta_A}(\nu)|
\le\frac CA b^{-2N}e^{-\kappa/E}Q_H(\nu).
\tag{W201}
$$
No coefficient total variation, determinant or gap estimate replaces the Hardy norm.

### Consume the complete reflection in the actual odd kernel

On real $p_j\ge1$, W178 and W183 give $Q_{R_A^1}(\nu)\le[\pi/4+C(EN)^2]Q/A$. Thus the complete actual kernel satisfies
$$
Q_{\mathcal K_A^1}(\nu)\ge Q_{\mathcal D_A^1}(\nu)
-\frac1A\left[\frac\pi4+C(EN)^2+Cb^{-2N}e^{-\kappa/E}\right]Q.
\tag{W202}
$$
The direct component is the complete actual W185/W192 feature, not its first mode. In particular $Q_{\mathcal D_A^1}\ge[A-\tfrac12\log(N+1)-C_{\rm dir}]\mathscr S/A$, with $\mathscr S\ge Q/4$ under the owned small-$EN$ and modal-tail conditions.

Choose fixed $c>0$ small enough for those conditions, $c\log(b^{-2})<\kappa/2$, and a direct coefficient $-\tfrac12\log(2c)-C_{\rm dir}$ larger than four times the fixed reflected budget plus eight. Decreasing $c$ achieves all requirements. For $1\le N\le\lfloor c/E\rfloor$ at one common high start, $N+1\le2c/E$, the error in W201 is exponentially small and $EN$ is small. W202 therefore yields, with fixed slack,
$$
Q_{\mathcal K_A^1}(\nu)\ge\frac1A Q_H(\nu).
\tag{W203}
$$
The exact W127 return is $\nu_1=(1-c_*E/p)\nu_g$. W182 gives $\|\nu_1-\nu_g\|_H\le CEN\|\nu_g\|_H$. Shrink the same $c$ so this is at most half the original norm. With slack,
$$
Q_{\mathcal K_A^g}(\nu_g)\ge\frac1{8A}Q_H(\nu_g)>0,
\quad A\ge A_*,\quad
1\le N\le\lfloor ce^{2A}\rfloor,\quad a_j\ge A,\quad\nu_g\ne0.
\tag{W204}
$$
Distinct finite exponentials are independent, so the merged nonzero measure has positive Hardy norm. The zero measure contributes zero. Every direct/reflected contribution and theta mode is retained on this same source.

W204 supplies the width-free full actual finite-site consumer absent from W173 and W193. It does not enlarge the exponential count rate, extend to arbitrary infinite measures or derivative distributions, or give a common start for all orders. The sufficient cofinal $e^{2A}g(A)$ schedule with $g(A)\to\infty$ and full-real-line $K_0$ positivity remain unproved. No numerical constant/start, actual negative witness, Lean/CI/merge certification or literature priority is supplied. The classical tools and previously accepted estimates are reused; the added content is their complete reflected-source comparison and full-kernel half-line application.

## The half-line estimate counts sign changes rather than support points

The complete actual odd-kernel estimate extends to compact finite signed measures with no bound on their number of atoms or density. There are fixed $c>0,A_*>0$ such that, for every $A\ge A_*$ and separator degree $0\le m\le\lfloor ce^{2A}\rfloor$, the same original Gaussian Hardy margin $1/(8A)$ holds on the half-line $[A,\infty)$. The real measure must have the stated degree-$m$ separator; for a complex measure the condition is imposed separately on its real and imaginary parts. No upper support width or minimum gap is required. The support of each measure is compact, and derivative distributions are excluded.

Reuse W174--W204 and the classical model-space decomposition in [Câmara--Partington, pp. 456--458, equations (0.1), (1.1), (1.8)](https://jot.theta.ro/jot/archive/2017-077-002/2017-077-002-008.pdf), together with the reproducing kernels, Hardy norm and Paley--Wiener normalization from the Galé et al. primary cited at W181. The orthogonal decomposition is classical. The additional interface is its use on the same signed Stieltjes source to replace atom count by separator degree in both the time and sector estimates; its consumer is the complete actual theta form below. W75--W77 and the fixed-window W173 are reused, without a repeated proof or a literature-priority or Lean-certification claim.

### Construct the positive remainder from the same source

Let $\sigma$ be a compactly supported finite real signed measure on $p\ge1$, with
$$
a(p)=\frac{p+1}{\sqrt2},\qquad
F_\sigma(t)=\int a(p)e^{-pt}d\sigma(p),\qquad
f_\sigma(s)=\int\frac{a(p)}{s+p}d\sigma(p).
$$
Keep $Q_H(\sigma)=\|F_\sigma\|_2^2=\|f_\sigma\|_{H^2}^2$ in the owned normalization. Suppose $\epsilon_0\prod_{k=1}^m(p-r_k)\,d\sigma\ge0$ for $r_k\ge1$ and $\epsilon_0\in\{-1,1\}$. Multiplicities and unrestricted signs of atoms at roots are allowed. Define
$$
b(s)=\prod_{k=1}^m\frac{s-r_k}{s+r_k},\qquad
\tau=\epsilon_0b(p)\sigma\ge0.
\tag{W205}
$$
Flipping the global sign leaves every quadratic norm unchanged, so take $\epsilon_0=1$ in the proof. The empty product is one when $m=0$.

For the reproducing kernel $k_p(s)=1/(s+p)$, multiplication by the real inner function $b$ obeys $M_b^*k_p=b(p)k_p$. Passing this bounded operator through the compact Bochner integral gives $f_\tau=M_b^*f_\sigma$. Thus the classical orthogonal decomposition $H^2=K_b\oplus bH^2$ gives
$$
f_\sigma=h+bf_\tau,\qquad h\in K_b,\qquad
\|h\|_{H^2}^2+\|f_\tau\|_{H^2}^2=Q_H(\sigma).
\tag{W206}
$$
The positive measure and the finite-dimensional part are both constructed from $\sigma$.

The function $h$ has poles only at the $-r_k$, with total order at most $m$, even for a continuum source. Indeed
$$
h(s)=\int a(p)\frac{1-b(s)b(p)}{s+p}\,d\sigma(p).
$$
For a nonanchor $p$, $b(-p)b(p)=1$ cancels the possible pole at $-p$; at an anchor the remaining pole is an allowed anchor pole. The common denominator is $\prod_k(s+r_k)$, with numerator degree less than $m$. This retains all root-atom mass. When $m=0$, $h=0$. Multiple poles occur only in this auxiliary model-space function, and do not introduce physical derivative distributions.

### The shifted-line allowance depends only on the separator

Apply the owned model-space conjugation to $h$ with its $m$ anchors counted with multiplicity. The W181 argument gives $\|e^{t/2}H\|_2\le3^m\|H\|_2$ for $H=\operatorname{Lap}^{-1}h$. On $\Re s=-1/2$, $|b(s)|\le3^m$. Positivity of $\tau$ gives the separate bound
$$
\|e^{t/2}F_\tau\|_2^2
=\iint\frac{a(p)a(q)}{p+q-1}\,d\tau(p)d\tau(q)
\le2Q_H(\tau),
$$
since $p,q\ge1$. The identity W206 continues to that line, with all Stieltjes singularities and anchor poles at real part at most $-1$. Triangle inequality followed by the orthogonal norm identity yields
$$
\|e^{t/2}F_\sigma\|_2\le\sqrt3\,3^m\|F_\sigma\|_2,\qquad
\|F_\sigma(\cdot+s)\|_2
\le\min(1,\sqrt3\,3^me^{-s/2})\|F_\sigma\|_2.
\tag{W207}
$$
There is no atom-count, maximum-pole or separation constant.

Put $T=m+1$. Reusing W182's tail integration and right fractional integral gives, for every integer $j\ge1$,
$$
\|t^jF_\sigma\|_2\le[C(T+j)]^j\|\sigma\|_H,\qquad
\|p^{-j}\sigma\|_H
\le\left[\frac{C(T+j)}j\right]^j\|\sigma\|_H
\le(CT)^j\|\sigma\|_H.
\tag{W208}
$$
Every nonnegative multiplier preserves the same separator, so W207 also applies to each weighted measure before its norm is estimated. With $E=e^{-2A}$, $B_E=(1-c_*E/p)^{-1}$ and $M_E=B_E/p$, the geometric series at sufficiently small $ET$ therefore gives
$$
\|B_E\sigma\|_H\le C\|\sigma\|_H,\qquad
\|M_E\sigma\|_H\le CT\|\sigma\|_H.
\tag{W209}
$$
These are the time and multiplier inputs for the unchanged complete source feature.

### Control the sector Cauchy transform without counting its support

Use the same fixed $\Omega,\Gamma,\vartheta,r_0=1/2$ as W194--W201, and define
$$
\mathscr R_\sigma(\zeta)=\int\frac{a(p)}{\zeta-p}d\sigma(p)
=-f_\sigma(-\zeta),\qquad
b_0=\min(\tan(\vartheta/2),1/3)>0.
$$
The model-space part of W206 obeys $\|h(-\cdot)\|_{L^2(\Gamma)}\le Cb_0^{-m}\|h\|_{H^2}$ by W200's conjugation and ray calculation, now with the anchor product. Also $|b(-\zeta)|=|b(\zeta)|^{-1}\le b_0^{-m}$ on $\Gamma$.

For the positive remainder, on either ray $|re^{\pm i\vartheta}-p|\ge\sin(\vartheta/2)(r+p)$, whence $|\mathscr R_\tau(re^{\pm i\vartheta})|\le C_\vartheta f_\tau(r)$. The owned Carleman bound gives $\int_0^\infty|f_\tau(r)|^2dr\le\pi Q_H(\tau)$. On the inner arc,
$$
|\mathscr R_\tau(\zeta)|\le2\int\frac{a(p)}p d\tau(p),\qquad
\left(\int\frac{a(p)}p d\tau(p)\right)^2\le2Q_H(\tau),
$$
using $(p+q)/(pq)\le2$ and positivity. Combining these estimates with the orthogonal identity W206 gives
$$
\|\mathscr R_\sigma\|_{L^2(\Gamma)}
\le Cb_0^{-m}\sqrt{Q_H(\sigma)}.
\tag{W210}
$$
The continuation of W206 to $-\Gamma$ stays outside the negative real Stieltjes cut and the anchor poles. Compact finite sources justify Cauchy and Fubini on finite contours; their total variation is not used in the final norm bound. Finite sign changes are not identified with a finite Nevanlinna negative index.

### Consume the complete direct and reflected estimates on this source

The exact W184--W185 feature and W190 Frullani identity extend to a compact finite measure by normal absolute convergence and finite-measure integration. In W186--W192 replace the finite-site inputs by W207--W209. Their time tails and modal errors now cost $C3^me^{-\kappa/E}$. The amplitude correction and arithmetic log-mode charge remain paid on the same measure. For $T\le c_0/E$ with a sufficiently small fixed $c_0$, this yields
$$
\mathscr S=\|F^\Theta\|_W^2\ge Q/4,\qquad
Q_{\mathcal D_A^1}(\sigma)
\ge\left[1-\frac{\log T}{2A}-\frac{C_{\rm dir}}A\right]\mathscr S,
\qquad Q=Q_H(\sigma).
\tag{W211}
$$
The tail split is $J=\lceil C_0T\rceil$; the change in logarithmic notation only changes the fixed constant. No theta cutoff or uncharged logarithmic observable is introduced.

W199's complete reflected-sector pointwise error had no point-count assumption. Pair it through W210 instead of finite-node W200. The same Carleman-square kernel bounds the double boundary integral absolutely. Outer arcs vanish since a fixed compact Stieltjes source has $\mathscr R_\sigma(\zeta)=O(1/\zeta)$ outside its support and the pointwise error kernel is $O(\log|\zeta|/|\zeta|)$. Thus
$$
|Q_{\Delta_A}(\sigma)|
\le\frac CA b_0^{-2m}e^{-\kappa/E}Q,
\qquad\Delta_A=R_A^{\rm act}-R_A^1.
\tag{W212}
$$
W178 and W209 also give $Q_{R_A^1}(\sigma)\le[\pi/4+C(ET)^2]Q/A$. Consequently the full actual odd kernel satisfies
$$
Q_{\mathcal K_A^1}(\sigma)\ge
\left[1-\frac{\log T}{2A}-\frac{C_{\rm dir}}A\right]\mathscr S
-\frac1A\left[\frac\pi4+C(ET)^2+Cb_0^{-2m}e^{-\kappa/E}\right]Q.
\tag{W213}
$$
Every theta mode, reflected exterior and direct contribution remains on the same source.

### One common start for exponential sign degree on arbitrary compact supports

Choose fixed $c>0$ with $2c\le c_0$, small enough for the preceding moment/modal conditions, for the costs $c\log3$ and $c\log(b_0^{-2})$ to fit within the paid source exponents, and for $-\tfrac12\log(2c)-C_{\rm dir}$ to exceed four times the fixed reflected budget plus eight. At one common high start, $0\le m\le\lfloor ce^{2A}\rfloor$ implies $T=m+1\le2c/E$ and W213 gives $Q_{\mathcal K_A^1}(\sigma)\ge Q_H(\sigma)/A$.

For the exact Gaussian return $\sigma_1=(1-c_*E/p)\sigma_g$, the multiplier is positive and preserves the same separator. W208 gives $\|\sigma_1-\sigma_g\|_H\le CET\|\sigma_g\|_H$. Shrink $c$ once more so this is at most half the original norm. With slack,
$$
Q_{\mathcal K_A^g}(\sigma_g)\ge\frac1{8A}Q_H(\sigma_g)>0,
\qquad A\ge A_*,\quad
0\le m\le\lfloor ce^{2A}\rfloor,\quad\sigma_g\ne0.
\tag{W214}
$$
Strictness uses the owned compact moment uniqueness; the zero measure contributes zero.

In physical coordinates this applies to a real compact finite measure $\mu$ on $[A,\infty)$ satisfying $\epsilon_0\prod_{k=1}^m(a-t_k)\,d\mu\ge0$ with $t_k\ge A$. Use exactly $d\sigma_g=d\mu/(\cosh uD_A^g(u))$ and $p=e^{2u}$. The anchor factor is $b(p)=\prod_k\tanh(a-t_k)$, so the positive transport preserves the separator signs and the exact equality $Q_{L_0}(\mu)=Q_{\mathcal K_A^g}(\sigma_g)$.

For a complex measure, impose this real separator condition separately on its real and imaginary parts, allowing different anchors and global signs and degrees at most the cap. Both actual and Hardy kernels are real symmetric, so their Hermitian quadratic forms are the sums of the two real forms. W214 applies to each; a nonzero complex measure has at least one strictly positive component. This does not define an order on complex coefficients or assert unrestricted complex continuum positivity.

W204 bounded the number of support points. W214 instead permits arbitrarily many atoms and continuum measures at the stated sign degree, on compact supports of arbitrary width and density. W77's width-free start $\exp(Cm^4\log(m+1))$ is not repeated; the new growing-degree schedule is $\lfloor ce^{2A}\rfloor$ at one common start in the same physical separator class and original Gaussian metric. The sufficient cofinal arbitrary-sign complexity $e^{2A}g(A)$ with $g(A)\to\infty$ and common-start all-order positivity remain unproved. No numerical constant/start, experiment, Lean/CI/merge certification or literature priority is supplied.

## Remote sign separators have a smaller cost in the complete direct theta source

The complete actual direct component admits a pole-sensitive extension of W193 and W211. There are fixed $c>0,A_*>0$ such that its original Gaussian Hardy margin $1/(8A)$ holds for compact finite real signed measures on $[A,\infty)$ with a real-root separator satisfying
$$
\epsilon_0\prod_{k=1}^m(a-t_k)\,d\mu(a)\ge0,
\qquad t_k\ge A,\quad\epsilon_0\in\{-1,1\},\qquad
\Xi_A=1+\sum_{k=1}^m e^{-2(t_k-A)}\le ce^{2A},
\quad A\ge A_*.
\tag{W215}
$$
The number $m$ is finite but has no separate bound. Repeated roots and root atoms are allowed. A complex measure requires this condition separately on its real and imaginary parts, with possibly different roots and global signs. Every measure has compact support; its upper endpoint, density and atom count are unrestricted. This concerns the complete actual direct kernel $K_0(a,b)$ from W185. It does not assert positivity of the full odd difference $L_0$ on this larger class.

Reuse the classical model-space conjugation and Hardy normalization cited at W181, the same-source decomposition W205--W206, and the complete direct feature W184--W191. The orthogonal decomposition and interior-line contraction are classical. The additional content is the position-sensitive cost in that complete-source application, including its arithmetic log-mode charge and exact Gaussian return. There is no separate generic theorem or literature-priority claim.

### Retain the anchor positions in the shifted-line product

Use $p=e^{2(a-A)}\ge1$, $r_k=e^{2(t_k-A)}\ge1$, $E=e^{-2A}$, and the same $a(p)=(p+1)/\sqrt2$, $F_\sigma$, $f_\sigma$ and $Q_H(\sigma)$ as W205. After the harmless global sign, let
$$
b(s)=\prod_{k=1}^m\frac{s-r_k}{s+r_k},\qquad
\tau=b(p)\sigma\ge0,\qquad
f_\sigma=h+bf_\tau,\quad h\in K_b.
$$
The orthogonal norm identity W206 remains exact, including root atoms and repeated anchors. Put $S=\sum_k r_k^{-1}$ and $\Xi=1+S$. For $r\ge1$,
$$
\log\frac{r+1/2}{r-1/2}\le\frac{\log3}{r}.
$$
Indeed the convergent expansion is $2\sum_{j\ge0}(2r)^{-(2j+1)}/(2j+1)$, and multiplication by $r$ leaves a decreasing function of $r\ge1$, with value $\log3$ at one. Consequently
$$
|b(1/2+iy)|\ge3^{-S},\qquad
|b(-1/2+iy)|\le3^S.
$$
Apply the owned conjugation to $h$, retaining these exact anchor factors before the Hardy interior-line contraction. If $H=\operatorname{Lap}^{-1}h$, it gives $\|e^{t/2}H\|_2\le3^S\|H\|_2$. Positivity gives $\|e^{t/2}F_\tau\|_2\le\sqrt2\|F_\tau\|_2$, as in W207. The triangle inequality and orthogonal identity therefore yield
$$
\|e^{t/2}F_\sigma\|_2\le\sqrt3\,3^S\|F_\sigma\|_2,
\qquad
\|F_\sigma(\cdot+s)\|_2
\le\min(1,\sqrt3\,3^Se^{-s/2})\|F_\sigma\|_2.
\tag{W216}
$$
All constants depend on $S$, rather than on the dimension $m$ of the auxiliary model space. For $m=0$, $h=0$, $S=0$, and the same bound holds.

### Pay the complete feature and its arithmetic charge in the same weighted complexity

The W182/W208 tail integration and fractional-integral argument now split at $C\Xi$. For every integer $j\ge1$ they give
$$
\|t^jF_\sigma\|_2\le[C(\Xi+j)]^j\|\sigma\|_H,
\qquad
\|p^{-j}\sigma\|_H
\le\left[\frac{C(\Xi+j)}j\right]^j\|\sigma\|_H
\le(C\Xi)^j\|\sigma\|_H.
\tag{W217}
$$
Every nonnegative multiplier retains the same roots and the same $S$. Thus, for sufficiently small $E\Xi$, the geometric-series argument W183 gives $\|B_E\sigma\|_H\le C\|\sigma\|_H$ and $\|M_E\sigma\|_H\le C\Xi\|\sigma\|_H$.

Keep the complete actual $F^\Theta$, increasing weight $W$, and both corrections in W190 unchanged. W216 replaces $3^N$ in W186--W189 by $\sqrt3\,3^S$. The modal tail and its log-mode charge are bounded by $C3^Se^{-\kappa/E}\sqrt{Q_H(\sigma)}$. Choosing a fixed sufficiently small cap $E\Xi\le c_0$ pays this tail at one common high start, and
$$
\mathscr S=\|F^\Theta\|_W^2\ge Q_H(\sigma)/4.
$$
The complete shifted feature obeys $\|F^\Theta(\cdot+s)\|_W\le C3^S(1+s)^2e^{-s/4}\sqrt{\mathscr S}$, as well as the unchanged shift contraction. In the exact W190 pairing, split its scalar logarithm integral at $J=\lceil C_0\Xi\rceil$. The tail is paid by W216, the interval $[1,J]$ costs $\log\Xi+C$, and W217 pays the amplitude correction. The arithmetic term $-\sum_{\ell\ge1}(\log\ell)F_\ell$ is retained and paid by the same modal tail. Hence
$$
Q_{\mathcal D_A^1}(\sigma)\ge
\left[1-\frac{\log\Xi}{2A}-\frac{C_{\rm dir}}A\right]\mathscr S,
\qquad E\Xi\le c_0.
\tag{W218}
$$
No estimate of the unbounded position multiplier $u\sigma$ is substituted for the joint W190 identity. Compact finite support justifies its integrals exactly as at W211, without using total variation in any final norm bound.

Choose fixed $c>0$ small enough for these modal and multiplier conditions and for $-\tfrac12\log c-C_{\rm dir}\ge8$. Under $\Xi\le c/E$, W218 gives $Q_{\mathcal D_A^1}(\sigma)\ge2Q_H(\sigma)/A$. The exact original Gaussian return is $\sigma_1=(1-c_*E/p)\sigma_g$. This positive multiplier preserves the same weighted separator, and W217 gives $\|\sigma_1-\sigma_g\|_H\le CE\Xi\|\sigma_g\|_H$. Shrink $c$ once more to make this at most half the original norm. With slack,
$$
Q_{\mathcal D_A^g}(\sigma_g)\ge\frac1{8A}Q_H(\sigma_g)>0,
\quad A\ge A_*,\quad\Xi\le ce^{2A},\quad\sigma_g\ne0.
\tag{W219}
$$
The physical transport is the same positive $d\sigma_g=d\mu/(\cosh uD_A^g(u))$ as W214. Since $p=e^{2u}$ is increasing and $b(p)=\prod_k\tanh(a-t_k)$, the separator signs are exactly those in W215. Real symmetric kernels split the complex Hermitian form into its real and imaginary measures, so W219 holds under their separate W215 conditions. The zero measure contributes zero; strictness for a nonzero compact measure uses the owned moment uniqueness.

### The larger direct class is not a change of the lower support endpoint

At a fixed admitted $A$ with $ce^{2A}>2$, retain a positive atom at $a=A$. For arbitrarily large even $m$, choose $R$ so large that $m/R\le ce^{2A}-1$, take $m$ distinct separator roots in $[R,2R]$, and place alternating-sign atoms in the $m+1$ complementary intervals of that block. Their signs can be chosen so that $\prod_k(p-r_k)\,d\sigma\ge0$, including the retained atom at $p=1$. Then $\Xi\le1+m/R\le ce^{2A}$. There are $m$ actual sign changes, so no smaller-degree polynomial separates these alternating atoms. The lower support endpoint is still $A$, and $m$ has no bound as $R$ grows. Thus neither the old global $m\le ce^{2A}$ contract nor moving the entire support to a higher start supplies this fixed-$A$ direct conclusion. This is an admissible family construction, not an executed numerical experiment.

For the complete actual odd kernel, the W212 reflected-source estimate still contains $b_0^{-2m}$. W215 controls $\sum_k r_k^{-1}$ and does not control that factor. No reciprocal-root replacement for the actual reflected error is established here. The new complete-direct estimate, the old full odd-kernel estimate W214, and their different source classes must remain distinct. There is no full odd-kernel positivity claim on W215, unrestricted sign or unbounded-support theorem, sufficient cofinal positivity, numerical constant/start, Lean certification or literature-priority claim.

## Pairing the logarithmic theta dilations pays the complete reflection

The complete actual reflected error admits a uniform bound in an exponentially weighted norm of the same source, without a support-count or sign condition. Its consumer extends the full odd-kernel conclusion W214 to the position-weighted separator class W215. There are fixed $c>0,A_*>0$ such that every compact finite real signed measure on $[A,\infty)$ satisfying W215, with $A\ge A_*$ and $\Xi_A\le ce^{2A}$, has original Gaussian Hardy margin $1/(8A)$ for the complete actual $L_0$. Complex measures require the separator condition separately on their real and imaginary parts. No upper support endpoint, atom-count or internal-gap restriction is added.

Reuse the exact complete theta series, folded model W174--W178, direct feature W184--W191, source decomposition W205--W206, and position-sensitive shifts and Gaussian return W215--W219. The classical Hardy and Carleman suppliers are unchanged. The additional interface pairs the two exchanged logarithmic modes before bounding their finite-interval correction. It does not replace the old sector Cauchy norm by a reciprocal-root bound, or assert that the noneven first-mode source is even. This is paper mathematics, without a Lean-certification or literature-priority claim.

### Keep every finite modal push-forward on the same source

Write $\phi=\Phi_1$, $E=e^{-2A}$, $\varepsilon=E/\pi$, $c_*=3/(2\pi)$, $p=e^{2(a-A)}\ge1$, and $a(p)=(p+1)/\sqrt2$. Keep $B_E=(1-c_*E/p)^{-1}$, $M_E=(p-c_*E)^{-1}$ and the first-mode normalization
$$
w_A(a)=\cosh(a-A)D_A^1(a-A),\qquad
w_A(a)\phi(a)=C_Aa(p),\qquad C_A^2=\frac{4\pi}{AE}.
$$
For a compact finite complex measure $\sigma$ on $p\ge1$, let $d\mu(a)=w_A(a)d\sigma(p)$. The complete source identity is
$$
\Phi(x)=\sum_{\ell\ge1}\ell^{-1/2}\phi(x+\log\ell),\qquad x\in\mathbb R.
$$
For a finite cutoff $L$, push $\ell^{-1/2}\mu$ forward by $a\mapsto a+\log\ell$, and divide there by $w_A$. Call the resulting normalized measure $\sigma_\ell$, and put $\sigma_{\le L}=\sum_{\ell\le L}\sigma_\ell$. Its new parameter is $p'=\ell^2p$. With $S_\ell=\pi(\ell^2-1)/E$, direct substitution gives
$$
\begin{aligned}
F_{\sigma_\ell}(t)
&=\ell^4F_{B_E\sigma}(\ell^2t+S_\ell)
 -c_*E\ell^2F_{M_E\sigma}(\ell^2t+S_\ell),\\
F_{M_E\sigma_\ell}(t)
&=\ell^2F_{M_E\sigma}(\ell^2t+S_\ell),\qquad \sigma_1=\sigma.
\end{aligned}
\tag{W220}
$$
Indeed the pushed mass satisfies
$a(p')d\sigma_\ell(p')=a(p)\ell^4e^{-S_\ell p}(1-c_*E/(\ell^2p))B_E(p)d\sigma(p)$.
Every finite push-forward is a compact finite measure. No finite total-variation claim is made for the infinite unnormalized physical sum $\sum\ell^{-1/2}T_{\log\ell}\mu$; only the normalized feature limits below are used.

### Pair the two exchanged modes before taking absolute values

For any source function $\varphi$, define its folded reflection by
$$
R_\varphi^{\rm fold}(a,b)=\frac12\int_{|(a-b)/2|}^\infty
y\varphi((a+b)/2+y)\varphi((a+b)/2-y)\,dy.
$$
For the complete even $\Phi$ this is the actual reflected component. For $\phi$, it is precisely the owned folded model, rather than a claim about an even extension of $\phi$.

Let $\ell<k$, $H_{\ell k}=\tfrac12\log(k/\ell)>0$, $d=(a-b)/2$ and $z=(a+b)/2+\tfrac12\log(\ell k)$. Pair the $(\ell,k)$ and $(k,\ell)$ products in the finite source expansion. Their sum is even in the original integration variable $y$, so its weighted integral can start at the signed $d$. Opposite changes of variables turn the new integrands into $g(v)=\phi(z+v)\phi(z-v)$, which is even regardless of whether $\phi$ is even. Thus the paired raw contribution, before the coefficient $(\ell k)^{-1/2}$, is
$$
\begin{aligned}
&R_\phi^{\rm fold}(a+\log\ell,b+\log k)
 +R_\phi^{\rm fold}(a+\log k,b+\log\ell)\\
&\hspace{8mm}+\frac{H_{\ell k}}2\int_\ell^k
 \phi(a+\log s)\phi(b+\log(\ell k/s))\frac{ds}s.
\end{aligned}
\tag{W221}
$$
To check the correction, the two shifted integrals have weights $v-H$ and $v+H$ and lower limits $d+H$ and $d-H$. Their difference of unweighted tails is $H\int_{d-H}^{d+H}g(v)dv$; the original factor $1/2$ is retained. On this finite interval both physical arguments are at least $\min(a,b)+\log\ell\ge A$.

Put $G_s=\int\phi(a+\log s)d\mu(a)$. If $R_{A,L}^{\rm act}$ denotes the same folded integral with the finite theta sum, W221 gives the exact finite identity
$$
Q_{R_{A,L}^{\rm act}}(\sigma)
=Q_{R_A^1}(\sigma_{\le L})
 +\sum_{\ell<k\le L}\frac{H_{\ell k}}{2\sqrt{\ell k}}
 \int_\ell^k\overline{G_s}G_{\ell k/s}\frac{ds}s.
\tag{W222}
$$
The finite-interval integral is real, since $s\mapsto\ell k/s$ preserves $ds/s$ and exchanges the two factors. It is bounded in absolute value below; no positive-form assertion for this correction is needed.

### The modal norm limits require no sign separator

For the original compact source define $Q_+=\|e^{t/2}F_\sigma\|_2^2$. This is finite because $p\ge1$. In this norm a right shift contracts by $e^{-s/2}$. The owned right-integral formula for $p^{-j}$ therefore gives norm at most $2^j$, without a sign condition. For sufficiently small fixed $E$, the geometric series yields
$\|e^{t/2}F_{B_E\sigma}\|_2+\|e^{t/2}F_{M_E\sigma}\|_2\le C\sqrt{Q_+}$.
Changing variables in W220 now gives
$$
\|\sigma_\ell\|_H\le C\ell^3e^{-S_\ell/2}\sqrt{Q_+},\qquad
\|M_E\sigma_\ell\|_H\le C\ell e^{-S_\ell/2}\sqrt{Q_+}.
\tag{W223}
$$
In particular the feature sums converge in $L^2$, and their differences from $F_\sigma,F_{M_E\sigma}$ are at most $Ce^{-\kappa_0/E}\sqrt{Q_+}$ for some fixed $\kappa_0>0$. Applying the two bounded model operators W176--W178 to the finite sums and passing to their norm limits gives
$|\lim_LQ_{R_A^1}(\sigma_{\le L})-Q_{R_A^1}(\sigma)|\le Ce^{-\kappa_0/E}Q_+/A$.
The model's second channel is still used only in absolute norm.

### The finite interval keeps the joint Gaussian time gap

For $s\ge1$ set $S_s=\pi(s^2-1)/E$ and
$$
V(t)=F_{B_E\sigma}(t)-\frac{c_*E}{1+\varepsilon t}F_{M_E\sigma}(t).
$$
The same-source normalization above gives exactly
$$
G_s=C_As^{9/2}V(S_s),\qquad
\|e^{t/2}V\|_2^2\le CQ_+.
\tag{W224}
$$
For every $s\in[\ell,k]$,
$$
S_s+S_{\ell k/s}\ge\frac{2\pi(\ell k-1)}E.
$$
Keep this joint damping before taking absolute values. With $V_+(t)=e^{t/2}V(t)$, Cauchy--Schwarz and the measure-preserving involution $s\mapsto\ell k/s$ give
$$
\begin{aligned}
\left|\int_\ell^k\overline{V(S_s)}V(S_{\ell k/s})\frac{ds}s\right|
&\le e^{-\pi(\ell k-1)/E}
 \int_\ell^k|V_+(S_s)|^2\frac{ds}s\\
&\le\frac{E}{2\pi\ell^2}e^{-\pi(\ell k-1)/E}\|V_+\|_2^2.
\end{aligned}
\tag{W225}
$$
Here $ds/s=E\,dS_s/(2\pi s^2)$. In W222 the powers from W224 combine to $(\ell k)^4$ after its $(\ell k)^{-1/2}$ coefficient. Since $C_A^2=4\pi/(AE)$, the absolute value of that pair's correction is at most
$C H_{\ell k}(\ell k)^4\ell^{-2}e^{-\pi(\ell k-1)/E}Q_+/A$.
The full double sum is at most $Ce^{-\kappa_1/E}Q_+/A$ for a fixed $\kappa_1>0$, since $\ell k\ge2$ and the remaining factors grow polynomially with a logarithm.

For each fixed compact physical source, the complete modal expansion may also be passed through the folded integral. The absolute Gaussian fourth- and second-moment sums used at W195 control the small argument by a fixed power of its inverse; the other source argument tends to $+\infty$ and has double exponential decay. This is an integrable bound uniform on the compact pair of source sites. Finite total variation then justifies the limit of W222. These domination constants justify the identity only; they do not enter the uniform final norm estimate.

Consequently the complete actual error, including all mixed modes and the full small-argument exterior, satisfies
$$
|Q_{\Delta_A}(\sigma)|
\le\frac CAe^{-\kappa/E}Q_+,
\qquad \Delta_A=R_A^{\rm act}-R_A^1,
\quad Q_+=\|e^{t/2}F_\sigma\|_2^2.
\tag{W226}
$$
This bound holds for every compact finite complex measure on $p\ge1$ at one common high start, without a separator, count, width or gap condition. It is a weighted-norm comparison; it does not give an unrestricted comparison in $Q_H$.

### Consume the complete reflection at reciprocal separator cost

Return to a real signed source with the W215 separator, $S=\sum r_k^{-1}$ and $\Xi=1+S$. W216 gives $Q_+\le3\cdot9^SQ_H(\sigma)$. W217 and W178 bound the folded model above by $[\pi/4+C(E\Xi)^2]Q_H(\sigma)/A$. Combining W226 with the complete actual direct lower W218, on the same measure and with $\mathscr S\ge Q_H(\sigma)/4$, gives
$$
\begin{aligned}
Q_{\mathcal K_A^1}(\sigma)\ge{}&
\left[1-\frac{\log\Xi}{2A}-\frac{C_{\rm dir}}A\right]\mathscr S\\
&-\frac1A\left[\frac\pi4+C(E\Xi)^2
 +Ce^{-\kappa/E+2(\log3)S}\right]Q_H(\sigma).
\end{aligned}
\tag{W227}
$$
Choose fixed $c>0$ sufficiently small for the existing direct/modal conditions, for $2c\log3<\kappa/2$, and for $-\tfrac12\log c-C_{\rm dir}$ to exceed four times the fixed reflected budget plus eight. At one common high start, $\Xi\le c/E$ then gives $Q_{\mathcal K_A^1}(\sigma)\ge Q_H(\sigma)/A$.

The exact positive Gaussian return $\sigma_1=(1-c_*E/p)\sigma_g$ retains the same separator and reciprocal mass. W217 gives $\|\sigma_1-\sigma_g\|_H\le CE\Xi\|\sigma_g\|_H$. Shrink $c$ once more to make this at most half the original norm. With slack,
$$
Q_{\mathcal K_A^g}(\sigma_g)\ge\frac1{8A}Q_H(\sigma_g)>0,
\qquad A\ge A_*,\quad\Xi\le ce^{2A},\quad\sigma_g\ne0.
\tag{W228}
$$
The original physical transport and separator signs are exactly those in W215/W219, with $\Xi=\Xi_A$. Both kernels are real symmetric, so the separate real/imaginary contracts give the same Hermitian bound for a complex measure. Nonzero compact moment uniqueness supplies strictness; the zero measure contributes zero.

This pays the actual reflection missing from W219 and extends W214 from total separator degree to reciprocal separator mass. The fixed-low-support, arbitrarily-many-remote-sign-changes family described after W219 remains admitted for the smaller fixed $c$ once the common start is high enough. The proof keeps all theta modes and exterior terms jointly; it does not contradict the failure of a reciprocal-mass bound for the unrestricted old sector Cauchy norm. At each fixed compact window the weighted cap still restricts the number of local changes. Sufficient cofinal arbitrary-sign positivity and common-start all-order positivity remain unproved. No unbounded-support physical source, derivative distribution, numerical constant/start, Lean/CI/merge certification or literature priority is supplied.
