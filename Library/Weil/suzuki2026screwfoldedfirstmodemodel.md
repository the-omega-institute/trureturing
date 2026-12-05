---
bibkey: suzuki2026screwfoldedfirstmodemodel
authors: trureturing research synthesis
year: 2026
title: "The folded first-mode model has negative local samples at exponential order"
doi: null
url: https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Weil/suzuki2026screw.md#the-folded-first-mode-model-has-negative-local-samples-at-exponential-order
claim: "Repository applications beginning with the folded first-mode model has negative local samples at exponential order. Each result uses the hypotheses stated in its section."
strata_touched: []
license: Apache-2.0
triage: anchor
---

# Research notes

The [source note](suzuki2026screw.md) carries the bibliography and statement of scope. The [earlier version](https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Weil/suzuki2026screw.md#the-folded-first-mode-model-has-negative-local-samples-at-exponential-order) records these sections in their original setting.

## The folded first-mode model has negative local samples at exponential order

There are fixed $C,A_*>0$ such that, for every $A\ge A_*$ and every $w>0$, one finite real source $\mu$ on at most $\lceil Ce^{2A}\rceil$ distinct sites in $[A,A+w)$ satisfies
$$
Q_{D_\phi}(\mu)<0,\qquad
Q_{D_\phi-R_\phi^{\rm fold}}(\mu)<0,
\qquad \phi=\Phi_1.
\tag{W229}
$$
Here $D_\phi$ is the first-mode direct kernel obtained by replacing both sources in W185 by $\phi$, and $R_\phi^{\rm fold}$ is exactly the folded model in W221. The first mode is not even. This is a statement about that model, not a negative sample of the complete actual theta kernel. The full-source result W228 is unchanged.

Reuse the scalar Frullani formula at W168/W190, the complete folded model and its absolute operator bounds W176--W177, and the classical quarter-Gamma multiplier already used in the [actual Weil normalization](frankliebseiringer2006hardy.md#common-test-and-normalization). The weighted approximation reuses [B. R. Draganov, *Strong converse inequalities for the weighted simultaneous approximation by the Szász--Mirakjan operator*, Serdica Math. J. 46 (2020), 261--286, pp.261--262, operator definition, weight (1.1) and the unnumbered direct estimate attributed there to [8, Theorem 1.2]](https://serdica.math.bas.bg/index.php/serdica/article/download/188/110/362). That direct supplier is Draganov, *Direct estimates of the weighted simultaneous approximation by the Szász--Mirakjan operator*, Period. Math. Hungar. 83 (2021), 88--109, [DOI 10.1007/s10998-020-00370-x](https://doi.org/10.1007/s10998-020-00370-x). The additional interface keeps the first-mode polynomial and logarithm commutator, pays the whole folded reflection, and transports one smooth negative profile to finite real sources with the count in W229. No new general Gamma, approximation or Carleman theorem, Lean certification or literature priority is claimed.

### Keep the physical feature and its logarithm in the correct order

For a finite physical source, put $p_j=e^{2a_j}$ and
$$
F(x)=\sum_j\mu_j e^{9a_j/2}e^{-p_jx},\qquad
(IF)(x)=\int_x^\infty F(y)dy,\qquad
(LF)(x)=\sum_j(\log p_j)\mu_j e^{9a_j/2}e^{-p_jx}.
$$
The owned Frullani formula writes $LF=\int_0^\infty(e^{-s}F-F(\cdot+s))ds/s$. Use it also to define $L$ on the smooth decaying profiles below. Set $BF=F-3IF/(2x)$. With $x=\pi e^{2r}$, the first-mode feature is $4\pi^2(x/\pi)^{9/4}BF(x)$. Multiplication of the original source by $a=(\log p)/2$ gives $BLF/2$, rather than $LBF/2$. Direct substitution therefore gives the exact physical form
$$
\mathcal D_\pi(F)=\frac2{\sqrt\pi}\int_\pi^\infty x^{7/2}
\left[\log(x/\pi)|BF|^2+
\Re\bigl(\overline{BF}\,BLF\bigr)\right]dx
=Q_{D_\phi}(\mu).
\tag{W230}
$$

### The homogeneous feature has the existing negative Gamma baseline

Let $\mathcal D_0$ be W230 with lower limit zero. For real $F\in C_c^\infty(0,\infty)$, put $g(u)=e^{9u/4}F(e^u)$ and use the unitary Fourier convention $g(u)=(2\pi)^{-1/2}\int\widehat g(\xi)e^{-i\xi u}d\xi$. Write
$$
z=\frac94+i\xi,\qquad
h(z)=1-\frac3{2(z-1)}=\frac{z-5/2}{z-1}.
$$
Right integration and the classical [digamma integral](https://dlmf.nist.gov/5.9.E16), with the owned Frullani formula, give
$I x^{-z}=x^{1-z}/(z-1)$ and $Lx^{-z}=(\operatorname{digamma}(z)-\log x)x^{-z}$. Consequently
$$
BLx^{-z}=\left[h(z)(\operatorname{digamma}(z)-\log x)+h'(z)\right]x^{-z}.
$$
The $h'$ term is retained. Digamma recurrence gives
$$
\operatorname{digamma}(z)+\frac{h'(z)}{h(z)}
=\operatorname{digamma}(z-2)+\frac1{z-2}+\frac1{z-5/2}.
$$
The last two reciprocals have zero real sum on this line. Mellin Plancherel yields
$$
\mathcal D_0(F)=\frac2{\sqrt\pi}\int_{\mathbb R}
|\widehat g(\xi)|^2|h(9/4+i\xi)|^2
\left[\Re\operatorname{digamma}(1/4+i\xi)-\log\pi\right]d\xi.
\tag{W231}
$$
Compact logarithmic support gives rapidly decaying Fourier coefficients. The right-integral tails at zero, multiplied by $x^{7/2}$, are integrable; the digamma multiplier grows only logarithmically. Truncation and Plancherel thus justify this identity on the displayed profile class. It reuses the quarter-Gamma multiplier at Fourier frequency $2\xi$. At zero its value is $[\operatorname{digamma}(1/4)-\log\pi]/25<0$. For nonzero real $\eta\in C_c^\infty(\mathbb R)$, take $g_T(u)=T^{-1/2}\eta(u/T)$. Its Fourier mass concentrates at zero, so one fixed sufficiently large $T$ gives a real compact smooth $F$ with $\mathcal D_0(F)<0$.

### Pay the cutoff and the whole folded reflection

Put $F_R(x)=R^{-9/4}F(x/R)$. Its homogeneous form is unchanged: the $-\log R$ in $L$ cancels the scale term in $\log x$. In W230 the lower limit becomes $\pi/R$, whence $\mathcal D_\pi(F_R)\to\mathcal D_0(F)<0$.

To pay the reflection, write $P=e^{2A}$, $E=1/P$, and retain the owned normalization $d\mu=w_A\,d\sigma$, $w_A=\cosh(a-A)D_A^1(a-A)$, $C_A^2=4\pi P/A$. With the normalized parameter $p=e^{2(a-A)}$, W220's identity $w_A\phi(a)=C_A(p+1)/\sqrt2$ gives exactly, at $x=\pi+t/P$,
$$
F_\sigma(t)=\frac{4\pi^2}{C_A}[F(x)-c_*IF(x)],\qquad
F_{M_E\sigma}(t)=\frac{4\pi^2P}{C_A}IF(x),\qquad c_*=\frac3{2\pi}.
$$
The second equality cancels the original site factor $1-c_*/(Pp)$; no small inverse-multiplier norm is assumed. W176--W177 give the physical bound
$$
|Q_{R_\phi^{\rm fold}}(\mu)|\le
\pi^4\int_\pi^\infty|F-c_*IF|^2dx
+c_*\pi^3\int_\pi^\infty|IF|^2dx
=:\mathcal B_\pi(F).
\tag{W232}
$$
The second model channel is used only in absolute norm. For $F_R$, the right side is $O_F(R^{-7/2}+R^{-3/2})$, since the squared norms of $F_R$ and $IF_R$ have those respective scales. Choose and fix $R$ large enough. The resulting one fixed real $f\in C_c^\infty(0,\infty)$, supported in some $[r,M]$ with $0<r<M$, satisfies
$$
\mathcal D_\pi(f)+\mathcal B_\pi(f)<-\delta
\quad\text{for some fixed }\delta>0.
\tag{W233}
$$
This smooth feature is not yet a finite source.

### Approximate in the physical form domain before returning to finite sites

Use $\|v\|_j=\|(1+x)^jv\|_2$ and $\|v\|_X=\|v\|_8+\|v'\|_8$. Right shifts satisfy $\|v(\cdot+s)\|_j\le(1+s)^{-k}\|v\|_{j+k}$. Thus $I$ maps norm $j+2$ to norm $j$. In Frullani, on $0<s<1$ write
$e^{-s}v-v(\cdot+s)=(e^{-s}-1)v-\int_0^s v'(\cdot+u)du$; on $s>1$ use the shift bound with $k=1$. This gives
$$
\|Lv\|_j\le C_j(\|v\|_{j+1}+\|v'\|_j).
\tag{W234}
$$
On $x\ge\pi$, multiplication by $x^{-1}$ is bounded. These estimates control $Bv,BLv$ in norm $3$ by $\|v\|_X$. The weight $x^{7/2}(1+|\log(x/\pi)|)$ is bounded by a constant times $(1+x)^6$ there. Cauchy proves continuity of $\mathcal D_\pi$ and $\mathcal B_\pi$ in $X$.

For real $P\ge1$ use the classical Poisson polynomial approximation
$$
f_P(x)=e^{-Px}\sum_{k\ge0}f(k/P)\frac{(Px)^k}{k!},
\qquad \deg(e^{Px}f_P)\le\lfloor PM\rfloor.
\tag{W235}
$$
The cited primary explicitly permits noninteger $P$. Apply its direct derivative estimate with $r=1$, $\gamma_0=0$, $\gamma_\infty=10$ and weight $\mathfrak w(x)=(1+x)^{10}$. Its conditions $0\le\gamma_0<r$ and $\gamma_\infty\ne r$ hold. Our compact smooth $f$ satisfies all its continuity, local absolute-continuity and weighted derivative requirements. In its $K$-functional choose the competitor to be $f$ itself. The published inequality gives
$$
\|(1+x)^{10}(f_P-f)'\|_\infty
\le\frac{C_f}P,\qquad
C_f=C\|(1+x)^{10}(xf'')'\|_\infty<\infty.
$$
Both $f_P$ and $f$ vanish at infinity, since W235 is a finite polynomial times $e^{-Px}$. Integrating the derivative bound from infinity gives
$|f_P(x)-f(x)|\le C_f(1+x)^{-9}/(9P)$.
Thus $\|f_P-f\|_X=O_f(P^{-1})\to0$, by integrating $(1+x)^{-2}$ for the function and $(1+x)^{-4}$ for its derivative. This is the parameter and norm conversion of the published stronger estimate, rather than a new approximation theorem. W233 remains strictly negative for every sufficiently large $P$.

Write $f_P=e^{-Px}\sum_{k=0}^{n_P}c_{k,P}x^k$, $n_P\le PM$, and deconflate by
$$
f_{P,h}(x)=e^{-Px}\sum_{k=0}^{n_P}c_{k,P}
\left(\frac{1-e^{-hx}}h\right)^k.
\tag{W236}
$$
At fixed $P,n_P$ this converges to $f_P$ in $X$: use $(1-e^{-hx})/h\le x$, its derivative $e^{-hx}\le1$, and polynomial times $e^{-Px}$ domination. It is a real sum of at most $n_P+1$ exponentials with distinct poles $P+jh$. Choose $h>0$ small enough to preserve the strict negative allowance and satisfy $n_Ph<P(e^{2w}-1)$. With $P=e^{2A}$ set $a_j=\tfrac12\log(P+jh)$ and multiply each exponential coefficient by $e^{-9a_j/2}$ to obtain the physical mass $\mu_j$. Every site is in $[A,A+w)$, the count is at most $PM+1\le\lceil Ce^{2A}\rceil$, and W230--W233 give W229. Zero coefficients are removed. Strict negativity excludes the zero measure. The common start and $C$ are independent of $w$; coefficients and gaps are not controlled.

This application excludes the folded first-mode model as a positive proxy on all samples in any sufficient cofinal schedule $e^{2A}g(A)$ with $g(A)\to\infty$: its negative sources already occur at a fixed constant multiple of $e^{2A}$. It neither supplies a negative sample of the complete actual kernel nor proves that a better joint complete-source estimate is impossible. Higher theta modes and the actual model difference cannot simply be dropped on this family. The known negative Gamma baseline, scalar approximation and model operators are reused; the finite physical source/count/window bridge is the additional application. No sharp constant, numerical witness, stable coefficient bound, Lean/kernel or CI/merge certification, exhaustive bibliography or literature priority is supplied.

## A polynomial tail budget pays the complete reflection on a cofinal sample schedule

Use the original Gaussian normalization of W127 on the whole physical half-line $a\ge A$. Put $E=e^{-2A}$, $\tau(t)=1+Et/\pi$ and retain its source feature $F_\sigma(t)=\int(p+1)e^{-pt}d\sigma(p)/\sqrt2$, $p=e^{2(a-A)}\ge1$. Define
$$
Q_{6,A}(\sigma)=\int_0^\infty\tau(t)^6|F_\sigma(t)|^2dt,\qquad
T_{6,A}(\sigma)=\int_{\pi/E}^\infty\tau(t)^6|F_\sigma(t)|^2dt.
$$
There are fixed $C,A_*>0$ such that, for every $A\ge A_*$ and every compact finite complex source on this half-line,
$$
\begin{aligned}
|Q_{R_A^{g,\rm act}-R_A^{g,1}}(\sigma)|
&\le\frac CA\sqrt{Q_{6,A}(\sigma)T_{6,A}(\sigma)},\\
|Q_{R_A^{g,\rm act}}(\sigma)|&\le\frac CA Q_{6,A}(\sigma).
\end{aligned}
\tag{W237}
$$
The first reflected kernel is complete; the second in its difference is the entire folded first-mode model, both in the same original Gaussian normalization. There is no sign, support-count, width or gap restriction in W237. On finite samples it will pay the complete actual reflected debit at a sufficient cofinal count. It supplies no sign for the complete actual direct component, RH or strict Robin for every integer $n>5040$.

Reuse the exact finite modal pairing W221--W222, its complete-source limiting justification, the two model operators W176--W177, the physical model bound W232, and the existing fixed-order time moments W181--W182. The new estimate retains the joint physical time threshold of the paired correction and uses polynomial weighted source norms. It does not replace the old sector Cauchy norm, reprove a Carleman or Hardy theorem, or extend the first-mode positive-proxy route excluded by W229. This is a paper application without Lean certification or a literature-priority claim.

### Use the physical Gaussian source before estimating any modal tail

Write $P=e^{2A}$, $d\mu(a)=w_A^g(a)d\sigma(p)$ with $w_A^g=\cosh(a-A)D_A^g(a-A)$, and introduce the physical feature
$$
\mathscr F(x)=\int e^{9a/2}e^{-e^{2a}x}d\mu(a),\qquad
I\mathscr F(x)=\int_x^\infty\mathscr F(y)dy,\qquad
B\mathscr F=\mathscr F-\frac3{2x}I\mathscr F.
$$
For $b\ge\pi$ let $N_b(\mathscr F)=\|x^3\mathscr F\|_{L^2(b,\infty)}$. The owned right-integral and dilation calculation gives
$$
N_b(B\mathscr F)\le\frac85N_b(\mathscr F),\qquad
N_\pi\bigl(\ell^4\mathscr F(\ell^2\cdot)\bigr)
=\ell^{-3}N_{\pi\ell^2}(\mathscr F).
\tag{W238}
$$
For the first inequality, $I\mathscr F(x)/x=\int_1^\infty\mathscr F(vx)dv$, and Minkowski costs $\int_1^\infty v^{-7/2}dv=2/5$ in this norm. It preserves the tail domain because $vx\ge b$ when $x\ge b$. In particular, with
$\mathscr T_L\mathscr F=\sum_{\ell\le L}\ell^4\mathscr F(\ell^2\cdot)$,
$$
N_\pi(\mathscr T_L\mathscr F)\le C N_\pi(\mathscr F),\qquad
N_\pi(\mathscr T_L\mathscr F-\mathscr F)\le C N_{4\pi}(\mathscr F),
$$
and the feature series converges in $N_\pi$ as $L\to\infty$.

The physical bound W232 and its underlying two bounded Hermitian model operators give a continuous sesquilinear form satisfying
$|\mathscr R_\phi(U,V)|\le C N_\pi(U)N_\pi(V)$.
Here $\phi=\Phi_1$, and only the absolute norm of its second channel is used. The right integrals in W232 are bounded by the same norm: for example, the ordinary right Hardy inequality $\|IU\|_2\le2\|xU\|_2$ applies after extension by zero below $\pi$. Thus
$$
\left|\mathscr R_\phi(\mathscr T_L\mathscr F,\mathscr T_L\mathscr F)
-\mathscr R_\phi(\mathscr F,\mathscr F)\right|
\le C N_\pi(\mathscr F)N_{4\pi}(\mathscr F).
\tag{W239}
$$
This uses finite physical push-forwards first, followed by their feature-norm limit; no finite total variation is asserted for an infinite unnormalized physical sum.

### The paired finite interval forces at least one feature into the tail

For $s\ge1$ the exact first-mode feature is
$$
G_s=\int\phi(a+\log s)d\mu(a)
=4\pi^2s^{9/2}(B\mathscr F)(\pi s^2).
$$
In W222 the original physical feature of the $\ell$-th shifted source is $\ell^4\mathscr F(\ell^2x)$. Consequently its folded-model term is the one in W239. For $\ell<k$, put $q=\ell k$ and $H_{\ell k}=\tfrac12\log(k/\ell)$. The exact remaining pair correction is
$$
8\pi^4H_{\ell k}q^4\int_\ell^k
\overline{(B\mathscr F)(\pi s^2)}
(B\mathscr F)(\pi(q/s)^2)\frac{ds}s.
\tag{W240}
$$
Let $x=\pi s^2$, $y=\pi(q/s)^2$ and $U(x)=x^3B\mathscr F(x)$. Then $xy=\pi^2q^2$, so the integrand's two cubic weights remove $\pi^6q^6$. Split the interval at $s=\sqrt q$. The involution $s\mapsto q/s$ preserves $ds/s$ and exchanges the two halves. On one half $x\ge\pi q\ge2\pi$; Cauchy and $ds/s=dx/(2x)$ therefore give
$$
\int_\ell^k|U(x)U(y)|\frac{ds}s
\le C N_{\pi q}(B\mathscr F)N_\pi(B\mathscr F).
$$
All arguments are at least $\pi$, so its constant is absolute. By W238 the absolute value of W240 is at most
$C H_{\ell k}q^{-2}N_\pi(\mathscr F)N_{\pi q}(\mathscr F)$.
The double sum converges, since
$\sum_{\ell<k}\log(k/\ell)/(\ell k)^2<\infty$.
Thus the complete paired correction is bounded by
$C N_\pi(\mathscr F)N_{2\pi}(\mathscr F)$.

Use W222 at finite $L$. The just proved norm convergence and absolute double sum pay its right side. The owned complete Gaussian-moment domination passes its left side to the actual reflection, including the small-argument exterior where a raw first-mode substitution would be invalid. It follows that
$$
\begin{aligned}
|Q_{R_\Phi-R_\phi^{\rm fold}}(\mu)|
&\le C N_\pi(\mathscr F)N_{2\pi}(\mathscr F),\\
|Q_{R_\Phi}(\mu)|&\le C N_\pi(\mathscr F)^2.
\end{aligned}
\tag{W241}
$$
This keeps the pair before absolute values. It does not use first-mode evenness or a separator estimate for the old sector norm.

### Return exactly to the original Gaussian metric

Let $\phi_g(a)=4\pi^2e^{9a/2-\pi e^{2a}}$ and $C_A^2=4\pi P/A$. W127 and W232 give exactly
$w_A^g(a)\phi_g(a)=C_A(p+1)/\sqrt2$.
At $x=\pi+t/P$ this yields
$$
F_\sigma(t)=\frac{4\pi^2}{C_A}\mathscr F(\pi+t/P),\qquad
N_\pi(\mathscr F)^2=\frac{\pi^3}{4A}Q_{6,A}(\sigma),\qquad
N_{2\pi}(\mathscr F)^2=\frac{\pi^3}{4A}T_{6,A}(\sigma).
\tag{W242}
$$
No inverse multiplier or small-$EN$ norm-return condition is required: the Gaussian site amplitude cancels exactly in this formula. Substitution in W241 proves W237 for the same original source. Compact finite measures have finite displayed moments; their atom count may be unbounded or absent.

### Consume the whole reflected debit beyond the fixed-fraction count

Now let $\sigma$ have $N\ge1$ distinct active sites, after merging equal sites, with arbitrary complex coefficients. Reuse W182's fixed time moments for $j\le3$, with no small-$EN$ restriction. Expanding $\tau^3$ gives
$$
Q_{6,A}(\sigma)\le C(1+EN)^6Q_H(\sigma),\qquad
|Q_{R_A^{g,\rm act}}(\sigma)|
\le\frac CA(1+EN)^6Q_H(\sigma).
\tag{W243}
$$
This holds at one common high start for every finite $N$, with no support endpoint or gap condition. In particular, for
$$
n_A=\left\lceil e^{2A}A^{1/12}\right\rceil,\qquad
1\le N\le n_A,
\qquad
|Q_{R_A^{g,\rm act}}(\sigma)|\le C A^{-1/2}Q_H(\sigma).
\tag{W244}
$$
The ratio $n_Ae^{-2A}$ tends to infinity, as required by the sufficient cofinal count W156. W244 pays only the complete reflected component on that all-sample schedule. Its sign and the sign of the full odd kernel are not assumed.

Retain the complete actual direct form $Q_{\mathcal D_A^g}$ on exactly the same source, with all its modal amplitude and arithmetic logarithmic contributions. The actual full odd form satisfies
$$
Q_{\mathcal K_A^g}(\sigma)
\ge Q_{\mathcal D_A^g}(\sigma)
-\frac CA(1+EN)^6Q_H(\sigma),
\tag{W245}
$$
and the reflected debit is $C A^{-1/2}Q_H$ under W244. A sufficient direct lower margin, or another joint payment giving positivity of this complete form, is still missing. The old exponential $Q_+$ comparison W226 and small-complexity positive result W228 remain valid in their own scopes; W237--W245 add a polynomial/tail payment on a larger finite-sample range and do not enlarge W228's positive range. No actual negative complete-theta witness, common-start all-order positivity, sufficient cofinal positivity, numerical constants/start, Lean/kernel or CI/merge certification, exhaustive bibliography or literature priority is supplied.

## A polynomial budget bounds the complete direct and odd forms from below

The missing direct component in W245 has an unconditional lower bound in the same polynomial metric. There are fixed $C,A_*>0$ such that every $A\ge A_*$ and every compact finite complex source on $[A,\infty)$ satisfy
$$
Q_{\mathcal D_A^g}(\sigma)\ge-\frac CAQ_{6,A}(\sigma),\qquad
Q_{\mathcal K_A^g}(\sigma)\ge-\frac CAQ_{6,A}(\sigma).
\tag{W246}
$$
Here $Q_{6,A}$, the original Gaussian transport, and the complete actual direct and odd kernels are exactly those in W237--W245. Neither sign, atom count, width nor separation is restricted. This gives a full-form lower bound on the sufficient cofinal sample schedule below. Its right side is negative: it proves neither positivity on that schedule nor RH or strict Robin for every integer $n>5040$.

Reuse the owned homogeneous Gamma multiplier W231, scalar Frullani formula, complete theta source W184--W190, physical modal norm W238 and exact Gaussian return W242. The additional interface pays the finite physical cutoff and the entire arithmetic logarithmic mode term in the cubic physical source norm. The classical Mellin/Gamma lower bound is not reproved. Fixed-window semiboundedness of the Weil form is already recorded in [Connes--Consani--Moscovici, Proposition 3.3, arXiv:2511.22755v1, printed p.8](connesconsanimoscovici2026spectral.md); it has a fixed multiplicative support interval and that interval's Hilbert norm. The uniform physical-source estimate here requires the displayed cubic-norm transport and does not reprove their spectral construction. This is paper mathematics without Lean certification, exhaustive bibliography or a literature-priority claim.

### Pay the cutoff without estimating the source position multiplier

Use W230's physical first-mode form $\mathcal D_\pi$, $I$ the right integral, $L$ the forward Frullani logarithm, $c=3/2$, $B=1-cI/x$, and $N_b(F)=\|x^3F\|_{L^2(b,\infty)}$. Initially take a physical feature from a compact finite complex source. Put $F_0=\mathbf1_{[\pi,\infty)}F$ and $m=\int_\pi^\infty F(y)dy$. For $0<x<\pi$,
$$
BF_0(x)=-\frac{cm}x,\qquad
LF_0(x)=-\int_\pi^\infty\frac{F(y)}{y-x}dy,\qquad
ILF_0(x)=\int_\pi^\infty[-\gamma-\log(y-x)]F(y)dy.
$$
The last identity follows from the owned scalar Laplace logarithm formula at $x=\pi$, followed by integration of the preceding expression for $LF_0$. On $x\ge\pi$ the forward shifts and right integrals see only the original $F$, so the direct integrand is unchanged. Consequently
$$
\begin{aligned}
\mathcal D_\pi(F)&=\mathcal D_0(F_0)-\mathcal C_\pi(F),\\
\mathcal C_\pi(F)&=\frac2{\sqrt\pi}\left[
-\frac{9\pi^{5/2}}{25}|m|^2
+\Re\bigl(\overline m\,\ell_\pi(F)\bigr)\right],\\
\ell_\pi(F)&=\int_\pi^\infty k_\pi(y)F(y)dy,\\
k_\pi(y)&=\frac32\int_0^\pi\frac{x^{5/2}}{y-x}dx
-\frac94\int_0^\pi x^{3/2}[\gamma+\log(y-x)]dx.
\end{aligned}
\tag{W247}
$$
This cutoff form has rank at most two in the physical weighted space. The first integral in $k_\pi$ has at most a logarithmic singularity at $y=\pi$; the second is finite there and grows at most logarithmically at infinity. Thus $k_\pi(y)y^{-3}$ is square integrable, as is $y^{-3}$, and Cauchy--Schwarz gives $|m|+|\ell_\pi(F)|\le C N_\pi(F)$ and $|\mathcal C_\pi(F)|\le C N_\pi(F)^2$. No largest-source-position or source-coefficient norm enters.

W231's real Gamma multiplier is bounded below: its rational factor is bounded on $\Re z=9/4$, while the real digamma factor is continuous and tends to positive infinity at large frequency. Its existing Mellin identity therefore gives $\mathcal D_0(F_0)\ge-C\|x^{7/4}F_0\|_2^2$. The zero extension is in that logarithmic form domain. Indeed $g_0(u)=e^{9u/4}F_0(e^u)$ is smooth on each side of its single jump, with integrable one-sided derivative and exponential decay at the right end; its Fourier transform is $O((1+|\xi|)^{-1})$. Smooth cutoffs converge in the logarithmically weighted Fourier norm, so W231 extends to this profile. Below $\pi$ its Frullani singularity at the jump is logarithmic and its displayed $B$ tail is integrable in the physical form. The complex case follows by separate real and imaginary parts. These facts justify the identity, not a uniform derivative allowance. Since $x^{7/2}\le\pi^{-5/2}x^6$ for $x\ge\pi$, W247 yields
$$
\mathcal D_\pi(F)\ge-CN_\pi(F)^2.
\tag{W248}
$$
The logarithm itself is not bounded above in this norm; only its required signed lower form is used.

### Keep the entire theta logarithmic charge on the same physical feature

For the original physical feature $\mathscr F$ of W238 define finite modal sums
$$
\mathscr T_J\mathscr F(x)=\sum_{\ell\le J}\ell^4\mathscr F(\ell^2x),\qquad
\mathscr V_J\mathscr F(x)=\sum_{\ell\le J}(\log\ell)\ell^4\mathscr F(\ell^2x).
$$
Let $\Phi_J$ be the corresponding finite theta source. Scalar dilation gives $\mathscr T_JL=L\mathscr T_J-2\mathscr V_J$. The complete direct feature is $B\mathscr T_J\mathscr F$, whereas multiplying the ORIGINAL source by $a$ gives $B\mathscr T_JL\mathscr F/2$. W230 with this order retained gives the exact identity
$$
Q_{D_{\Phi_J}}(\mu)
=\mathcal D_\pi(\mathscr T_J\mathscr F)
-\frac4{\sqrt\pi}\Re\int_\pi^\infty x^{7/2}
\overline{B\mathscr T_J\mathscr F(x)}\,
 B\mathscr V_J\mathscr F(x)\,dx.
\tag{W249}
$$
The negative sign and factor two in the logarithmic charge are retained. This is the physical form of the arithmetic term in W190, not a source replacement or an estimate of $a\mu$ separately.

The already owned W238 dilation gives, uniformly in $J$,
$$
N_\pi(\mathscr T_J\mathscr F)+N_\pi(\mathscr V_J\mathscr F)
+N_\pi(B\mathscr T_J\mathscr F)+N_\pi(B\mathscr V_J\mathscr F)
\le C N_\pi(\mathscr F).
\tag{W250}
$$
Both feature series converge in this norm, since $\sum\ell^{-3}$ and $\sum(\log\ell)\ell^{-3}$ converge. W248 applies to each finite physical push-forward. Cauchy--Schwarz with $x^{7/2}\le\pi^{-5/2}x^6$ bounds the entire charge in W249 by $C N_\pi(\mathscr F)^2$. Hence $Q_{D_{\Phi_J}}(\mu)\ge-CN_\pi(\mathscr F)^2$, with a constant independent of $J$.

For the original compact finite physical source, normal absolute theta convergence on direct arguments $a+r\ge A$ and their Gaussian decay pass this finite-cutoff direct form to the complete actual one. Position multipliers are bounded on each original compact source; these bounds justify the limit only and do not occur in the final norm inequality. There is no assertion of finite total variation for an infinite unnormalized modal push-forward. Thus
$$
Q_{D_\Phi}(\mu)\ge-CN_\pi(\mathscr F)^2.
\tag{W251}
$$
Reuse W242's exact original Gaussian identity $N_\pi(\mathscr F)^2=\pi^3Q_{6,A}(\sigma)/(4A)$. No inverse multiplier, small $EN$ condition or first-mode metric return is used. This proves the first half of W246. W237's absolute bound for the complete ACTUAL reflection proves its second half on exactly the same source.

### Consume the lower bound on every sample of the cofinal schedule

If $\sigma$ has $N\ge1$ distinct active sites after merging equal sites, with arbitrary complex coefficients, the already owned W243 moment bound gives
$$
Q_{\mathcal D_A^g}(\sigma),\ Q_{\mathcal K_A^g}(\sigma)
\ge-\frac CA(1+e^{-2A}N)^6Q_H(\sigma).
\tag{W252}
$$
For $n_A=\lceil e^{2A}A^{1/12}\rceil$ this implies, uniformly over ALL these sources with $1\le N\le n_A$ and $A\ge A_*$,
$$
Q_{\mathcal D_A^g}(\sigma),\ Q_{\mathcal K_A^g}(\sigma)
\ge-CA^{-1/2}Q_H(\sigma).
\tag{W253}
$$
The point locations can have arbitrary width and no positive minimum separation. The zero source gives zero. The bound is on the complete actual odd form, including the direct source, every theta logarithmic charge and the reflected exterior; the count is the sufficient cofinal schedule of W156, not a fixed fraction of $e^{2A}$.

W253 gives a negative allowance tending to zero in the original Gaussian Hardy metric, not positive semidefiniteness. Negative values remain allowed, with magnitude at most $CA^{-1/2}Q_H(\sigma)$. The W156 implication requires actual positivity on its cofinal sample family; W253 does not satisfy that premise, exclude off-line zeros or bound the normalized margin of their transported witnesses. W228's exact positive range remains unchanged. A same-source positive margin or another argument eliminating the permitted negative directions is still required. No actual negative complete-theta witness, finite effective RH test, numerical constant/start, Lean/kernel or CI/merge certification, exhaustive bibliography or priority is supplied.

## Actual negative witnesses retain a fixed margin after scaling the Gaussian form by A

The negative lower allowances W246--W253 must be compared with the margin of actual witnesses in the SAME metric. Conditional on a right-half-strip zero, there are fixed $c,C,K,A_*>0$ such that every $A\ge A_*$ and every $w>0$ admit a real finite original Gaussian source $\sigma_{A,w}$ with
$$
\begin{gathered}
\operatorname{supp}\sigma_{A,w}\subset[A,A+w),\qquad
\#\operatorname{supp}\sigma_{A,w}\le\lceil Ce^{2A}\rceil,\\
Q_H(\sigma_{A,w})=1,\qquad
Q_{6,A}(\sigma_{A,w})\le K,\qquad
Q_{\mathcal K_A^g}(\sigma_{A,w})\le-\frac cA.
\end{gathered}
\tag{W254}
$$
The constants can depend on the conditional actual negative seed, but not on $A$ or $w$. Support and site count are recorded in the physical $a$ coordinate. Equal sites are merged and zero coefficients removed. The kernel is the complete actual odd kernel, not the first-mode model; $Q_H$ and $Q_{6,A}$ are the original Gaussian quantities of W237--W253. No unconditional negative seed, numerical margin or stable coefficient bound is supplied.

Reuse the actual negative seed W40/W102, the complete physical direct/modal/reflected identities W239--W251, the forward logarithm bound W234, the published approximation already transported in W235--W236, and the exact original Gaussian map W242. The added interface controls the complete actual form and both source norms through that approximation. The classical approximation and the first-mode witness W229 are not reproved. This is paper mathematics without Lean certification, exhaustive bibliography or a literature-priority claim.

### The complete actual physical form is continuous in the owned approximation domain

Use the same $X$ as W234,
$\|F\|_X=\|(1+x)^8F\|_2+\|(1+x)^8F'\|_2$ on $(0,\infty)$.
Retain $B=1-3I/(2x)$, the physical dilation sum $\mathscr T$ and the forward logarithm $L$. Define the direct form on this domain by
$$
\mathfrak D_\Phi(F)=\frac2{\sqrt\pi}\int_\pi^\infty x^{7/2}
\left[\log(x/\pi)|B\mathscr TF|^2
+\Re\bigl(\overline{B\mathscr TF}\,B\mathscr TLF\bigr)\right]dx.
$$
Its logarithm remains in the source order $\mathscr TL$; equivalently W249 retains the full $-2\mathscr V$ charge after commuting it. W234 bounds $LF$ in weighted norm $3$ by $C\|F\|_X$. W238 and W250 bound $B\mathscr TF$ and $B\mathscr TLF$ in the cubic physical norm. The weights $x^{7/2}$ and $x^{7/2}\log(x/\pi)$ are bounded by $C(1+x)^6$ on this half-line. Thus the direct pairing is bounded on $X$.

Define $\mathfrak R_\Phi(F)$ by the bounded folded model on $\mathscr TF$ and the exact paired integrals W240. Their absolute convergence and sesquilinear norm bounds W239--W241 apply in the same cubic norm. In particular the complete reflection, including its small-argument exterior, is continuous on $X$. With $\mathfrak E=\mathfrak D_\Phi-\mathfrak R_\Phi$,
$$
|\mathfrak E(F)-\mathfrak E(G)|
\le C(\|F\|_X+\|G\|_X)\|F-G\|_X.
\tag{W255}
$$
For every compact finite physical source $\mu$, this form agrees with $Q_{L_0}(\mu)$ on its physical feature
$F(x)=\int e^{9a/2}e^{-e^{2a}x}d\mu(a)$, by the owned finite-modal identities and their justified limits. Each operation in the displayed definition uses only $F$ on $[\pi,\infty)$: forward shifts, right integrals, dilations by $\ell^2\ge1$ and the paired arguments in W240 never ask for a smaller physical coordinate. No infinite unnormalized modal measure or independent sign assignment is introduced.

### Reuse approximation on one fixed actual negative feature

If a nontrivial zeta zero lies in the right half-strip, take W102's fixed real actual seed $\mu_0$ on $(1,2)$. Its smooth exponentially decaying physical feature $F_0$ has $\mathfrak E(F_0)<0$. First multiply $F_0$ by a smooth cutoff that is zero near $0$ and one for $x\ge\pi$. This does not alter $\mathfrak E$, since only the right-hand physical tail is used. Then truncate at infinity. Exponential decay makes this second cutoff converge in $X$. By W255 one fixed real $f\in C_c^\infty(0,\infty)$, supported in $[r,M]$ with $0<r<M$, satisfies
$$
\mathfrak E(f)<-2\delta\quad\text{for some fixed }\delta>0,
\qquad \|f\|_{L^2(\pi,\infty)}>0.
\tag{W256}
$$
This argument does not assert that an arbitrary nonzero trace at $0$ can be approximated in the whole $H^1$ norm by functions vanishing there. The lower cutoff is legitimate because the physical form does not observe that interval.

Apply W235 directly to this $f$ with the real parameter $P=e^{2A}$. Its already established derivative estimate gives $\|f_P-f\|_X=O_f(P^{-1})$ and degree $n_P\le PM$. Use W236's deconflation with $h>0$ so small that
$\|f_{P,h}-f_P\|_X\le P^{-1}$ and $n_Ph<P(e^{2w}-1)$. Both requirements can be met for every $w>0$. The resulting physical feature is a real sum of at most $PM+1$ distinct exponentials with rates $P+jh$, hence a real physical source in $[A,A+w)$.

For all sufficiently large $P$, W255--W256 give $\mathfrak E(f_{P,h})\le-\delta$. At the same common start, its $L^2(\pi,\infty)$ norm is bounded above and away from zero, and its cubic physical norm is bounded above. These constants depend only on $f$. The choice $\|f_{P,h}-f_P\|_X\le P^{-1}$ makes the bounds independent of $w$; the coefficients and required gap may depend on it. This applies the existing approximation rather than repeating its proof.

### Return both norms exactly to the original Gaussian source

Let $\mu_{A,w}$ be that physical source and put $d\mu_{A,w}=w_A^g\,d\sigma_{A,w}^{\rm raw}$. Its original physical feature is $F=f_{P,h}$. W242 gives, with $C_A^2=4\pi P/A$,
$$
\begin{aligned}
F_{\sigma^{\rm raw}}(t)&=\frac{4\pi^2}{C_A}F(\pi+t/P),\\
Q_H(\sigma^{\rm raw})&=4\pi^3 A\|F\|_{L^2(\pi,\infty)}^2,\\
Q_{6,A}(\sigma^{\rm raw})&=\frac{4A}{\pi^3}\|x^3F\|_{L^2(\pi,\infty)}^2,\\
Q_{\mathcal K_A^g}(\sigma^{\rm raw})&=\mathfrak E(F)\le-\delta.
\end{aligned}
\tag{W257}
$$
The physical numerator stays negative by a fixed amount, while both original Gaussian norms have size at most a fixed constant times $A$ and $Q_H/A$ is bounded away from zero. Divide the source by $\sqrt{Q_H(\sigma^{\rm raw})}$. This proves W254 with fixed $c,K$ and count constant $C=M+1$, after increasing the common start and taking $K\ge1$. There is no small-$EN$ inverse-multiplier return or coefficient-mass allowance. Very small $h$ and very large physical coefficients remain permitted.

### The current negative budget is now measured against an actual witness scale

Fix $w>0$, let $A_j\to\infty$ and let positive integers $n_j$ satisfy $n_je^{-2A_j}\to\infty$. The following would suffice for RH: for EVERY fixed $K\ge1$, there are $\eta_j(K)\ge0$ with $\eta_j(K)\to0$ such that, for all sufficiently large $j$, all real finite original Gaussian sources with
$\operatorname{supp}\sigma\subset[A_j,A_j+w)$, at most $n_j$ active sites, $Q_H(\sigma)=1$ and $Q_{6,A_j}(\sigma)\le K$ obey
$$
A_jQ_{\mathcal K_{A_j}^g}(\sigma)\ge-\eta_j(K).
\tag{W258}
$$
Indeed, if a nontrivial zeta zero lies in the right half-strip, choose the ONE fixed $K$ and $c,C$ of W254. Its sources eventually fit $n_j$, and satisfy the opposite bound $A_jQ_{\mathcal K_{A_j}^g}\le-c$, contradicting $\eta_j(K)\to0$. Neither uniformity in $K$ nor a numerical value of the conditional seed constants is needed. This is a sufficient estimate, not a necessary requirement for other RH methods; W258 itself remains unproved.

W246 already gives on precisely this normalized fixed-budget class
$$
A_jQ_{\mathcal K_{A_j}^g}(\sigma)\ge-CK.
\tag{W259}
$$
It pays a fixed negative constant after scaling, not a quantity tending to zero. That allowance does not exclude W254's fixed negative margin. Consequently W253's unscaled $o(1)$ bound is not a sign conclusion. The next missing estimate in this route is a joint complete-source payment that removes this fixed scaled deficit for each fixed moment budget, or another argument eliminating the permitted negative directions. Improving the count without paying that deficit does not supply W258.

The actual kernel, complete theta modes and reflected exterior remain unchanged throughout. W254 is conditional and supplies no actual negative complete-theta example. W228's exact positive range and W246--W253's unconditional lower bounds remain valid in their stated scopes. No stable finite-precision witness, numerical constants/start, Lean/kernel or CI/merge certification, exhaustive bibliography or priority is supplied.

## A small original moment excess gives actual positivity without a point-count cap

There are fixed $\delta_0,C,A_*>0$ such that every $A\ge A_*$ and every compact finite complex original Gaussian source on $a\ge A$ with $Q_H(\sigma)>0$ and
$\varepsilon=Q_{6,A}(\sigma)/Q_H(\sigma)-1\le\delta_0$ satisfy
$$
Q_{\mathcal K_A^g}(\sigma)
\ge\frac1A\left[\frac18\log\frac1\varepsilon-C\right]Q_H(\sigma).
\tag{W260}
$$
Here $\varepsilon>0$ automatically. There is no count, sign, width or internal-gap cap. All theta modes, the arithmetic logarithmic charge and the complete actual reflection remain present. This supplies a positive sector of the intrinsic moment budgets in W258; it does not supply W258 for every fixed budget, RH or strict Robin for every integer $n>5040$.

Reuse W230/W234's forward Frullani logarithm, W238's right-integral/dilation calculation, W241's full actual reflection bound, W249's exact modal source order and W257's original Gaussian return. The additional application makes concentration near the physical endpoint pay the entire direct logarithm and both actual debits. No standalone Hardy, logarithmic-uncertainty or generic criterion is added. This is paper mathematics without Lean certification or a literature-priority claim.

### Keep the excess and every modal feature on the same source

Let $F$ be the original physical feature in W238, and use norms on $[\pi,\infty)$. W257 gives exactly
$$
\begin{aligned}
D(F)^2&:=\int_\pi^\infty(x^6-\pi^6)|F(x)|^2dx
=\pi^6\varepsilon\|F\|_2^2,\\
N_\pi(F)^2&=\pi^6(1+\varepsilon)\|F\|_2^2,\qquad
Q_H(\sigma)=4\pi^3 A\|F\|_2^2.
\end{aligned}
\tag{W261}
$$
The strictly positive weight off the single endpoint proves $\varepsilon>0$ for $Q_H>0$. Initially retain a finite modal cutoff $J\ge1$. Put
$U=\mathscr T_JF$, $V=\mathscr V_JF$, $G=BU$, $W(x)=x^{7/2}$, and write $\|h\|_W^2=\int_\pi^\infty W|h|^2$.

For $v\ge1$, changing variables gives
$D(F(v\cdot))\le v^{-7/2}D(F)$: on the changed tail,
$y^6-v^6\pi^6\le y^6-\pi^6$. Thus the W238 Minkowski calculation also gives $D(Bh)\le(8/5)D(h)$ and $D(U)\le C D(F)$, uniformly in $J$. For every higher mode, its input lies above $4\pi$, where $y^6\le C(y^6-\pi^6)$. W238 therefore gives
$N_\pi(U-F)+N_\pi(V)\le C D(F)$, by summing $\ell^{-3}$ and $(\log\ell)\ell^{-3}$.

The right-integral part of $G-F$ is small in the required weight as well. Apply integration by parts to $h=IF$ with
$R(x)=\int_\pi^x t^{3/2}dt\le(x-\pi)x^{3/2}$, followed by Cauchy--Schwarz. The endpoint term vanishes at $\pi$ because $R(\pi)=0$, and at infinity by exponential decay. It gives
$\|x^{3/4}IF\|_2\le2\|(x-\pi)x^{3/4}F\|_2\le C D(F)$.
The last comparison uses $(x-\pi)^2x^{3/2}\le C(x^6-\pi^6)$. Together with W238 on $B(U-F)$ this proves $\|G-F\|_W\le C D(F)$ and $D(G)\le C D(F)$.

Consequently, for one fixed sufficiently small $0<\delta_0\le1$, all $0<\varepsilon\le\delta_0$ satisfy, uniformly in $J$,
$$
\begin{aligned}
\tfrac14\pi^{7/2}\|F\|_2^2\le S&:=\|G\|_W^2\le C\|F\|_2^2,\\
0<r&:=\frac{\int_\pi^\infty(x-\pi)W(x)|G(x)|^2dx}{S}
\le C\varepsilon.
\end{aligned}
\tag{W262}
$$
For the second bound use $(x-\pi)x^{7/2}\le C(x^6-\pi^6)$ and the just proved excess estimate on $G$. Its numerator is positive because $S>0$ and a nonzero $L^2$ feature cannot be supported at a single endpoint. All constants are independent of source count, coefficients and the modal cutoff.

### Concentration pays the forward logarithm before any mode is discarded

For $s>0$ let
$\mathscr C(s)=\int_\pi^\infty W(x)\overline{G(x)}G(x+s)dx$.
Increasing $W$, Cauchy--Schwarz and the definition of $r$ give
$$
|\mathscr C(s)|\le S\min(1,\sqrt{r/s}),\qquad
\Re\langle G,LG\rangle_W
\ge S[-\gamma-\log r-2]
\ge S\left[\log\frac1\varepsilon-C\right].
\tag{W263}
$$
Indeed $\|G(\cdot+s)\|_W^2\le\int_{\pi+s}^\infty W|G|^2\le S\min(1,r/s)$. Insert this correlation allowance directly in the owned forward Frullani formula. Its scalar integral is
$\int_0^\infty(e^{-s}-\mathbf1_{s\le r})ds/s=-\gamma-\log r$, and the remaining tail costs
$\int_r^\infty\sqrt{r/s}\,ds/s=2$.
For each finite cutoff, the actual $G$ is smooth with exponential decay, so the pairing has the required cancellation at zero and convergence at infinity. This consumes the classical logarithm formula inside the actual-source estimate, rather than asserting positivity of an independent model.

The original source order still requires $BLU$, not $LBU$. The exact commutator is
$$
BLU=LBU+\mathscr C_BU,\qquad
(\mathscr C_BU)(x)=\frac3{2x}\int_x^\infty\log(y/x)U(y)dy,
\qquad N_\pi(\mathscr C_BU)\le\frac6{25}N_\pi(U).
\tag{W264}
$$
To obtain its sign, the forward formula gives
$[x^{-1},L]h=-x^{-1}\int_x^\infty h(y)dy/y$ and $I$ commutes with $L$. Substitute $h=IU$ and interchange the two right integrals. For the norm, write $\mathscr C_BU=(3/2)\int_1^\infty(\log v)U(vx)dv$ and reuse W238's dilation cost; $(3/2)\int_1^\infty(\log v)v^{-7/2}dv=6/25$. Only this absolute bound is used, not a positive-semidefinite claim about the commutator.

### Pay the complete arithmetic charge and reflected exterior in the original metric

With the preceding notation W249 is exactly
$$
Q_{D_{\Phi_J}}(\mu)=\frac2{\sqrt\pi}
\left[\int_\pi^\infty W\log(x/\pi)|G|^2
+\Re\langle G,LG\rangle_W
+\Re\langle G,\mathscr C_BU\rangle_W
-2\Re\langle G,BV\rangle_W\right].
$$
The first term is nonnegative. W238/W250/W264 bound the commutator debit by $C N_\pi(F)^2$ and the entire log-mode debit by $C N_\pi(F)D(F)$, since $x^{7/2}\le\pi^{-5/2}x^6$ on this half-line. W261 makes both at most $C\|F\|_2^2$ when $\varepsilon\le\delta_0\le1$. In W263 use the lower bound for $S$ only on the nonnegative factor $\log(1/\varepsilon)$; use its upper bound on the constant negative allowance. It follows that
$$
Q_{D_{\Phi_J}}(\mu)
\ge\frac{\pi^3}{2}\log\frac1\varepsilon\,\|F\|_2^2-C\|F\|_2^2.
$$
The constants are uniform in $J$. Pass to the complete actual direct form using precisely W251's compact-source theta convergence. W241 bounds the complete actual reflection, including its exterior and all paired corrections, by $C N_\pi(F)^2\le C\|F\|_2^2$. Thus the full same-source physical form satisfies
$$
\mathfrak E(F)\ge\frac{\pi^3}{2}\log\frac1\varepsilon\,\|F\|_2^2-C\|F\|_2^2.
\tag{W265}
$$
Divide by W261's exact $Q_H=4\pi^3A\|F\|_2^2$ and enlarge the fixed constant. This proves W260 for the original Gaussian source. There is no inverse-multiplier return, point-count allowance, separately optimized response or replacement by the folded first mode.

Choose a fixed $0<\delta_*\le\delta_0$ small enough that
$(1/8)\log(1/\delta_*)-C\ge1/8$. Then
$$
Q_{6,A}(\sigma)\le(1+\delta_*)Q_H(\sigma)
\quad\Longrightarrow\quad
Q_{\mathcal K_A^g}(\sigma)\ge\frac1{8A}Q_H(\sigma)>0
\quad(Q_H>0,\ A\ge A_*).
\tag{W266}
$$
This intrinsic condition imposes no finite bound on the number of active sites or local sign changes. For example, by W182's one-site moments a Gaussian atom at $a=A$ has $Q_{6,A}/Q_H-1=O(e^{-2A})$. Fix a sufficiently high $A$ and a compact window of positive width. For each arbitrarily large finite site count, append distinct atoms with alternating nonzero real coefficients sufficiently small that the strict moment condition persists by continuity of the two quadratic norms. The active count and local sign degree are unbounded at this fixed window and start. This illustrates that the intrinsic hypothesis is not the old point-count or separator cap; the theorem itself covers every source satisfying that hypothesis, including its cancellations.

Conversely, any negative actual source at the common start must have $Q_{6,A}/Q_H>1+\delta_*$. In particular W254's conditional witnesses from a right-half-strip zero cannot lie in this small-excess sector. W258 still requires an estimate for EVERY fixed moment budget, including larger ratios; W260--W266 do not control those ratios or eliminate the conditional witnesses. No explicit numerical threshold/start, stable finite-precision decision procedure, Lean/kernel or CI/merge certification, exhaustive bibliography or literature priority is supplied.

## Short physical intervals admit complete theta positivity at arbitrarily large moment ratios

Let $\mathfrak E$ be the complete physical form defined at W255, including the full theta source, arithmetic logarithmic charge and actual reflected exterior. There is a fixed $C>0$ such that, for every $R\ge\pi$, $0<d\le1$ and complex $f\in C_c^\infty((R,R+d))$,
$$
\mathfrak E(f)\ge
\left[\frac2{\sqrt\pi}\log\frac1d-C\right]S(f),
\qquad S(f):=\|\mathscr Tf\|_{L^2([\pi,\infty),x^{7/2}dx)}^2.
\tag{W267}
$$
All constants are independent of $R,d$ and $f$. In particular one fixed sufficiently small width gives positivity at every physical location, not just near $\pi$. The original Gaussian source consumer below has moment ratios tending to values of order $(R/\pi)^6$, unbounded as $R$ grows. This does not prove positivity for every source with a given large moment budget, or pay coupling between arbitrary separate physical intervals. W258 remains unproved.

Reuse the exact physical extension W255, homogeneous Gamma multiplier W231, cutoff W247, full source order W249, complete paired reflection W240--W241, original Gaussian map W257 and approximation W235--W236. The ordinary compact-logarithmic-test small-window floor in [the localization note](frankliebseiringer2006hardy.md#reuse-the-stronger-small-window-spectral-floor) is a different support condition; it is not reproved here. The estimate concerns the physical Laplace feature before all theta dilations. Classical Fourier mass, harmonic-sum and right-integral estimates are consumed in this application, with no separate generic theorem or literature-priority claim. The argument is paper mathematics without Lean certification.

### Retain all disjoint dilation intervals and their exact harmonic weights

Put $M=\|f\|_2^2$, $W=x^{7/2}$, $L=\lfloor\sqrt{(R+d)/\pi}\rfloor$ and $L_0=\lfloor\sqrt{R/\pi}\rfloor\ge1$. On $[\pi,\infty)$ write
$u_\ell(x)=\ell^4 f(\ell^2x)$, $U=\mathscr Tf=\sum_{\ell\le L}u_\ell$ and $V=\mathscr Vf=\sum_{\ell\le L}(\log\ell)u_\ell$.
The intervals $(R/\ell^2,(R+d)/\ell^2)$ are pairwise disjoint for these indices. Indeed $d\ell^2<R(2\ell+1)$ follows from $d\le1$, $R\ge\pi$ and $\ell^2\le(R+d)/\pi$. Truncation at $\pi$ preserves disjointness. Changing variables gives
$$
\begin{aligned}
S_\ell&:=\|u_\ell\|_W^2
=\frac1\ell\int_{\max(R,\pi\ell^2)}^{R+d}y^{7/2}|f(y)|^2dy,\qquad S=\sum_{\ell\le L}S_\ell,\\
cR^{7/2}\log(2+R)M&\le S\le CR^{7/2}\log(2+R)M,\\
2\Re\langle U,V\rangle_W
&=2\sum_{\ell\le L}(\log\ell)S_\ell\le(\log L+C)S.
\end{aligned}
\tag{W268}
$$
For $\ell\le L_0$, the integral is the whole common quantity $S_f=\int_R^{R+d}y^{7/2}|f|^2$. Since $d<\pi$, at most the last mode is partial: $L-L_0\le1$. Thus $S\ge H_{L_0}S_f$ and $S\le H_LS_f$. The harmonic estimates $H_n=\log n+O(1)$ and $\sum_{\ell\le n}(\log\ell)/\ell=\tfrac12\log^2n+O(1)$ prove all displayed comparisons, including the partial last mode. These weights belong to the same $f$; no separate maximizing sequence is substituted.

### The Mellin localization gain pays the whole arithmetic logarithmic loss

Extend $U$ by zero below $\pi$, writing $U_0$. Put $g(u)=e^{9u/4}U_0(e^u)$, so $\|g\|_2^2=S$. Its support has logarithmic measure $m\le L\log(1+d/R)\le Ld/R$. With the unitary Fourier convention of W231, Cauchy--Schwarz gives $|\widehat g(\xi)|^2\le mS/(2\pi)$. Consequently
$$
\int_{\mathbb R}|\widehat g(\xi)|^2\log|\xi|\,d\xi
\ge[\log(\pi/m)-1]S
\ge\left[\log\frac{R}{Ld}-C\right]S.
\tag{W269}
$$
For the first inequality, use the probability measure $|\widehat g|^2d\xi/S$ and the bound
$\Pr\{|\xi|< (\pi/m)e^{-t}\}\le e^{-t}$; integrate its negative logarithmic part. No shape, connected-support or sign assumption on $g$ is made. If $f=0$ every estimate is trivial; otherwise $m,S>0$.

The multiplier in W231 is at least $\log|\xi|-C$: it has the owned digamma asymptotic at infinity, and its difference from $\log|\xi|$ is bounded below on the remaining real line. W231 therefore bounds $\mathcal D_0(U_0)$ below by $(2/\sqrt\pi)[\log(R/(Ld))-C]S$. The zero extension has a possible single jump at $\pi$, is smooth elsewhere in its finite compact support, and has Fourier decay $O((1+|\xi|)^{-1})$ after the Mellin change. It lies in the logarithmic form domain by the same argument used at W247; no derivative-norm estimate is claimed.

W247's cutoff correction is bounded by $CS$ in this weaker weight too: $y^{-7/4}$ and $k_\pi(y)y^{-7/4}$ are square integrable. The kernel has only a logarithmic singularity at $\pi$ and at most logarithmic growth at infinity. Hence
$\mathcal D_\pi(U)\ge(2/\sqrt\pi)[\log(R/(Ld))-C]S$.

The $B$ factors in W249's arithmetic charge must still be retained. Since $|If(y)|\le\sqrt{dM}\,\mathbf1_{y<R+d}$,
$$
\begin{aligned}
\|(B-I)U\|_W&\le C\sqrt d\,R^{3/2}\sqrt M,\\
\|(B-I)V\|_W&\le C\sqrt d\,R^{3/2}\log(2+R)\sqrt M,\\
|\Re\langle BU,BV\rangle_W-\Re\langle U,V\rangle_W|&\le CS.
\end{aligned}
\tag{W270}
$$
For the first two bounds, $Iu_\ell(x)=\ell^2If(\ell^2x)$ and $\sum_{\ell\le\sqrt{(R+d)/x}}\ell^2\le C(R/x)^{3/2}$. Divide by $x$ and integrate against $x^{7/2}$ for $\pi\le x\le R+d$; $\int_\pi^{R+d}x^{-3/2}dx$ is uniformly bounded. Add the factor $\log(2+R)$ for $V$. For the third use Cauchy--Schwarz, $\|V\|_W\le(\log L)\sqrt S$, and W268. The resulting relative factors are bounded by constants times $\sqrt d R^{-1/4}\sqrt{\log(2+R)}+dR^{-1/2}$, uniformly on the stated range.

Substitute W268--W270 in the exact full direct identity W249. It yields
$$
\mathfrak D_\Phi(f)\ge
\frac2{\sqrt\pi}\left[\log\frac{R}{L^2d}-C\right]S
\ge\left[\frac2{\sqrt\pi}\log\frac1d-C\right]S.
\tag{W271}
$$
Here $L^2\le(R+d)/\pi$ and $R\ge\pi$, $d\le1$. The exact coefficient of both the Fourier gain and the harmonic logarithmic loss matters: estimating the log-mode charge by its largest mode separately would lose an uncancelled $\log R$. No theta mode in the direct source is dropped.

### The complete reflected exterior is uniformly bounded in this same packet metric

For the folded model on $U$, W232 and the owned right Hardy inequality give
$|\mathscr R_\phi(U,U)|\le C(\|U\|_2^2+\|IU\|_2^2)\le CS$.
For the exact remaining pair sum W240 put $Q=(R+d)/\pi$, $q=\ell k$, $H_{\ell k}=\tfrac12\log(k/\ell)$ and $Hf=(3/2)If/x$, so $Bf=f-Hf$. The bound
$|Hf(x)|\le C\sqrt{dM}/x$ holds for $\pi\le x<R+d$, and $Hf=0$ above this range. Both pair arguments must be at most $R+d$, so only $q\le Q$ contribute. This includes indices $k>L$; the direct-mode cutoff cannot be used to discard that exterior contribution.

Expand each pair into its $f$--$f$, $f$--$Hf$ and $Hf$--$Hf$ parts, keeping their actual paired arguments $x=\pi s^2$, $y=\pi(q/s)^2$ and $xy=\pi^2q^2$.

For the first part, both arguments in $(R,R+d)$ force $q\in[R/\pi,(R+d)/\pi]$, an interval of length less than one. Thus at most one integer $q$ occurs. Cauchy--Schwarz in the invariant measure $dx/x=2ds/s$ bounds its integral by $CM/R$. There are at most $\sqrt q$ divisor pairs and $\sum_{\ell k=q,\ell<k}H_{\ell k}\le C\sqrt q\log(2+q)$. The total contribution is therefore at most $CR^{7/2}\log(2+R)M\le CS$.

For either mixed part, $xy=\pi^2q^2$ and $\int|f|\le\sqrt{dM}$ give a bound $CdM q^2H_{\ell k}$ after the coefficient in W240 is included. For the two-tail part, integration over $\ell<s<k$ gives at most $CdM q^2H_{\ell k}^2$. The elementary hyperbola estimate
$\sum_{\ell<k,\ell k\le Q}(\ell k)^2[1+\log(k/\ell)]^2\le CQ^3\log^3(2+Q)$
follows by summing $k^2$ first and then $\sum_{\ell\le\sqrt Q}1/\ell$. Both remaining totals are at most $CdMR^3\log^3(2+R)\le CS$, since $d\le1$ and $R^{-1/2}\log^2(2+R)$ is bounded for $R\ge\pi$. Consequently
$$
|\mathfrak R_\Phi(f)|\le CS.
\tag{W272}
$$
This estimates the complete actual reflection defined at W255, including every paired correction and the small-argument exterior. Compact support makes the effective pair sum finite; no unnormalized infinite physical measure or first-mode substitution is used. W271--W272 prove W267.

### Transport this positive family to actual local Gaussian sources

Choose once a sufficiently small $d_*>0$, $d_*\le1$, so that W267's bracket is at least one. By W268 there is a fixed $c>0$ such that
$$
\mathfrak E(f)\ge S(f)\ge cR^{7/2}\log(2+R)\|f\|_2^2>0
\quad\text{for every }R\ge\pi,\quad0\ne f\in C_c^\infty((R,R+d_*)).
\tag{W273}
$$
This physical feature need not be a finite exponential source itself. To obtain actual sources, apply the already established W235--W236 to each such $f$, componentwise for complex $f$. With $P=e^{2A}$, choose the deconflation step to make the $X$ error at most $P^{-1}$ and all physical sites lie in $[A,A+w)$, for every $w>0$. The same selected error works uniformly in $w$; required coefficients and gaps may depend on $w$. There are at most $\lceil(R+d_*+1)P\rceil$ sites. W255 and the exact W257 Gaussian return give normalized actual sources with $Q_H=1$ such that, as $A\to\infty$, uniformly for these choices of $w$,
$$
\begin{aligned}
Q_{6,A}(\sigma_{A,w})&\longrightarrow
\frac{\int x^6|f(x)|^2dx}{\pi^6\|f\|_2^2}
\in\left[(R/\pi)^6,((R+d_*)/\pi)^6\right],\\
A Q_{\mathcal K_A^g}(\sigma_{A,w})&\longrightarrow
\frac{\mathfrak E(f)}{4\pi^3\|f\|_2^2}>0.
\end{aligned}
\tag{W274}
$$
Thus beyond a start depending on $f$, independent of $w$, these actual sources have $Q_{\mathcal K_A^g}\ge c_0R^{7/2}\log(2+R)/A$ with a fixed $c_0>0$. This is a whole positive approximation family with arbitrary packet shape, not merely a nonzero diagonal sample. W255 also supplies a genuine $X$ neighborhood of each packet on which the actual form stays positive.

For a nonnegative real nonzero $f$, the Poisson polynomial's nonzero coefficients are positive. If its degree is $n_P$, expanding W236 gives coefficients of sign $(-1)^j$, strictly nonzero for every $0\le j\le n_P$. At all large $P$, $PR<n_P\le P(R+d_*)$. The positive physical/Gaussian weights preserve these alternating signs. Hence these sources have more than $PR$ successive sign changes in the fixed local window. Any separator for that alternating atomic source needs at least $n_P$ roots there, counting multiplicity, including the possibility of roots at atoms. W215 therefore gives $\Xi_A\ge n_Pe^{-2w}>Re^{-2w}P$. For $R$ sufficiently large at fixed $w$, they lie outside W228's fixed reciprocal-mass cap as well as outside W266's small-moment sector. No stable coefficient or gap bound is asserted.

The full original kernels, source normalization and Hardy metric are unchanged. The packet estimate is uniform in its location, but the approximation start may depend on the chosen packet. It neither proves all sources of any large fixed moment budget positive nor pays joint interference between arbitrary packets. Sufficient cofinal arbitrary-source positivity and W258 for every fixed budget remain unproved. No numerical threshold/start, computational certificate, Lean/kernel or CI/merge certification, exhaustive bibliography or priority is supplied.

## Integer-square interval configurations admit a joint complete-source estimate

Fix any nonempty finite set $D\subset\mathbb Z_{\ge1}$. There are $R_D,C_D,c_D>0$ such that, for every $R\ge R_D$, $0<\delta\le1$ and arbitrary independent complex profiles $g_d\in C_c^\infty((R,R+\delta))$, the physical feature
$$
f(x)=\sum_{d\in D}d^4g_d(d^2x),\qquad
S=\|\mathscr Tf\|_{L^2([\pi,\infty),x^{7/2}dx)}^2
$$
satisfies
$$
\mathfrak E(f)\ge
\left[\frac2{\sqrt\pi}\log\frac1\delta-C_D\right]S,
\qquad
c_DR^{7/2}\log(2+R)\sum_d\|g_d\|_2^2
\le S\le
C_DR^{7/2}\log(2+R)\sum_d\|g_d\|_2^2.
\tag{W275}
$$
Here $\mathfrak E$ is W255's complete actual form. A sufficiently small fixed $\delta_D>0$ therefore gives a positive joint margin for all these independent profiles. Constants may depend on the fixed finite set $D$; no uniformity as $D$ grows is asserted. The physical intervals are $(R/d^2,(R+\delta)/d^2)$, whose exact integer-square relation is part of the hypothesis. This pays cross terms for this configuration, not arbitrary interval locations or all sources of a given moment budget.

Reuse W267--W274's physical support/Gamma/cutoff mechanism, the original complete modal order W249, paired reflection W240, and W255/W257's physical/source correspondence. The additional step is a matrix estimate for the actual overlapping modal profiles, rather than positivity inferred from separate intervals. Classical harmonic sums and common-divisor Gram factorizations are consumed within that estimate; no standalone GCD-matrix theorem is added. This is paper mathematics without Lean certification or a literature-priority claim.

### Keep the overlapping profiles in one exact arithmetic matrix

Increase $R_D$ so that $R_D\ge\pi(\max D)^2$. Put $L=\lfloor\sqrt{(R+\delta)/\pi}\rfloor$ and $\ell(y)=\lfloor\sqrt{y/\pi}\rfloor$. On $[\pi,\infty)$ the complete direct features are
$$
\begin{aligned}
U=\mathscr Tf&=\sum_{n\le L}n^4h_n(n^2x),&
h_n(y)&=\sum_{\substack{d\in D\\d\mid n}}g_d(y),\\
V=\mathscr Vf&=\sum_{n\le L}n^4k_n(n^2x),&
k_n(y)&=\sum_{\substack{d\in D\\d\mid n}}\log(n/d)g_d(y).
\end{aligned}
\tag{W276}
$$
Thus the original source order is retained; $V$ is not obtained by multiplying $h_n$ by $\log n$. The $n$-th intervals are disjoint by the same geometry as W268. Different $d$ within one such interval need not be orthogonal and are never separated in the estimate.

Set $H_0=J_0=0$, $H_m=\sum_{j\le m}1/j$ and $J_m=\sum_{j\le m}(\log j)/j$. For $q=\operatorname{lcm}(d,e)$ define real symmetric matrices
$$
\begin{aligned}
\mathsf M_N(d,e)&=\frac1q H_{\lfloor N/q\rfloor},\\
\mathsf A_N(d,e)&=\frac1q\left[
2J_{\lfloor N/q\rfloor}
+(2\log q-\log d-\log e)H_{\lfloor N/q\rfloor}\right].
\end{aligned}
$$
With $\mathbf g(y)=(g_d(y))_{d\in D}$, changing variables in each actual modal interval gives exactly
$$
\begin{aligned}
S&=\int_R^{R+\delta}y^{7/2}\mathbf g(y)^*\mathsf M_{\ell(y)}\mathbf g(y)dy,\\
2\Re\langle U,V\rangle_W
&=\int_R^{R+\delta}y^{7/2}\mathbf g(y)^*\mathsf A_{\ell(y)}\mathbf g(y)dy,
\qquad W=x^{7/2}.
\end{aligned}
\tag{W277}
$$
Using $\ell(y)$ handles the partial last mode without changing the profiles or their common realization.

### Common prime-power features pay the matrix logarithmic loss

Use the classical matrices
$G(d,e)=1/\operatorname{lcm}(d,e)$ and
$K(d,e)=\log\gcd(d,e)/\operatorname{lcm}(d,e)$.
The common-divisor factorization
$G(d,e)=\sum_{r\mid d,e}\varphi(r)/(de)$ gives positive definiteness on every finite set of distinct positive integers. This is the usual GCD Gram after positive diagonal scaling. In particular its smallest eigenvalue is positive for this fixed $D$. Also
$K=\sum_{p^a\mid\operatorname{lcm}(D)}(\log p)P_{p^a}GP_{p^a}\succeq0$,
where $P_{p^a}$ is the diagonal indicator of $p^a\mid d$. This consumes $\log\gcd(d,e)=\sum_{p^a\mid d,e}\log p$ on the same finite indices; it is valid for arbitrary complex vectors.

The classical harmonic expansions, with errors uniform in this fixed finite matrix, give in operator norm
$$
\begin{aligned}
\mathsf M_N&=(\log N)G+O_D(1),\\
\mathsf A_N-(\log N)\mathsf M_N
&=-(\log N)(\gamma G+K)+O_D(1).
\end{aligned}
$$
For the second line use $H_m=\log m+\gamma+O(1/m)$ and
$J_m=\tfrac12\log^2m+c_1+O(\log(2m)/m)$. At entry $(d,e)$, $\log d+\log e-\log q=\log\gcd(d,e)$. The floor errors are $O_D((\log N)/N)$ and are bounded; $c_1$ is the common constant in that classical sum. Since $G\succ0$ and $K\succeq0$, at one $D$-dependent start,
$$
\begin{aligned}
c_D\log(2+N)I&\preceq\mathsf M_N\preceq C_D\log(2+N)I,\\
\mathsf A_N&\preceq(\log N+C_D)\mathsf M_N.
\end{aligned}
\tag{W278}
$$
No bound on the individual $g_d$ relative to their sum is assumed. Increase $R_D$ to put every $\ell(y)$ beyond this common start. W277--W278 prove W275's comparison for $S$ and give
$2\Re\langle U,V\rangle_W\le(\log L+C_D)S$.
This is the paid matrix cross term. A bound for each pure profile alone would not imply it.

### Retain the physical logarithm, cutoff and both B factors

The Mellin support of $U_0=\mathbf1_{[\pi,\infty)}U$ is contained in at most $L$ intervals of logarithmic length $\log(1+\delta/R)$. Its total measure is at most $L\delta/R$, even though all the original profiles may be independent. Apply W269's Fourier-mass inequality and W231's owned Gamma multiplier to this same $U_0$. The possible jump at $\pi$ is in the logarithmic form domain as in W247. That cutoff's two functionals are bounded in $W$ norm by the square-integrability of $y^{-7/4}$ and $k_\pi(y)y^{-7/4}$. Thus
$\mathcal D_\pi(U)\ge(2/\sqrt\pi)[\log(R/(L\delta))-C]S$.

Write $M=\sum_d\|g_d\|_2^2$. The W270 right-integral estimates now give
$\|(B-I)U\|_W\le C_D\sqrt\delta R^{3/2}\sqrt M$ and
$\|(B-I)V\|_W\le C_D\sqrt\delta R^{3/2}\log(2+R)\sqrt M$.
Indeed $|\int_z^\infty h_n|\le C_D\sqrt{\delta M}$, while the same integral for $k_n$ costs at most an extra $\log(2+n)$; sum $n^2$ up to $\sqrt{(R+\delta)/x}$ exactly as in W270. Cauchy--Schwarz and W278 also give $\|V\|_W\le C_D\log(2+R)\sqrt S$. Consequently
$|\Re\langle BU,BV\rangle_W-\Re\langle U,V\rangle_W|\le C_DS$.
The relative errors are bounded by the same $R^{-1/4}\sqrt{\log(2+R)}$ and $R^{-1/2}$ factors as in W270, with constants depending only on $D$.

The exact complete direct formula W249 therefore yields
$$
\mathfrak D_\Phi(f)
\ge\frac2{\sqrt\pi}\left[\log\frac{R}{L^2\delta}-C_D\right]S
\ge\left[\frac2{\sqrt\pi}\log\frac1\delta-C_D\right]S.
\tag{W279}
$$
Here $L^2\le(R+\delta)/\pi$. All mixed components of $V$ and the coefficient $-2$ have been retained; the leading $\log R$ is paid by the joint arithmetic matrix rather than a separate coefficient bound.

### Pay every reflected cross interval on the same source

The folded model on $U$ has absolute value at most $CS$ by W232 and the right Hardy inequality. For the exact pair sum W240 write $f_d(x)=d^4g_d(d^2x)$ and $Hf=(3/2)If/x$. There is the common bound
$|Hf(x)|\le C_D\sqrt{\delta M}/x$ for $\pi\le x<R+\delta$, and $Hf=0$ above that range. Both pair arguments are at least $\pi$; only $q=\ell k\le(R+\delta)/\pi$ can contribute. As in W272, indices $k>L$ remain in this reflected sum.

For the $f_d$--$f_e$ part, $xy=\pi^2q^2$ forces
$q\in[R/(\pi de),(R+\delta)/(\pi de)]$, an interval of length less than one. At most one integer $q$ occurs for that ordered profile pair. Its invariant-measure Cauchy bound is
$C d^4e^4\|g_d\|_2\|g_e\|_2/R$.
The factor $q^4$ in W240 cancels $d^4e^4$ at this scale. Summing divisor pairs with
$\sum_{\ell k=q,\ell<k}\tfrac12\log(k/\ell)\le C\sqrt q\log(2+q)$
and then the finitely many $d,e$ gives at most
$C_DR^{7/2}\log(2+R)M\le C_DS$.

For either $f$--$Hf$ part, $\|f\|_1\le C_D\sqrt{\delta M}$ gives after the pair coefficient a bound $C_D\delta M q^2H_{\ell k}$. The two-tail part costs $C_D\delta M q^2H_{\ell k}^2$. W272's elementary hyperbola sum bounds their totals by
$C_D\delta MR^3\log^3(2+R)\le C_DS$.
Hence, including all actual exterior corrections,
$$
|\mathfrak R_\Phi(f)|\le C_DS.
\tag{W280}
$$
Every term uses the original sum $f$ and its actual paired arguments; no independent phase, coefficient law or physical source is substituted. W279--W280 prove W275.

### The joint positive space has an actual finite-source consumer

Choose $0<\delta_D\le1$ so that W275's bracket is at least one. Then the entire direct sum of independent profile spaces above satisfies
$$
\mathfrak E(f)\ge S\ge
c_DR^{7/2}\log(2+R)\sum_d\|g_d\|_2^2>0
\quad\text{unless every }g_d=0.
\tag{W281}
$$
The physical intervals are disjoint at the chosen start, so
$\|f\|_2^2=\sum_d d^6\|g_d\|_2^2$ and
$\|x^3f\|_2^2=\sum_d d^{-6}\int_R^{R+\delta_D}y^6|g_d(y)|^2dy$.
Apply the existing W235--W236 approximation to this single $f$, with $X$ error $O_f(e^{-2A})$ chosen independently of $w$. W255 and W257 give actual original Gaussian sources on $[A,A+w)$, at most $\lceil(R+\delta_D+1)e^{2A}\rceil$ sites, normalized by $Q_H=1$, such that
$$
\begin{aligned}
Q_{6,A}(\sigma_{A,w})&\longrightarrow
\frac{\sum_d d^{-6}\int_R^{R+\delta_D}y^6|g_d(y)|^2dy}
{\pi^6\sum_d d^6\|g_d\|_2^2},\\
A Q_{\mathcal K_A^g}(\sigma_{A,w})&\longrightarrow
\frac{\mathfrak E(f)}{4\pi^3\sum_d d^6\|g_d\|_2^2}>0.
\end{aligned}
\tag{W282}
$$
For each fixed nonzero profile tuple, both limits and a positive lower margin hold beyond one start independent of $w>0$, for these selected approximants. The limiting sixth-moment ratio is at least $(R/(\pi(\max D)^2))^6$ and is unbounded as $R$ grows with $D$ fixed. The complete original kernel, Gaussian normalization and Hardy metric are unchanged. No stable coefficient or gap bound is asserted.

There is a literal prime-channel example inside this joint space. If $D$ is the divisor set of a fixed squarefree $Q$ and $g_d=\mu(d)g$, then W276 has $h_n=\mathbf1_{(n,Q)=1}g$. The corresponding cancellations are caused by the chosen source; the original kernel, logarithmic charge and reflected exterior are still complete. W281 also covers arbitrary independent complex $g_d$, not only this sieve choice. Already for $D=\{1,2\}$ and $g_1=g$, $g_2=-g$ with nonnegative $g$, it pays the genuine interaction in $f=g-16g(4\cdot)$.

For that example, the Poisson polynomial has nonnegative coefficients in its outer packet and nonpositive coefficients in its inner packet. Above the inner degree $n_{\rm in}\le P(R+\delta_D)/4$, every deconflated coefficient up to the positive outer degree $n_{\rm out}>PR$ has strict sign $(-1)^j$, with $P=e^{2A}$. There are at least $n_{\rm out}-n_{\rm in}-1>PR/2$ successive alternations at all large $P$. Roots at atoms do not evade the same local root-count argument used at W274. At fixed $w$ and large $R$ these actual sources exceed W228's reciprocal-mass cap, while their limiting moment ratio lies in $[(R/(2\pi))^6,((R+\delta_D)/(2\pi))^6]$, beyond W266. This illustrates actual cancellation, rather than positivity obtained by appending negligible atoms.

The finite set $D$, common base interval and integer-square relations are essential hypotheses of this estimate. Its constants do not justify a passage to arbitrary interval sets or an unbounded-index limit. General multi-interval coupling, W258 for EVERY fixed moment budget remain unproved. No numerical constants/start, computational certificate, Lean/kernel or CI/merge certification, exhaustive bibliography or literature priority is supplied.

## A joint prime-power estimate allows the interval index set to grow

There are universal $R_0,C,K,c>0$ with the following property. For every $R\ge R_0$, $0<\delta\le1$, every nonempty
$D\subset\{1,\ldots,\lfloor\sqrt{R/\pi}\rfloor\}$ and arbitrary independent complex $g_d\in C_c^\infty((R,R+\delta))$, put
$$
f(x)=\sum_{d\in D}d^4g_d(d^2x),\qquad
U=\mathscr Tf,\quad V=\mathscr Vf,\quad
S=\|U\|_{L^2([\pi,\infty),x^{7/2}dx)}^2.
$$
Then the COMPLETE actual form satisfies
$$
\mathfrak E(f)\ge
\left[\frac2{\sqrt\pi}\log\frac1\delta-C\log\log(3R)\right]S.
\tag{W283}
$$
Consequently $0<\delta\le c(\log(3R))^{-K}$ gives $\mathfrak E(f)\ge S>0$ unless all profiles vanish. If $(R,R+\delta)\cap\pi\mathbb Z=\varnothing$, the loss in W283 can instead be replaced by a universal constant, so one fixed sufficiently small width gives that same joint positive margin. All constants are independent of $D$; the index set can grow up to order $\sqrt R$. The integer-square geometry and common base interval remain hypotheses. This does not prove positivity for arbitrary supports, every fixed moment budget or RH.

Consume W249's complete direct source order, W240's full paired reflection, W269's support/Gamma estimate and W255/W257's actual-source transport. Classical Dirichlet hyperbola summation, von Mangoldt convolution, Mertens, Chebyshev and weighted Schur estimates are used inside the same-source argument. No standalone classical arithmetic or operator theorem is added. W283 pays an explicit $\log\log R$ loss across resonances; the entropy refinement W291 below replaces it by a universal constant for the same source class. This is paper mathematics without Lean certification or a literature-priority claim.

### Regroup the entire paired correction, including the integral tails

First let $f$ be any smooth compact physical feature supported below $M$. Put $b=Bf$. In W240 change variables $y=\pi s^2$ and group $m=\ell k$. Its paired correction is
$4\pi^4\sum_m m^4\int\overline{b(y)}b(\pi^2m^2/y)A_m(y)dy/y$,
where
$A_m(y)=\tfrac12\sum_{\ell k=m,\,\ell<\sqrt{y/\pi}<k}\log(k/\ell)$.
The classical rectangular hyperbola identity with cutoffs
$a=\sqrt{y/\pi}$ and $b_0=m/a$ gives
$A_m(y)=\tfrac12\sum_{r<a,\,s<b_0,\,rs\mid m}\Lambda(m/(rs))$.
Indeed summing $1*\Lambda=\log$ over the full rectangle and subtracting its complement leaves $\sum_{r<a,r\mid m}\log(m/r^2)$; the reciprocal divisors between the two cutoffs cancel. Endpoint equalities have measure zero in these integrals.

Reindex $m=qrs$, $y=r^2x$. Both cutoffs become $x>\pi$ and $\pi^2q^2/x>\pi$, while $m^4=q^4r^4s^4$. The sums at both arguments restore the SAME $\mathscr Tb=BU$. Hence the exact complete correction is
$$
\mathcal P(BU)=2\pi^4\sum_{q\ge2}\Lambda(q)q^4
\int_\pi^{\pi q^2}\overline{BU(x)}
 BU(\pi^2q^2/x)\frac{dx}{x}.
\tag{W284}
$$
Only $q\le M/\pi$ contribute. The reordering is finite on this compact class. Every $Bf$ tail, mixed pair, index beyond the direct cutoff and actual exterior correction from W240 remains; $B$ commutes with all scalar dilations. The remaining folded model on $U$ has absolute value at most $CS$ by W232 and right Hardy. Thus the actual reflection equals that model plus W284. No inverse theta or Gram comparison is used.

In logarithmic coordinates $u(t)=(\pi e^t)^{9/4}BU(\pi e^t)$, W284 is
$(2/\sqrt\pi)\sum\Lambda(q)q^{-1/2}\int_0^{2\log q}\overline{u(t)}u(2\log q-t)dt$.
It is a prime-power Hankel pairing. W249's charge is the corresponding Toeplitz pairing, since $V=\sum_q\Lambda(q)D_qU$, $D_qF(x)=q^4F(q^2x)$. This representation supplies no sign on its own. In particular the $B$ image, model and cutoff terms cannot be dropped: for compact $U$, $\int_\pi^\infty x^{3/2}BU(x)dx=\pi^{3/2}IU(\pi)$.

### Use the actual modal profiles without an inverse Gram loss

Return to the common interval $I=(R,R+\delta)$ and let $L=\lfloor\sqrt{(R+\delta)/\pi}\rfloor$, $N(y)=\lfloor\sqrt{y/\pi}\rfloor$. Keep W276's
$h_n(y)=\sum_{d\mid n}g_d(y)$ and
$k_n(y)=\sum_{d\mid n}\log(n/d)g_d(y)$, with $g_d=0$ off $D$.
Classical convolution gives $k_n=\sum_{q\mid n}\Lambda(q)h_{n/q}$. Define
$$
a_n(y)=\frac{y^{9/4}}{\sqrt n}h_n(y),\qquad n\le N(y),
\qquad
S=\int_I\sum_{n\le N(y)}|a_n(y)|^2\frac{dy}{y}.
\tag{W285}
$$
The last identity includes the partial last mode. The normalized divisor matrix $\mathcal C_y(n,j)=\Lambda(n/j)/\sqrt{n/j}$ for $j\mid n$ gives the exact local charge. Its classical weighted-Schur rows and columns, with weights $n^{-1/2}$, are $\log n$ and $\sum_{q\le N(y)/n}\Lambda(q)/q$. Mertens therefore gives $\|V\|_W\le(\log L+C)\sqrt S$.

Set $H_U=(3/2)IU/x$. Cauchy in the actual profiles, using $\sum_{n\le J}n^5\le CJ^6$, gives
$$
|H_U(x)|\le C\sqrt\delta R^{-1/4}x^{-5/2}\sqrt S,
\qquad \pi\le x<R+\delta.
\tag{W286}
$$
Use the truncated profiles $h_n\mathbf1_{y\ge\pi n^2}$ in this estimate, so no full-last-mode norm is substituted. It also gives $\|H_U\|_W\le C\sqrt\delta R^{-1/4}\sqrt S$. The same argument for $V$ costs only $\log L+C$. Therefore replacing $\Re\langle BU,BV\rangle_W$ by $\Re\langle U,V\rangle_W$ costs $CS$, uniformly in $D$.

The reflection replacement $\mathcal P(BU)=\mathcal P(U)+O(S)$ is also uniform. For a mixed term in W284, $xz=\pi^2q^2$ and W286 leave
$C\sqrt\delta R^{-1/4}\sqrt S\sum_{q\le(R+\delta)/\pi}\Lambda(q)/q\int|U(x)|x^{3/2}dx$.
The actual modal support has
$\int_{\operatorname{supp}U}x^{-1/2}dx\le C\delta R^{-1/2}\log(2+R)$.
Cauchy and Mertens bound this mixed term by
$C\delta R^{-1/2}\log^{3/2}(2+R)S$.
The two-tail term is at most
$C\delta R^{-1/2}S\sum_{q\le(R+\delta)/\pi}\Lambda(q)\log(2q)/q
\le C\delta R^{-1/2}\log^2(2+R)S$.
Both are $CS$. No source $g$ norm or number of intervals enters.

### Estimate the internal and reflected prime directions jointly

In $\mathcal P(U)$, two actual modal arguments force a single integer
$m=qnk$ with $\pi m\in I$. There is at most one such integer because $\delta\le1<\pi$. If none exists, $\mathcal P(U)=0$. Otherwise put
$y^*=\pi^2m^2/y$ and extend each $a_n$ by zero off its actual domain. Formula W284 becomes
$$
\mathcal P(U)=\frac2{\sqrt\pi}\int_I
\sum_{\substack{n\le N(y),\ k\le N(y^*)\\nk\mid m}}
\frac{\Lambda(m/(nk))}{\sqrt{m/(nk)}}
\overline{a_n(y)}a_k(y^*)\frac{dy}{y}.
\tag{W287}
$$
The involution preserves $dy/y$; this is a self-adjoint pairing on the SAME profile space. Variable $N(y)$ retains square resonances and the partial last interval. No closeness of the independent profile values at $y$ and $y^*$ is assumed.

For the joint nonnegative-entry operator $\mathcal C+\mathcal C^*+\mathcal H$, where $\mathcal H$ is W287's involution kernel, choose Schur weights
$w_n(y)=n^{-1/2}(1+n/a)$, $a=\sqrt{y/\pi}$, $t=n/a\le1$.
Write $\mathcal L(v)=\sum_{q\mid v}\Lambda(q)/q$ for positive integer $v$.
The classical divisor estimate $\mathcal L(v)\le C\log\log(3v)$ is used here; it follows from the usual prime Mertens bound by separating primes at $\log(3v)$.

The lower and upper local divisor rows are bounded respectively by
$[\log n+t\mathcal L(n)]/(1+t)$ and
$[\log(a/n)+C]/(1+t)$.
For the latter use $\sum_{q\le a/n}\Lambda(q)/q\le\log(a/n)+C$ and $t\psi(a/n)\le C$.
When $n\mid m$, the reflected row is at most
$[a/\sqrt m][t\log(m/n)+\mathcal L(m/n)]/(1+t)$; otherwise it vanishes.
This follows by substituting $k=m/(nq)$ and $q>a/n$ into the paired weight $w_k(y^*)$. Since both $y$ and $\pi m$ lie in $I$,
$a/\sqrt m=1+O(\delta/R)$ and $\log(m/a^2)=O(\delta/R)$.
The leading terms sum to $\log a+O(1)$: use
$\log n+\log(a/n)=\log a$ and $-t\log t\le1/e$.
The remaining divisor sums cost only $C\log\log(3R)$.

Weighted Schur, on the direct-integral space in W285 with its measure-preserving involution, therefore gives for arbitrary complex profiles
$$
2\Re\langle U,V\rangle_W+
\frac{\sqrt\pi}{2}\mathcal P(U)
\le[\log L+C\log\log(3R)]S.
\tag{W288}
$$
This is a joint estimate, not a sum of independently optimized sources. If no resonance integer exists, ordinary divisor Schur instead gives the sharper $[\log L+C]S$.

### Keep the full direct gain and return to actual sources

W269 and W247 applied to the SAME $U_0=\mathbf1_{[\pi,\infty)}U$ give
$\mathcal D_\pi(U)\ge(2/\sqrt\pi)[\log(R/(L\delta))-C]S$.
Its Mellin support measure is at most $L\delta/R$; the possible cutoff jump is in the owned logarithmic form domain. Use W249, W286's two $B$ errors, W284's full reflection and W288 together. The model and tail allowances cost $CS$, so
$$
\mathfrak E(f)\ge\frac2{\sqrt\pi}
\left[\log\frac{R}{L^2\delta}-C\log\log(3R)\right]S.
\tag{W289}
$$
Since $L^2\le(R+\delta)/\pi$, this proves W283. In the nonresonant case the logarithmic loss is $C$. A universal sufficiently large $K$ and small $c$ make the bracket at least one when $\delta\le c(\log(3R))^{-K}$. A fixed sufficiently small width works for every nonresonant $I$. The source is zero iff $S=0$, since the divisor transform is triangular and $D\subset\{1,\ldots,N(y)\}$ throughout $I$.

For EACH fixed nonzero tuple in either positive-width class established above, consume W235--W236 ONCE on its complete $f$, with the error chosen independently of $w>0$. W255/W257 give actual original Gaussian sources in $[A,A+w)$ with $Q_H=1$, at most $\lceil(M_f+1)e^{2A}\rceil$ sites, $M_f=(R+\delta)/(\min D)^2$, and
$$
Q_{6,A}\longrightarrow\frac{\|x^3f\|_2^2}{\pi^6\|f\|_2^2},
\qquad
A Q_{\mathcal K_A^g}\longrightarrow
\frac{\mathfrak E(f)}{4\pi^3\|f\|_2^2}>0.
\tag{W290}
$$
The start may depend on $R,D$ and the complete tuple, but is independent of $w$ for those selected approximants. The full original kernel, Hardy norm and Gaussian map are unchanged; no stable coefficient or gap bound is asserted.

There is a growing-interval consumer inside one FIXED moment budget. Take
$D\subset[\lceil\sqrt{R/\pi}/2\rceil,\lfloor\sqrt{R/\pi}\rfloor]$ and $R$ large. Then $\operatorname{supp}f\subset(\pi,5\pi)$, while $|D|$ may tend to infinity. On this band $U=f+D_2f$ and $D_2^2f=0$, so $f=U-D_2U$ and
$\|f\|_2^2\le\pi^{-7/2}(1+2^{-1/2})^2S$.
For either admitted positive-width class, W290 consequently supplies selected actual sources with limiting sixth-moment ratio at most $5^6$ and a universal positive lower limit for $A Q_{\mathcal K_A^g}$. Their count is at most $\lceil(5\pi+1)e^{2A}\rceil$. This pays arbitrary joint coefficients and independent shapes on unboundedly many intervals. It does not cover every source in that budget; the approximation starts are not uniform over all tuples or $R$.

The integer-square locations and common base interval remain hypotheses; W291 below supplies a fixed positive width through all resonances. No density passage from these sparse configurations to arbitrary compact features is established. W258 for EVERY fixed moment budget and unrestricted complete positivity remain unproved. No numerical constants/start, computational certificate, Lean/kernel or CI/merge certification, exhaustive bibliography or literature priority is supplied.

## Modal entropy pays the full resonance at a fixed width

There are universal $R_0,C>0$ such that for EVERY $R\ge R_0$, $0<\delta\le1$, nonempty
$D\subset\{1,\ldots,\lfloor\sqrt{R/\pi}\rfloor\}$ and arbitrary independent complex $g_d\in C_c^\infty((R,R+\delta))$, the SAME complete actual form, with
$f=\sum_{d\in D}d^4g_d(d^2x)$, $U=\mathscr Tf$ and $S=\|U\|_{L^2(x^{7/2}dx)}^2$, satisfies
$$
\mathfrak E(f)\ge
\left[\frac2{\sqrt\pi}\log\frac1\delta-C\right]S.
\tag{W291}
$$
Thus one universal sufficiently small $\delta_*>0$ gives $\mathfrak E(f)\ge S>0$ for every nonzero tuple with $\delta\le\delta_*$, including ALL resonances and growing $D$. No exclusion of $\pi\mathbb Z$ and no logarithmic shrinking of the width are needed in this class. W291 uses integer-square positions and a short common base interval; W297 below permits disconnected base sets of small total measure in a containing span $W\le R^\nu$ for each $0<\nu<1/4$. This does not establish arbitrary-support positivity, every-budget W258 or RH.

Reuse W284--W287's exact complete reflection and dimension-uniform $B$ tails, W285's SAME-source normalized modes, W249's original charge order, W269's Gamma multiplier and cutoff control, and W290's actual Gaussian return. The additional input is the classical logarithmic endpoint of the sharp fractional Sobolev inequality, consumed as an entropy lower bound on this physical feature. It is not a new logarithmic Sobolev theorem. The elementary classical divisor bound and prime-power geometric sum below are also inputs, not standalone contributions. No Lean certification or literature-priority claim is made.

### Keep the modal mass in the Gamma estimate

Use the classical one-dimensional logarithmic Sobolev inequality
$$
\int_{\mathbb R}\log|\xi|\,|\widehat v(\xi)|^2d\xi
\ge\int_{\mathbb R}|v(t)|^2\log|v(t)|^2dt-C_{\mathrm{LS}},
\qquad \|v\|_2=1,
\tag{W292}
$$
with a unitary Fourier transform. The supplier is [W. Beckner, *Pitt’s inequality and the fractional Laplacian: sharp error estimates*, arXiv:math/0701939v6, Section 2, printed page 5, equation (13)](https://arxiv.org/pdf/math/0701939v6), with its Fourier convention on printed page 2. Specialize its $L^2$ entropy form to dimension one; its $\log|v|$ becomes $\tfrac12\log|v|^2$, giving exactly the coefficient in W292. Changing the fixed Fourier convention changes only $C_{\mathrm{LS}}$. The source states the Schwartz class. For a complex profile the usual real/imaginary decomposition changes the universal constant by at most $\log2$. For our compact piecewise smooth cutoff profiles, the $O((1+|\xi|)^{-1})$ Fourier decay gives absolute integrability with the logarithmic weight. Bounded mollifications in a fixed compact set converge both in that weighted Fourier norm and in entropy, so the supplier applies by passage to the limit. This consumes the known endpoint and checks its interface with W247/W269, rather than adding a new logarithmic Sobolev theorem.

Let $I=(R,R+\delta)$, $L=\lfloor\sqrt{(R+\delta)/\pi}\rfloor$ and keep the zero-extended actual $a_n(y)$ of W285, including its variable last mode. For $S>0$ set
$$
p_n=\frac1S\int_I|a_n(y)|^2\frac{dy}{y},\qquad
\sum_{n\le L}p_n=1,\qquad
H(p)=-\sum_{n\le L}p_n\log p_n.
$$
Put $u(t)=(\pi e^t)^{9/4}U(\pi e^t)$ for $t\ge0$ and zero otherwise. Its disjoint modal intervals have logarithmic length at most $\delta/R$, and on the $n$th interval it equals $a_n(y)$ with $t=\log(y/(\pi n^2))$. Thus $\|u\|_2^2=S$. Jensen on each actual interval, omitting zero-mass intervals, gives
$\int |u|^2S^{-1}\log(|u|^2/S)dt\ge\log(R/\delta)-H(p)$.
Apply W292 to $u/\sqrt S$. W231's full multiplier, including its $|h|^2$ factor, is at least $\log|\xi|-C$, as used in W269. The rank-two cutoff correction is bounded by $CS$ in the same weight. Hence
$$
\mathcal D_\pi(U)\ge\frac2{\sqrt\pi}
\left[\log\frac R\delta-H(p)-C\right]S.
\tag{W293}
$$
There is no derivative-norm allowance or replacement of a partial last mode by a full interval. All $p_n$ come from the original independent complex profiles after their actual divisor transform.

### Charge the reflection only to its own divisor coordinates

If $I\cap\pi\mathbb Z=\varnothing$, W287 vanishes and $H(p)\le\log L$ already proves W291 by the owned direct charge estimate. Otherwise there is exactly one integer $m$ with $\pi m\in I$. Put
$$
J_m=\{n\le L:n\mid m\},\qquad
r=\sum_{n\in J_m}p_n,\qquad
T(m)=\sum_{\substack{q\mid m\\q\ge2}}\frac{\Lambda(q)}{\sqrt q}.
$$
In W287 each prime-power $q\mid m$ acts by the partial involution
$(n,y)\mapsto(m/(qn),\pi^2m^2/y)$ on the ACTUAL modal domain. It preserves counting measure times $dy/y$ on its domain, and its square is the identity there. Extension by zero makes its operator norm at most one. Both its input and output indices lie in $J_m$. Thus the entire prime-Hankel pairing, with all independent phases and reflected profile values retained, satisfies
$$
\frac{\sqrt\pi}{2}\,|\mathcal P(U)|\le T(m)\,rS.
\tag{W294}
$$
This is not a bound using a separate source norm. W286 and the mixed/two-tail estimates following it continue to pay $\mathcal P(BU)-\mathcal P(U)$ by $CS$, uniformly in $D$.

The same $r$ improves W293. Since $|J_m|\le\tau(m)$, grouping modal probabilities into $J_m$ and its complement gives
$$
H(p)\le\log L-r\log\frac L{\tau(m)}+\log2.
$$
Here $0\log0=0$, so $r=0$ and $r=1$ are included. The bound uses the full distribution of the same actual modes; it does not assume their amplitudes or phases are equal.

The classical divisor bound gives $\log\tau(m)\le\varepsilon\log m+C_\varepsilon$ for each fixed $\varepsilon>0$. Also
$T(m)\le\sum_{p\mid m}\log p/(\sqrt p-1)$.
Separating a fixed finite set of small primes from the rest gives
$T(m)\le\varepsilon\log m+C'_{\varepsilon}$, because $\sum_{p\mid m}\log p\le\log m$.
Since $\pi m\in I$ and $\delta\le1$, one has $L\ge\sqrt m/2$ for $R$ large. Fixing $\varepsilon=1/8$ therefore yields
$$
\log\frac L{\tau(m)}-T(m)\ge\frac14\log m-C.
\tag{W295}
$$
Increase the universal $R_0$ so the right side is nonnegative. No quantitative prime number theorem, inverse divisor matrix or growing-dimensional norm comparison is needed.

### Combine the gains before discarding their common mass

The original local charge still has
$2\Re\langle U,V\rangle_W\le(\log L+C)S$, by W285's ordinary divisor Schur estimate. Combine this with W293, W294, W249 and ALL owned $B$, cutoff and folded-model allowances. For the resonant case this gives
$$
\mathfrak E(f)\ge\frac2{\sqrt\pi}
\left[\log\frac R{L^2\delta}-C
+r\left(\log\frac L{\tau(m)}-T(m)\right)\right]S.
\tag{W296}
$$
W295 makes its final term nonnegative. In the nonresonant case it is absent. Since $L^2\le(R+\delta)/\pi$, both cases prove W291. The $S=0$ case is zero, and W289's triangularity gives $S>0$ for every nonzero tuple. Choose a universal $\delta_*$ so the bracket in W291 is at least one.

For EACH fixed nonzero tuple in this fixed-width positive class, apply the already owned W290 to its COMPLETE $f$. It returns actual original Gaussian finite-source families with $Q_H=1$,
$Q_{6,A}\to\|x^3f\|_2^2/(\pi^6\|f\|_2^2)$ and
$AQ_{\mathcal K_A^g}\to\mathfrak E(f)/(4\pi^3\|f\|_2^2)>0$.
The count is at most $\lceil(M_f+1)e^{2A}\rceil$, $M_f=(R+\delta)/(\min D)^2$. The start remains tuple-dependent and independent of every $w>0$ for the selected approximants. On W290's upper-half index sets, interval count can tend to infinity while the limiting sixth-moment ratio is at most $5^6$ and the lower limit for $AQ_{\mathcal K_A^g}$ is uniformly positive. This now holds at a single fixed sufficiently small width through every resonance.

The result removes the resonance-dependent width loss for these actual sources. It does not exhaust all features in that moment budget, and supplies neither a common approximation start over all tuples nor stable coefficient/gap bounds. No density passage from integer-square interval configurations to arbitrary compact features is established. Every-budget W258 and unrestricted complete positivity remain unproved. No numerical constants/start, computational certificate or exhaustive literature/priority claim is supplied.

## Separate shared low indices from distinct resonance blocks

There are universal $C>0$ and $\mu_*>0$ with the following property. For EACH $0<\nu<1/4$ there is $R_0(\nu)$ such that for EVERY $R\ge R_0(\nu)$, $0<W\le R^\nu$, open $E\subset(R,R+W)$ with $0<\mu=|E|\le1$, nonempty
$D\subset\{1,\ldots,\lfloor\sqrt{R/\pi}\rfloor\}$ and arbitrary independent complex $g_d\in C_c^\infty(E)$, put
$f(x)=\sum_{d\in D}d^4g_d(d^2x)$, $U=\mathscr Tf$ and $S=\|U\|_{L^2([\pi,\infty),x^{7/2}dx)}^2$. The COMPLETE actual form satisfies
$$
\mathfrak E(f)\ge
\left[\frac2{\sqrt\pi}\log\frac1\mu-C\right]S.
\tag{W297}
$$
For $0<\mu\le\mu_*$, $\mathfrak E(f)\ge S>0$ for every nonzero tuple. The constant and positive measure threshold are independent of $\nu$, component count, $D$, amplitudes and phases; the starting scale $R_0(\nu)$ may depend on $\nu$. The containing span and number of resonance cuts may grow as a power of $R$. All interactions between components are included. Integer-square positions, the restricted containing span and small TOTAL base measure remain hypotheses. This does not establish arbitrary-support positivity, every-budget W258 or RH.

Consume W284's COMPLETE prime-Hankel regrouping, W285--W286's actual modal and right-integral method, W249's original source order, the classical Beckner endpoint already supplied at W292, W293's entropy interface, W295's classical divisor inputs and W290's actual Gaussian return. The source-specific addition is a block estimate for the full collection of interacting resonance cuts. Classical divisor and prime-power identities are reused, without adding a standalone classical theorem, Lean certification or literature-priority claim.

### Use total base measure in the owned entropy and tail bounds

Set $I=(R,R+W)$, $L=\lfloor\sqrt{(R+W)/\pi}\rfloor$ and $N(y)=\lfloor\sqrt{y/\pi}\rfloor$. Keep W285's actual $h_n$, $k_n$ and $a_n=y^{9/4}h_n/\sqrt n$, zero-extended off $E$ and off $n\le N(y)$. Since $W\le R^{1/4}\ll\sqrt R$, the containing shells $I/n^2$ are disjoint for the admitted starting scale. Consequently
$S=\int_E\sum_{n\le N(y)}|a_n(y)|^2dy/y$ is exact, including the partial last mode.
For $S>0$ put $p_n=S^{-1}\int_E|a_n|^2dy/y$. Each modal Mellin support has measure at most $\mu/R$, regardless of its number of components. Jensen and the already supplied W292, applied to the SAME normalized feature with the same complex/cutoff interface, give
$$
\mathcal D_\pi(U)\ge\frac2{\sqrt\pi}
\left[\log\frac R\mu-H(p)-C\right]S.
\tag{W298}
$$
The profiles are smooth and compact even when their containing set is disconnected. Only the original cutoff can introduce a jump, and its logarithmic form domain and rank-two correction are those checked at W292--W293.

The right-integral proof W286 depends on measure rather than connectedness. In that proof use
$\int_{E\cap[n^2x,\infty)}y^{-7/2}dy\le\mu R^{-7/2}$ and
$\sum_{n\le\sqrt{(R+W)/x}}n^5\le C(R/x)^3$.
It gives
$|H_U(x)|\le C\sqrt\mu R^{-1/4}x^{-5/2}\sqrt S$ and
$\|H_U\|_W\le C\sqrt\mu R^{-1/4}\sqrt S$,
with universal constants since $R+W\le2R$. The same estimate for $V$ has the owned $\log L+C$ factor, so the direct $B$ replacement costs $CS$.
Also
$\int_{\operatorname{supp}U}x^{-1/2}dx\le C\mu R^{-1/2}\log(2+R)$.
The mixed and two-tail terms in W284 are bounded by
$C\mu R^{-1/2}\log^{3/2}(2+R)S$ and
$C\mu R^{-1/2}\log^2(2+R)S$. They cost $CS$ uniformly for $\mu\le1$. All exterior indices and the folded-model allowance remain included.

### Express every cross-component resonance on one profile space

Let $\mathcal M=\{m\ge1:\pi m\in I\}$ and $M=|\mathcal M|\le W/\pi+1$. These integers are consecutive. W284 and the actual modal supports give the COMPLETE compact-profile correction
$$
\mathcal P(U)=\frac2{\sqrt\pi}\langle a,\mathcal H a\rangle,
\qquad
(\mathcal H a)_n(y)=
\sum_{m\in\mathcal M}\sum_{\substack{k\le N(y_m^*)\\nk\mid m}}
\frac{\Lambda(m/(nk))}{\sqrt{m/(nk)}}a_k(y_m^*),
\quad y_m^*=\frac{\pi^2m^2}{y}.
\tag{W299}
$$
The space has counting measure in $n$ and $dy/y$ on each actual modal domain. Zero extension keeps precisely the pairs with $y,y_m^*\in E$. Thus components at different base positions, arbitrary complex phases and the partial last mode are retained.
For each $(m,q)$, its coordinate map $(n,y)\mapsto(m/(qn),\pi^2m^2/y)$ is a partial measure-preserving involution of norm at most one, as at W294. Put
$J=\{n\le L:n\mid m\text{ for some }m\in\mathcal M\}$,
$b=\max(1,|J|)$ and $r=\sum_{n\in J}p_n$. Both ends of every summand lie in $J$, so
$(\sqrt\pi/2)|\mathcal P(U)|\le\|\mathcal H\|\,rS$.
The reflected loss and entropy gain will therefore use the SAME actual mass $r$.

### Bound high, low and mixed index blocks

Put $B=\max(1,M)$ and split indices into $n\le B$ and $n>B$. A high index divides at most one $m\in\mathcal M$, because two such multiples would differ by at least $n>M-1$. Hence the high--high block is an orthogonal direct sum over $m$, and
$\|\mathcal H_{hh}\|\le\max_{m\in\mathcal M}T(m)$, with $T$ from W294 and empty maximum zero.

For low indices $n,k\le B$, each entry has operator norm bounded by
$C\log(3R)\sqrt{nk/R}\,[M/(nk)+1]$: there are at most $M/(nk)+1$ multiples $m$ of $nk$, and $m\asymp R$. Summing this finite symmetric numerical matrix by rows gives
$\|\mathcal H_{ll}\|\le C B^2R^{-1/2}\log(3R)$.

For $n\le B<k$, $nk>M-1$, so there is at most ONE relevant $m$ for each pair $(n,k)$. Apply the finite numerical matrix bound to the entry operator norms, followed by its Frobenius bound. The $L^2(E)$ maps themselves remain partial isometries. For any fixed $\epsilon>0$ this gives
$$
\begin{aligned}
\|\mathcal H_{lh}\|^2
&\le\sum_{m\in\mathcal M}\sum_{\substack{n\le B<k\le L\\nk\mid m}}
\frac{\Lambda(m/(nk))^2}{m/(nk)}\\
&\le C_\epsilon B^2 R^{-1/2+\epsilon}\log^2(3R).
\end{aligned}
\tag{W300}
$$
Indeed $q=m/(nk)\ge c\sqrt R/B$. For each $m,q$ there are at most $\tau(m)$ pairs. The classical bound $\tau(m)\le C_\epsilon R^\epsilon$ and the exact identity $\sum_{q\mid m}\Lambda(q)=\log m$ give
$\sum_{q\mid m,\ q\ge c\sqrt R/B}\Lambda(q)^2/q\le C B R^{-1/2}\log^2(3R)$.
Finally $M\le B$. This uses a finite matrix of operator-entry norms and retains the common profile space throughout.

Choose $\epsilon=1/4-\nu>0$. Since $B\le C R^\nu$, the low--low norm is at most $C R^{-2\epsilon}\log(3R)$ and the mixed norm at most $C_\epsilon R^{-\epsilon/2}\log(3R)$. Both are at most one after increasing $R_0(\nu)$. W295's already owned bound $T(m)\le\eta\log m+C_\eta$, with one fixed sufficiently small $\eta>0$, now gives $\|\mathcal H\|\le(1/8)\log R$ at that scale, using self-adjointness for the other mixed block.

The SAME divisor bound gives
$b\le1+C_\epsilon M R^\epsilon\le C_\nu R^{1/4}$.
As $L\ge c\sqrt R$, a further increase of $R_0(\nu)$ yields
$$
\log\frac Lb-\|\mathcal H\|\ge\frac1{16}\log R\ge0.
\tag{W301}
$$
If $M=0$, $J$ is empty, $r=0$, $\mathcal H=0$ and the same inequality holds. Constants from the divisor bound enter the starting scale; no dependence on $\nu$ is added to the final constant in W297.

### Consume the joint gain in the full form and original sources

Entropy grouping gives
$H(p)\le\log L-r\log(L/b)+\log2$, including $r=0,1$.
The original local divisor Schur bound remains
$2\Re\langle U,V\rangle_W\le(\log L+C)S$.
Combine W298--W301 with W249's ORIGINAL negative charge coefficient and ALL paid $B$, cutoff, exterior and folded-model terms. It follows that
$$
\mathfrak E(f)\ge\frac2{\sqrt\pi}
\left[\log\frac R{L^2\mu}-C
+r\left(\log\frac Lb-\|\mathcal H\|\right)\right]S.
\tag{W302}
$$
W301 pays the entire reflection on its own actual modal mass. Since $L^2\le(R+W)/\pi\le2R/\pi$, this proves W297 with universal $C$. The zero case is exact; W289's triangularity gives $S>0$ for every nonzero tuple. Choose one universal $\mu_*$ so W297 is at least $S$.

For EACH fixed nonzero tuple with $\mu\le\mu_*$, consume W290 ONCE on its COMPLETE $f$. The original Gaussian finite-source families have $Q_H=1$,
$Q_{6,A}\to\|x^3f\|_2^2/(\pi^6\|f\|_2^2)$ and
$AQ_{\mathcal K_A^g}\to\mathfrak E(f)/(4\pi^3\|f\|_2^2)>0$.
The count is at most $\lceil(M_f+1)e^{2A}\rceil$, $M_f=(R+W)/(\min D)^2$. Starts may depend on $\nu,R,W,E,D$ and the tuple, but remain independent of EVERY $w>0$ for the selected approximants. No common start or stable coefficient/gap bound is asserted.

For upper-half index sets as at W290, $\operatorname{supp}f\subset(\pi,5\pi)$ at the admitted starting scale. The existing $f=U-D_2U$ estimate gives
$\|f\|_2^2\le\pi^{-7/2}(1+2^{-1/2})^2S$.
Thus selected original-source families have limiting sixth-moment ratio at most $5^6$, a universal positive lower limit for $AQ_{\mathcal K_A^g}$ and at most $\lceil(5\pi+1)e^{2A}\rceil$ sites. The containing span, resonance count, number of base components and integer-square index count may all grow; every cross term is estimated together in this same fixed moment budget.

W297 retains small total measure and the containing span $W\le R^\nu$, $\nu<1/4$. W303--W309 below remove the total-measure restriction on full windows for each $\nu<(3-\sqrt5)/4$. These classes do not exhaust the moment budget and supply no density passage or estimate for unrestricted interacting windows. The endpoint $\nu=1/4$, every-budget W258 and unrestricted complete positivity remain unproved. This is paper mathematics without Lean/kernel or computational certification and without exhaustive bibliography or literature-priority claims.

## Pay modal entropy and arithmetic charge before separating them

Put $\varphi=(1+\sqrt5)/2$ and $\kappa_0=1-\varphi/2=(3-\sqrt5)/4$. There is a universal $C>0$ with the following property. For EACH $0<\nu<1/4$ and $\eta>0$ there is $R_0(\nu,\eta)$ such that, for EVERY $R\ge R_0(\nu,\eta)$, $0<W\le R^\nu$, open $E\subset(R,R+W)$ with $0<\mu=|E|\le W$, nonempty
$D\subset\{1,\ldots,\lfloor\sqrt{R/\pi}\rfloor\}$ and arbitrary independent complex $g_d\in C_c^\infty(E)$, the SAME complete actual form satisfies
$$
\mathfrak E(f)\ge\frac2{\sqrt\pi}
\left[(\kappa_0-\eta)\log R-\log\mu-\log\log(3R)-C\right]S,
\quad
f(x)=\sum_{d\in D}d^4g_d(d^2x),\quad
S=\|\mathscr Tf\|_{L^2([\pi,\infty),x^{7/2}dx)}^2.
\tag{W303}
$$
In particular, for EACH $0<\nu<\kappa_0$ there is $R_1(\nu)$ such that EVERY $R\ge R_1(\nu)$, $0<W\le R^\nu$, admissible $D$ and arbitrary independent complex $g_d\in C_c^\infty((R,R+W))$ obey
$$
\mathfrak E(f)\ge
\frac{\kappa_0-\nu}{\sqrt\pi}\,\log R\,S>0
\quad\text{unless all }g_d=0.
\tag{W304}
$$
The small TOTAL base measure assumption is absent in W304: the profiles can fill the entire containing interval, whose length may tend to infinity. All interactions, independent phases, partial last mode and actual exterior terms remain. The integer-square geometry and containing span still restrict the source class. This does not exhaust a fixed moment budget or establish arbitrary-support positivity, every-budget W258, RH or strict Robin for every integer $n>5040$.

Reuse W249's ORIGINAL charge order, W284--W286's complete reflection and actual modes, W292/W298's already supplied Beckner entropy interface, W299--W300's full reflection blocks and W290's original Gaussian return. The classical generalized divisor coefficients, their logarithmic-derivative identity, weighted Schur, prime Mertens and Gibbs entropy bound are inputs, not new standalone results. The additional application couples entropy and the arithmetic charge through the SAME actual modal distribution, before paying the complete reflected loss. This is paper mathematics without Lean certification or a literature-priority claim.

### Use one classical weight for the actual charge and entropy

Keep $L=\lfloor\sqrt{(R+W)/\pi}\rfloor$, $N(y)=\lfloor\sqrt{y/\pi}\rfloor$ and W285's zero-extended actual profiles $a_n(y)=y^{9/4}h_n(y)/\sqrt n$. The containing shells remain disjoint because $W\ll\sqrt R$. For $S>0$ put
$p_n=S^{-1}\int_E|a_n(y)|^2dy/y$ and $m_p=\sum_{n\le L}p_n\log n$.

Use the classical generalized divisor function $d_k$ defined by $\zeta(s)^k=\sum_n d_k(n)n^{-s}$ for real $k\ge1$ and $\Re s>1$. Its positive prime-power coefficients are $d_k(p^j)=(k)_j/j!$. Consume its standard identities
$$
\sum_{q\mid n}\Lambda(q)d_k(n/q)
=\frac{\log n}{k}d_k(n),
\qquad
d_k(nq)\le d_k(n)d_k(q).
$$
Here the second inequality holds for $k\ge1$, including shared prime factors. The prime-power coefficients and the already owned prime Mertens estimate also give
$\sum_{q\le X}\Lambda(q)d_k(q)/q\le k\log X+C_k$ for $X\ge1$; prime powers of exponent at least two contribute a bounded sum for fixed $k$.

The divisor suppliers are [Bondarenko, Brevig, Saksman, Seip and Zhao, *Pseudomoments of the Riemann zeta function*, arXiv:1701.06842v3, Section 2, printed page 5, equations (8), (10)--(11)](https://arxiv.org/pdf/1701.06842v3) for the real-parameter coefficients and submultiplicativity, and [Granville, Harper and Soundararajan, *A new proof of Halász’s theorem, and its consequences*, arXiv:1706.03749v1, Section 2.2, proof of Lemma 2.5, printed page 11](https://arxiv.org/pdf/1706.03749v1) for the displayed convolution identity. These are classical inputs to the actual-source application below.

In the actual local charge matrix $\mathcal C_y$ of W285 choose the positive weights $w_n=d_\varphi(n)/\sqrt n$. Its lower and upper weighted row sums satisfy, on every actual domain,
$$
\frac{(\mathcal C_yw)_n}{w_n}=\frac{\log n}{\varphi},
\qquad
\frac{(\mathcal C_y^*w)_n}{w_n}
\le\varphi\log\frac Ln+C.
$$
The first equality retains every divisor of $n\le N(y)$; the second is an upper bound after enlarging $q\le N(y)/n$ to $q\le L/n$. The symmetric weighted-Schur quadratic bound applies pointwise to arbitrary complex $a(y)$. Since $\varphi-\varphi^{-1}=1$, integration on the SAME actual profile space gives
$$
\frac{2\Re\langle U,V\rangle_W}{S}
\le\varphi\log L-m_p+C,
\quad U=\mathscr Tf,\quad V=\mathscr Vf.
\tag{W305}
$$
This is a form bound with a retained diagonal observable; it is not an operator-norm estimate obtained by discarding that observable.

Let $\mathcal H_L=\sum_{n\le L}1/n$. The classical finite Gibbs bound relative to probabilities $1/(n\mathcal H_L)$ is
$H(p)\le m_p+\log\mathcal H_L$, including zero modal masses. Combine it with W305 before estimating either term separately:
$$
H(p)+\frac{2\Re\langle U,V\rangle_W}{S}
\le\varphi\log L+\log\mathcal H_L+C.
\tag{W306}
$$
Both occurrences of $m_p$ refer to the original independent profiles AFTER their actual divisor transform. There is no independently optimized entropy, replacement probability law or equality assumption on the amplitudes. The golden ratio enters because it solves $k-k^{-1}=1$ for this cancellation. This scalar balance does not identify these weights with a Zeckendorf address, establish an optimal exponent, or supply an unproved FIB-to-zeta implication.

### Pay every remaining term when the base measure grows

W298's Jensen/Beckner argument still gives
$\mathcal D_\pi(U)\ge(2/\sqrt\pi)[\log(R/\mu)-H(p)-C]S$ for $0<\mu\le W$; it never required $\mu\le1$. Its complex-profile, cutoff and logarithmic-form-domain interfaces are unchanged. Only the subsequent tail bounds used that upper restriction.

In W286/W298 replace the unit measure bound by the ACTUAL $\mu\le R^\nu$. The same proof gives
$|H_U(x)|\le C\sqrt\mu R^{-1/4}x^{-5/2}\sqrt S$ and
$\|H_U\|_W\le C\sqrt\mu R^{-1/4}\sqrt S$.
The analogous estimate for $V$ retains the old $\log L+C$ factor. Thus the direct $B$ replacement costs at most
$C[\sqrt\mu R^{-1/4}\log(3R)+\mu R^{-1/2}\log(3R)]S$.
The mixed and two-tail reflection bounds remain
$C\mu R^{-1/2}\log^{3/2}(3R)S$ and
$C\mu R^{-1/2}\log^2(3R)S$.
All four are at most $CS$ at an admitted $\nu$-dependent start, since $\nu<1/4<1/2$. The partial last mode is still zero-extended, and the cutoff and folded-model allowances are still bounded by $CS$.

Keep W299's COMPLETE self-adjoint reflection operator $\mathcal H$ on the same actual modal domains, including every cross-component involution. Its high, low and mixed estimates W300 give, for EACH fixed $\nu<1/4$,
$$
\|\mathcal H\|=o_\nu(\log R).
\tag{W307}
$$
Indeed the low--low and mixed norms tend to zero with the same choice $\epsilon=1/4-\nu$, while the high--high norm is at most $\max_{m\in\mathcal M}T(m)$. The already owned W295 bound $T(m)\le\rho\log m+C_\rho$ holds for EVERY fixed $\rho>0$, uniformly over $m\asymp R$. This gives W307 with no restriction on $\mu$, component count or phases. For any prescribed $\eta>0$, increasing $R_0(\nu,\eta)$ therefore makes the entire normalized reflected loss at most $\eta\log R$. No Hilbert--Schmidt claim about the infinite-dimensional partial involutions is used.

Now use W249's full negative charge coefficient, W306, the entropy lower bound and ALL the preceding actual allowances. They give
$$
\mathfrak E(f)\ge\frac2{\sqrt\pi}
\left[\log\frac R\mu-\varphi\log L-\log\mathcal H_L
-\|\mathcal H\|-C\right]S.
\tag{W308}
$$
Since $\log L\le\tfrac12\log R+C$ and $\log\mathcal H_L\le\log\log(3R)+C$, this proves W303. For $\nu<\kappa_0$, choose $\eta=(\kappa_0-\nu)/4$, use $\mu\le W\le R^\nu$, and increase the start so
$\log\log(3R)+C\le(\kappa_0-\nu)\log R/4$.
The resulting bracket is at least $(\kappa_0-\nu)\log R/2$, proving W304. The zero case is exact. W289's triangularity, with $D\subset\{1,\ldots,N(y)\}$ throughout the base interval, gives $S>0$ for every nonzero tuple.

### Return the full-width positive space to original finite sources

For EACH fixed nonzero tuple admitted by W304, consume W290 ONCE on its COMPLETE $f$. The original Gaussian finite-source families have $Q_H=1$ and
$$
Q_{6,A}\longrightarrow\frac{\|x^3f\|_2^2}{\pi^6\|f\|_2^2},
\qquad
A Q_{\mathcal K_A^g}\longrightarrow
\frac{\mathfrak E(f)}{4\pi^3\|f\|_2^2}>0.
\tag{W309}
$$
Their count is at most $\lceil(M_f+1)e^{2A}\rceil$, $M_f=(R+W)/(\min D)^2$. The approximation starts can depend on $\nu,R,W,D$ and the complete tuple; they remain independent of EVERY $w>0$ for the selected approximants. The original kernel, Gaussian normalization and Hardy metric are unchanged. No stable coefficient or gap bound is asserted.

On W290's upper-half index sets, $\operatorname{supp}f\subset(\pi,5\pi)$ and the existing bound
$\|f\|_2^2\le\pi^{-7/2}(1+2^{-1/2})^2S$ applies. Thus W304 supplies selected actual source families with limiting sixth-moment ratio at most $5^6$, a positive lower limit for $A Q_{\mathcal K_A^g}$ bounded below by a fixed positive multiple of $(\kappa_0-\nu)\log R$, and at most $\lceil(5\pi+1)e^{2A}\rceil$ sites. Both the number of physical intervals and the FULL occupied base width may grow. Positivity is proved for arbitrary joint shapes on that entire base window, without a small-total-measure or separate-component positivity premise.

W303--W309 do not prove positivity on arbitrary physical supports or unrestricted interacting base windows. W310--W316 below control the complete debit and its tail uniformly over every moment-budget source, while retaining the full Gamma term. The positive full-width spaces still do not exhaust the fixed moment budget, and no density passage or common approximation start over all tuples is supplied. The endpoint $\nu=\kappa_0$ is not proved and is not asserted to be optimal. Every-budget W258 and unrestricted complete positivity remain unproved. No numerical constants/start, computational certificate, Lean/kernel or CI/merge certification, exhaustive bibliography or literature-priority claim is supplied.

## Localize the complete debit uniformly over every moment-budget source

Define, for $z\ge1$,
$$
\ell(z)=(1+\log z)^3[\log(e+\log z)]^2,
\qquad
\mathcal N(F)^2=\int_\pi^\infty (x/\pi)^4\ell(x/\pi)|F(x)|^2dx.
$$
On the owned compact smooth physical features and original Gaussian physical features put $U=\mathscr TF$, $V=\mathscr VF$. Let $\mathfrak A$ denote the Hermitian sesquilinear extension of the COMPLETE debit
$$
\mathfrak A(F,F)=\frac4{\sqrt\pi}\Re\langle BU,BV\rangle_W
+\mathfrak R_\Phi(F),
\qquad
\mathfrak E(F)=\mathcal D_\pi(\mathscr TF)-\mathfrak A(F,F).
$$
Here $\langle\cdot,\cdot\rangle_W$ uses $x^{7/2}dx$, and $\mathfrak R_\Phi$ includes both folded model channels and W284's full prime-power Hankel correction. There is a universal $C>0$ such that
$$
|\mathfrak A(F,G)|\le C\mathcal N(F)\mathcal N(G),
\qquad
\|\mathscr TF\|_W\le C\mathcal N(F).
\tag{W310}
$$
In particular the debit, but not necessarily the unbounded Gamma form, extends continuously to this fourth-moment space with its displayed logarithmic weights. No integer-square packet support, sign, atom-count, width or gap condition is used.

Fix a smooth $0\le\chi\le1$ on $[0,\infty)$, equal to one on $[0,1]$ and zero on $[2,\infty)$, and put $\chi_T(x)=\chi(x/(\pi T))$. For EVERY $K\ge1$, $T\ge2$, every $A$ beyond W246's fixed admitted start and every compact finite complex ORIGINAL Gaussian source on $[A,\infty)$ with $Q_H(\sigma)=1$ and $Q_{6,A}(\sigma)\le K$, let $F$ be its actual physical feature and $\psi=F/\|F\|_{L^2(\pi,\infty)}$. Then
$$
\left|A Q_{\mathcal K_A^g}(\sigma)
-\frac{\mathcal D_\pi(\mathscr T\psi)
-\mathfrak A(\chi_T\psi,\chi_T\psi)}{4\pi^3}\right|
\le C K\,\frac{\sqrt{\ell(T)}}T.
\tag{W311}
$$
This controls ALL cross terms between the retained physical core and its complement, uniformly over the ENTIRE original fixed-budget source class. The original full Gamma term $\mathcal D_\pi(\mathscr T\psi)$ is left intact; it is not replaced by the Gamma form of the truncated core. The right side tends to zero as $T\to\infty$ for each fixed $K$, independently of $A$, source coefficients and source count.

The same source class also has the unconditional lower floor
$$
A Q_{\mathcal K_A^g}(\sigma)
\ge-C K^{2/3}\ell(K).
\tag{W312}
$$
Its growth for large $K$ is smaller than W259's linear allowance. It is still a fixed negative allowance at fixed $K$, not W258's vanishing negative margin. W311 supplies a uniform localization of the complete debit; it supplies neither a sign for the remaining core nor a truncation of the unbounded Gamma term.

Reuse W231/W247's actual Gamma/cutoff interface, W232's two bounded folded channels, W249's ORIGINAL charge, W284's COMPLETE prime-power reflection and W242/W257's exact original Gaussian return. The classical Chebyshev, harmonic-sum and positive-kernel Schur/Hardy estimates below are consumed inside the physical-source transport. No standalone classical theorem, positive subclass, replacement kernel, Lean certification or literature-priority claim is added.

### Keep the entire prime Toeplitz and Hankel pairing

For a compact physical feature set $u(t)=(\pi e^t)^{9/4}B\mathscr TF(\pi e^t)$, $t\ge0$. By W249 and W284 the charge plus complete nonmodel reflection is
$(2/\sqrt\pi)\langle u,(C+C^*+H)u\rangle$, where
$$
(Cu)(t)=\sum_{q\ge2}\frac{\Lambda(q)}{\sqrt q}\,u(t+2\log q),
\qquad
(Hu)(t)=\sum_{\substack{q\ge2\\2\log q\ge t}}
\frac{\Lambda(q)}{\sqrt q}\,u(2\log q-t).
$$
These are the SAME actual $B$ image and prime-power coefficients at both arguments. The paired variable in $H$ is retained before taking absolute values. Initially all relevant sums are finite on compact physical supports.

Write $a(t)=(1+t)[\log(e+t)]^2$ and choose the positive Schur weight
$w(t)=e^{-t/4}/a(t)$. The three weighted row sums are
$$
\begin{aligned}
\frac{(Cw)(t)}{w(t)}
&=a(t)\sum_{q\ge2}\frac{\Lambda(q)}{q\,a(t+2\log q)},\\
\frac{(C^*w)(t)}{w(t)}
&=a(t)\sum_{2\log q\le t}\frac{\Lambda(q)}{a(t-2\log q)},\\
\frac{(Hw)(t)}{w(t)}
&=e^{t/2}a(t)\sum_{2\log q\ge t}
\frac{\Lambda(q)}{q\,a(2\log q-t)}.
\end{aligned}
$$
Chebyshev gives a uniformly bounded $\Lambda(q)/q$ mass on each interval of unit length in $2\log q$. Since $\sum_{j\ge0}a(j)^{-1}<\infty$, the first sum is uniformly bounded after its factor $a(t)$ is removed, and the same holds for the last sum after its displayed factor is removed. The middle row is at most $C e^{t/2}a(t)$ by $a\ge1$ and $\sum_{q\le X}\Lambda(q)\le CX$. Thus the classical symmetric weighted-Schur form bound gives
$$
|\langle u,(C+C^*+H)u\rangle|
\le C\int_0^\infty e^{t/2}a(t)|u(t)|^2dt
= C\pi^{-1/2}\int_\pi^\infty x^4a(\log(x/\pi))
|B\mathscr TF(x)|^2dx,
\tag{W313}
$$
where the constant absorbs the fixed coordinate conversion. Equivalently this Hermitian pairing is bounded bilinearly in the indicated weighted norm. This is a positive-kernel row estimate, not a Hilbert--Schmidt assertion about translation or reflection maps on $L^2$.

### Pay the critical theta sum before returning to the source

Let $g(t)=(\pi e^t)^{5/2}F(\pi e^t)$. Then exactly
$(\pi e^t)^{5/2}\mathscr TF(\pi e^t)=\sum_{n\ge1}n^{-1}g(t+2\log n)$.
Consume the classical weighted tail-Hardy estimate through Schur on this actual harmonic translation measure. After normalizing input weight $(1+t)^2a(t)$ and output weight $a(t)$, use the auxiliary Schur weight $(1+t)^{-1/2}$. The logarithmic factor's ratio is at most one along every forward shift. The row and column sums are respectively bounded by
$$
(1+t)\sum_{n\ge1}\frac1{n(1+t+2\log n)^2}\le C,
\qquad
\frac1{1+s}\sum_{n\le e^{s/2}}\frac1n\le C.
$$
These are the ordinary harmonic-sum bounds; they apply to the positive translation measure, hence to arbitrary complex profiles. Since $(1+t)^2a(t)=\ell(e^t)$, they give
$$
\int_\pi^\infty x^4a(\log(x/\pi))|\mathscr TF(x)|^2dx
\le C\int_\pi^\infty x^4\ell(x/\pi)|F(x)|^2dx.
\tag{W314}
$$
No upper support endpoint enters. Right integration in these coordinates is
$x^{5/2}(IU/x)(x)=\int_0^\infty e^{-3s/2}g_U(t+s)ds$.
The weight $a$ is increasing, so Minkowski bounds $B=1-3I/(2x)$ in the output norm of W314, with an absolute constant. That output norm also bounds $\|\mathscr TF\|_W$, since $x^{7/2}\le Cx^4a(\log(x/\pi))$.

Use W313--W314 for the complete charge and prime-power reflection, and W232/right Hardy for BOTH folded-model channels, bounded by $C\|\mathscr TF\|_W^2$. Polarization yields W310 including every cross term. Compact approximation in the displayed weighted source norm extends the debit continuously. For original Gaussian features, the already owned compact-feature convergence in W255 identifies that extension with the actual original form. Absolute positive-kernel domination also justifies the full prime-power limit; no strong $V$-domain claim on an arbitrary weighted-$L^2$ completion is needed.

The cutoff functionals in W247 are bounded in $\|\cdot\|_W$: both $y^{-7/4}$ and $k_\pi(y)y^{-7/4}$ are square integrable. The already supplied bounded-below Gamma multiplier therefore gives
$\mathcal D_\pi(\mathscr TF)\ge-C\|\mathscr TF\|_W^2$ on the owned form domain. W310 proves $\mathfrak E(F)\ge-C\mathcal N(F)^2$. This is a signed lower form bound, not an upper bound or continuity assertion for the unbounded Gamma form.

### Control every actual core-tail pair in the original budget

For $\|\psi\|_2=1$ with $\int (x/\pi)^6|\psi(x)|^2dx\le K$, elementary moment interpolation and the displayed increasing logarithmic factors give
$$
\mathcal N(\psi)^2\le C\min\{K,K^{2/3}\ell(K)\},
\qquad
\mathcal N((1-\chi_T)\psi)^2
\le CK\frac{\ell(T)}{T^2}.
\tag{W315}
$$
For the first bound, put $Y=(x/\pi)^6\ge1$, split at $Y=K$, and use
$Y^{2/3}\ell(Y^{1/6})\le C K^{2/3}\ell(K)(1+Y/K)$.
For the simpler $CK$ comparison, use directly $z^4\ell(z)\le Cz^6$. For the tail use
$\sup_{z\ge T}\ell(z)/z^2\le C\ell(T)/T^2$, for $T\ge2$. All constants are universal for this fixed weight.

Set $\psi_c=\chi_T\psi$ and $\psi_t=\psi-\psi_c$. W310 pays their complete mutual debit and the tail's own debit on the SAME realization:
$$
|\mathfrak A(\psi,\psi)-\mathfrak A(\psi_c,\psi_c)|
\le C[\mathcal N(\psi)+\mathcal N(\psi_c)]\mathcal N(\psi_t)
\le CK\frac{\sqrt{\ell(T)}}T.
\tag{W316}
$$
The cutoff core is an actual truncation of the original feature; it need not be a Gaussian finite source. Its debit is defined by the owned physical form and W310's continuous extension, rather than by assigning independent source coefficients.

For every ORIGINAL Gaussian source in the statement, W257 gives exactly
$A Q_{\mathcal K_A^g}(\sigma)=\mathfrak E(\psi)/(4\pi^3)$ and
$\int(x/\pi)^6|\psi|^2dx=Q_{6,A}(\sigma)/Q_H(\sigma)\le K$.
Apply W316 inside the exact complete form, leaving $\mathcal D_\pi(\mathscr T\psi)$ unchanged. This proves W311 uniformly over all coefficients, counts and supports in the original budget. Apply the preceding signed Gamma floor and the first bound of W315 instead to obtain W312. No selected-approximant family, density passage, source-dependent starting scale or additional sign assumption is used in these all-source conclusions.

The debit's physical tail is now uniformly small on EVERY fixed moment budget, including all core-tail interactions, while the full Gamma component remains in place. Controlling the remaining compact debit against that same Gamma component, or otherwise removing W258's fixed scaled negative deficit, is still required. The improved large-$K$ floor does not tend to zero as $A\to\infty$ at fixed $K$. Unrestricted complete positivity and every-budget W258 remain unproved. This is paper mathematics without numerical constants, computational/Lean/kernel certification, exhaustive bibliography or literature-priority claims.
## Prevent bounded-energy sources from escaping a fixed physical moment budget

The complete debit has the continuous critical-moment extension W310, while the Gamma component remains unbounded. Together they give compactness for ALL bounded-above-energy sources in each fixed sixth-moment budget. The source-specific step is a finite Möbius reconstruction of the original physical feature from its COMPLETE theta image. Classical compactness and closed-form theorems are reused as suppliers, not added as new results.

Work in $H=L^2(\pi,\infty)$, with the W310 norm $\mathcal N$, and put
$$
M(F)=\int_\pi^\infty (x/\pi)^6|F(x)|^2dx,
\qquad H_6=\{F\in H:M(F)<\infty\}.
$$
All theta transforms below are the same $\mathscr TF=\sum_{n\ge1}n^4F(n^2x)$, extended by W310. Use the Gamma profile WITHOUT $B$:
$$
u_F(t)=(\pi e^t)^{9/4}\mathscr TF(\pi e^t)\quad(t\ge0),
\qquad u_F(t)=0\quad(t<0).
$$
Thus $\|u_F\|_2=\|\mathscr TF\|_W$. By W231 its real Fourier multiplier is
$$
m_\Gamma(\xi)=\frac2{\sqrt\pi}|h(9/4+i\xi)|^2
\left[\Re\operatorname{digamma}(1/4+i\xi)-\log\pi\right],
\qquad h(z)=\frac{z-5/2}{z-1}.
$$
Choose a fixed $c_\Gamma$ so that $p=m_\Gamma+c_\Gamma\ge1$. The owned multiplier is continuous, bounded below and asymptotic to $(2/\sqrt\pi)\log|\xi|$, so $p$ is comparable to $1+\log(2+|\xi|)$. Define the positive form and its specified domain
$$
\mathcal P(F)=\int_{\mathbb R}p(\xi)|\widehat u_F(\xi)|^2d\xi,
\qquad
\mathcal V=\{F\in H_6:\mathcal P(F)<\infty\}.
$$
This is an explicit finite-moment Gamma domain. W324--W326 below identify its finite-Gaussian form core, including cofinal narrow-source-window approximations. The compact smooth features in $C_c^\infty((\pi,\infty))$ belong to $\mathcal V$, which is consequently dense in $H$. Their theta image has only finitely many nonzero dilations, and its logarithmic zero extension is piecewise smooth with at most a single jump and Fourier decay $O((1+|\xi|)^{-1})$. The original finite Gaussian features belong by the owned W247/W255 interfaces and exponential decay.

### Keep the original Gamma, cutoff and complete debit together

Let $\mathcal C_\pi(U,V)$ be the Hermitian polarization of W247's rank-two cutoff. Define on $\mathcal V$
$$
\begin{aligned}
\mathfrak J(F,G)&=\mathfrak A(F,G)+\mathcal C_\pi(\mathscr TF,\mathscr TG)
+c_\Gamma\langle\mathscr TF,\mathscr TG\rangle_W,\\
\mathfrak E(F)&=\mathcal P(F)-\mathfrak J(F,F),\\
|\mathfrak J(F,G)|&\le C\mathcal N(F)\mathcal N(G),\\
|\mathfrak J(F,F)|&\le\varepsilon M(F)+C_\varepsilon\|F\|_2^2
\qquad(\varepsilon>0).
\end{aligned}
\tag{W317}
$$
This agrees exactly with $\mathcal D_\pi(\mathscr TF)-\mathfrak A(F,F)$ on the owned physical features. Both folded channels and the entire prime-power Hankel/exterior correction remain in $\mathfrak A$. The cutoff is bounded in $W$ by the two square-integrable functions already checked after W314. W310 therefore proves the third line. The last line follows from $z^4\ell(z)=o(z^6)$ by splitting at a fixed physical radius depending on $\varepsilon$. It is an infinitesimal moment bound, not an upper bound on Gamma or an assertion that the unconfined form is closed in $H$.

### Transfer compactness back through the actual theta transform

For $L,R\ge2$, W310 and W315 applied to the actual tail give
$$
\begin{aligned}
\|\mathbf1_{x\ge\pi L}\mathscr TF\|_W^2
&\le C M(F)\frac{\ell(L)}{L^2},\\
\int_{|\xi|>R}|\widehat u_F(\xi)|^2d\xi
&\le \frac{C\mathcal P(F)}{\log(2+R)}.
\end{aligned}
\tag{W318}
$$
For the first line, set $F_t=\mathbf1_{x>\pi L}F$. Above $\pi L$ the complete theta images of $F$ and $F_t$ agree almost everywhere: every dilation samples a point at least as far out. Bound the latter image in $W$ by $C\mathcal N(F_t)$ and use the moment tail. In logarithmic coordinates this is precisely the physical tail of $u_F$ outside $t\le\log L$. The second line follows from the positive multiplier $p$.

If $M(F)$ and $\mathcal P(F)$ are uniformly bounded, $u_F$ is bounded in $L^2(\mathbb R)$ and both its position and Fourier tails vanish uniformly. Apply the classical Fourier-tail compactness criterion [Hanche-Olsen--Holden, Corollary 7, arXiv:0906.4883v2, printed p.5](https://arxiv.org/abs/0906.4883v2). It gives precompactness of $\mathscr TF$ in $W$. It does not by itself give precompactness of $F$; the inverse interface must be paid.

Let $\mu(n)$ be the classical Möbius function and define the finite actual reconstruction
$$
(R_LG)(x)=\sum_{n\le\lfloor\sqrt L\rfloor}\mu(n)n^4G(n^2x).
$$
For $F_c=\mathbf1_{x\le\pi L}F$, the finite divisor identity $\sum_{d\mid k}\mu(d)=\mathbf1_{k=1}$ gives $R_L\mathscr TF_c=F_c$ almost everywhere on $[\pi,\infty)$. Moreover
$$
\begin{aligned}
\|R_L\|_{W\to H}&\le C L^{1/4},\\
\|F-R_L\mathscr TF\|_2
&\le C\sqrt{M(F)}
\left[L^{-3}+L^{-3/4}\sqrt{\ell(L)}\right]\longrightarrow0.
\end{aligned}
\tag{W319}
$$
Indeed a single term has norm
$\|n^4G(n^2\cdot)\|_2\le\pi^{-7/4}n^{-1/2}\|G\|_W$; summing to $\sqrt L$ proves the first bound. The reconstruction error is $F_t-R_L\mathscr TF_t$. Its first term is at most $L^{-3}\sqrt{M(F)}$, while W310 bounds the theta tail by $C\sqrt{M(F)\ell(L)}/L$. Multiplication by the finite inverse loss gives the second term in W319. The sharp cut is used solely for this finite reconstruction; no Gamma localization is inferred from it.

Thus bounded $M$ and $\mathcal P$ imply precompactness of $F$ in $H$: for each large fixed $L$, the bounded map $R_L$ takes the precompact theta images to a precompact family, and W319 approximates the original features uniformly. They are also precompact in $\mathcal N$. On a bounded physical interval its weight is bounded, so convergence follows from convergence in $H$; on the complement W315 makes the $\mathcal N$ tails uniformly small. This establishes the source-specific compact embedding needed below, rather than assuming a uniformly bounded full theta inverse.

### Every original negative budget sequence has a nonescaping limit

For EVERY $K>1$ and $B\in\mathbb R$, the set
$$
\mathcal S_{K,B}
=\{F\in\mathcal V:\|F\|_2=1,\ M(F)\le K,\ \mathfrak E(F)\le B\}
\quad\text{is compact in }\mathcal N.
\tag{W320}
$$
W317 and $\mathcal N(F)^2\le CM(F)$ give $\mathcal P(F)\le B+CK$, so the preceding argument gives precompactness. To check closure, let $F_j\to F$ in $\mathcal N$. The moment is lower semicontinuous by its weighted $L^2$ norm. W310 gives $u_{F_j}\to u_F$ in $L^2$, and multiplication by $p^{1/2}$ is closed and has a lower semicontinuous norm. Hence $\mathcal P(F)\le\liminf\mathcal P(F_j)$. The debit $\mathfrak J$ is continuous in $\mathcal N$, so $\mathfrak E(F)\le\liminf\mathfrak E(F_j)$. The norm, moment and energy constraints are preserved, proving W320. This argument uses lower semicontinuity of the FULL Gamma form, not its continuity or a discarded high-frequency tail.

In particular, for EVERY $K>1$,
$$
e_K=\min_{\substack{F\in\mathcal V,\ \|F\|_2=1\\M(F)\le K}}\mathfrak E(F)
\quad\text{is finite and attained in }\mathcal V.
\tag{W321}
$$
The feasible set is nonempty: normalize a smooth feature supported sufficiently close to $\pi$ so its moment is less than $K$. W317 gives a finite lower bound; a minimizing sequence lies eventually in one W320 sublevel. At $K=1$ the normalized feasible set is empty, since $(x/\pi)^6>1$ almost everywhere on $(\pi,\infty)$. No minimum or original Gaussian minimizer is claimed at that endpoint.

Now take ANY sequence of admitted ORIGINAL finite Gaussian sources, with arbitrary counts, complex coefficients, widths and gaps, satisfying $Q_H=1$, $Q_{6,A}\le K$ and $AQ_{\mathcal K_A^g}\le-\delta$ for one fixed $K>1$, $\delta>0$. Their ACTUAL normalized physical features obey, by W257,
$$
\psi_j=F_j/\|F_j\|_2,\quad
M(\psi_j)=Q_{6,A_j}/Q_H\le K,\quad
\mathfrak E(\psi_j)=4\pi^3A_jQ_{\mathcal K_{A_j}^g}\le-4\pi^3\delta.
$$
W320 supplies a subsequence converging in $\mathcal N$ to $\psi\in\mathcal V$ with $\|\psi\|_2=1$, $M(\psi)\le K$ and $\mathfrak E(\psi)\le-4\pi^3\delta$. All components come from the SAME actual features; an independently chosen theta or reflected profile has not been substituted. The limit need not be a finite Gaussian source. W327--W328 below identify the completed minimum with the cofinal original-source infimum at each exact fixed moment budget, with real and complex fields matched.

### Reuse closed-form theory with an arbitrarily small moment penalty

For EACH $\lambda>0$ put
$$
q_\lambda(F)=\mathfrak E(F)+\lambda M(F),\qquad
\operatorname{Dom}q_\lambda=\mathcal V,\qquad
q_\lambda(F)\ge\mathcal P(F)+\tfrac\lambda2M(F)-C_\lambda\|F\|_2^2.
\tag{W322}
$$
The positive reference form $\mathcal P+\lambda M$ is densely defined and closed in $H$. In fact a Cauchy sequence in its form norm converges in $H_6$; W310 gives convergence of the theta image in $W$, and the closed Fourier multiplier supplies convergence in $\mathcal P$. Apply the classical KLMN theorem to $-\mathfrak J$, using W317 with $\varepsilon=\lambda/2$. This gives a closed semibounded $q_\lambda$, with the displayed coercive bound. The supplier is [Teschl, *Mathematical Methods in Quantum Mechanics*, GSM 99 online edition, Theorem 6.24, printed p.150](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf); its closed-form representation is Theorem 2.13, printed pp.71--72. No new KLMN theorem is being proved.

The compact embedding just established applies to its bounded form-norm sets by W322. The standard closed-form compact-embedding consequence therefore gives compact resolvent for the self-adjoint operator represented by $q_\lambda$, and its normalized lowest level $\lambda_0(\lambda)$ is attained. This is on the WHOLE physical half-line with the displayed moment penalty. The already recorded [Connes--Consani--Moscovici, arXiv:2511.22755v1, Proposition 3.4 and Theorem 3.6](connesconsanimoscovici2026spectral.md) concern a fixed multiplicative support window; their form-core and discrete-spectrum results are not reproved. Here the additional interface is compactness in the ORIGINAL physical feature norm through W318--W319. No simplicity, positivity, evenness or finite-source realization of a lowest vector is asserted.

For an ACTUAL original normalized source with $Q_{6,A}\le K$ and $AQ_{\mathcal K_A^g}\le-\delta$, the same feature gives the concrete bound
$$
0<\lambda\le\frac{2\pi^3\delta}{K}
\quad\Longrightarrow\quad
\lambda_0(\lambda)\le q_\lambda(\psi)\le-2\pi^3\delta.
\tag{W323}
$$
This is a consumer of the actual normalization, not a positivity conclusion: a hypothetical fixed negative source margin survives every sufficiently weak moment penalty. Conversely no sign of $e_K$ or $\lambda_0(\lambda)$ has been established here. A completed minimizer is not identified with an admissible finite source. Compactness rules out escape of bounded-energy fixed-budget negative sequences; it does not remove their permitted negative sign. Every-budget W258 and unrestricted complete positivity remain unproved. The argument is paper mathematics without Lean/kernel certification, numerical constants, an experiment, exhaustive literature coverage or a priority claim.
## Recover actual Gaussian sources from the completed physical extrema

The compactness result W320 and completed minima W321--W322 leave a realization obligation: a completed vector need not itself be a finite Gaussian feature. The missing interface is approximation in BOTH its sixth moment and FULL Gamma form norm, followed by a return to the SAME original Gaussian budget. This interface can be supplied without assuming a sign, weakening the exact budget, or imposing a lower source gap.

Use $\mathcal V$, $M$, $\mathcal P$ and the complete $\mathfrak E$ of W317--W323, and write
$$
\|F\|_{\mathcal V}^2=M(F)+\mathcal P(F).
$$
All scalar fields below are matched: for $\mathbb F\in\{\mathbb R,\mathbb C\}$ let $\mathcal V_{\mathbb F}$ be the corresponding real- or complex-valued features, and require the source coefficients to be in that SAME field. No equality of the real and complex constrained minima is assumed. Constants and approximation starts may depend on the target and tolerance; no uniform rate over the whole unit sphere is asserted.

### Approximate the theta image before reconstructing the source

The sixth-moment theta bound W238 allows the classical Möbius inverse on $H_6$:
$$
\begin{aligned}
(\mathscr SU)(x)&=\sum_{n\ge1}\mu(n)n^4U(n^2x),\\
\|\mathscr T\|_{H_6\to H_6},\ \|\mathscr S\|_{H_6\to H_6}&\le\zeta(3),
\qquad \mathscr S\mathscr T=\mathscr T\mathscr S=I.
\end{aligned}
\tag{W324}
$$
Indeed the single-dilation norm in W238 is at most $n^{-3}$. Both operator series converge absolutely in this norm, and the finite divisor inversion already used in W319 extends by that absolute convergence. This reuses classical Möbius inversion in the stronger sixth-moment space. It asserts no bounded full inverse on the weaker $W$ or $\mathcal N$ spaces.

For $F\in\mathcal V_{\mathbb F}$ put $U=\mathscr TF$ and retain the Gamma profile WITHOUT $B$,
$u(t)=(\pi e^t)^{9/4}U(\pi e^t)$ for $t\ge0$, extended by zero for $t<0$. Its two finite norms are
$\|p^{1/2}\widehat u\|_2$ and $\|e^{5t/4}u\|_2$; the square of the latter equals $\pi^{7/2}M(U)$.

Use ordinary approximate identities on this profile. First translate it to the right by $2\varepsilon$, then convolve with $\rho_\varepsilon(t)=\varepsilon^{-1}\rho(t/\varepsilon)$, where $\rho$ is real, nonnegative, smooth, supported in $[-1,1]$ and has integral one. The result is smooth, supported in $[\varepsilon,\infty)$, and converges to $u$ in BOTH norms. Put $b(\eta)=\int\rho(s)e^{i\eta s}ds$, so $|b|\le1$ and $b(0)=1$. For the Gamma norm, with W231's unitary Fourier convention, the multiplier is $e^{2i\varepsilon\xi}b(\varepsilon\xi)$; dominated convergence applies. For the exponential norm it is the usual strong continuity of translations and approximate identities in that weighted $L^2$ space, with bounded costs on a fixed small translation range. This step moves the whole zero-extended profile; it does not discard a boundary jump.

At a fixed smoothing scale the profile is in ordinary $H^1(\mathbb R)$. Multiply it by a smooth cutoff equal to one on $[-R,R]$ and zero outside $[-2R,2R]$, and let $R\to\infty$. The cutoff converges in $H^1$, hence in the Gamma norm since $p(\xi)\le C(1+|\xi|^2)$; dominated convergence gives the exponential norm as well. A diagonal choice gives compact smooth $u_j$ supported strictly inside $(0,\infty)$ in both norms. Reality is preserved when $\mathbb F=\mathbb R$. This consumes the classical smoothing operations inside the actual theta-image domain, not a new standalone density theorem.

Convert $u_j$ back to $U_j\in C_c^\infty((\pi,\infty))$ and apply $\mathscr S$. Each inverse is finite on $x\ge\pi$, because $U_j$ has compact upper support. That finite formula also defines a smooth compact feature $f_j\in C_c^\infty((0,\infty))$ whose restriction is $\mathscr SU_j$. W324 gives $M(f_j-F)\to0$, and $\mathscr Tf_j=U_j$ gives $\mathcal P(f_j-F)\to0$. Consequently
$$
f_j\longrightarrow F\quad\text{in }\mathcal V_{\mathbb F},
\qquad
M(H)+\mathcal P(H)\le C\|H\|_X^2
\quad\text{on the owned compact/Gaussian difference class.}
\tag{W325}
$$
For the last inequality use the SAME $X$ as W255. It bounds $M(H)$ and $\mathcal N(H)^2$; W255 with the zero feature bounds $|\mathfrak E(H)|$ by $C\|H\|_X^2$. W317 then bounds $\mathcal P(H)=\mathfrak E(H)+\mathfrak J(H,H)$. The Gamma form and every debit therefore stay on the same difference feature. All norm and energy passages below use this graph norm, not just $L^2$ convergence.

### Reuse the finite-source approximation in every sufficiently late narrow window

For EVERY $F\in\mathcal V_{\mathbb F}$ and $\eta>0$ there are $A_*,C>0$ such that EVERY $A\ge A_*$ and EVERY $w>0$ admit an actual finite physical source of field $\mathbb F$, whose physical feature $G$ satisfies
$$
\operatorname{supp}\mu\subset[A,A+w),\qquad
\#\operatorname{supp}\mu\le\lceil Ce^{2A}\rceil,
\qquad \|G-F\|_{\mathcal V}<\eta.
\tag{W326}
$$
First fix one compact smooth $f_j$ from W325. Apply the ALREADY transported Poisson/deconflation approximation W235--W236 to this fixed feature, with $P=e^{2A}$. Its $X$ error tends to zero for every sufficiently large real $P$; W325 transfers that error to $\mathcal V$. If $f_j$ is supported below $M_j$, the degree is at most $PM_j$, hence the displayed site count. At each such $P$, the deconflation gap may be made arbitrarily small to put all poles $P+kh$ inside $[P,Pe^{2w})$ without changing the degree. The common start and count constant therefore do not depend on $w$; the gap and coefficients may. This is the existing approximation's parameter transport, not a repeated proof of its polynomial estimate. Complex targets use its linear extension, and real targets keep real coefficients.

For any fixed admitted $A_0$, the linear space of finite Gaussian features with physical sources on $[A_0,\infty)$ is thus dense in $\mathcal V$. Since W322's shifted form norm for each fixed $\lambda>0$ is equivalent to this graph norm, it is a form core for $q_\lambda$. W326 is stronger in source placement: each approximant can be put in any sufficiently late window of any positive width. It does NOT assert density within a single fixed window $[A,A+w)$, or a uniform start for all target vectors.

### Preserve the exact budget even at a saturated minimum

For $K>1$ define
$$
e_K^{\mathbb F}=\min\{\mathfrak E(F):F\in\mathcal V_{\mathbb F},\ \|F\|_2=1,\ M(F)\le K\}.
$$
For $\mathbb F=\mathbb C$ this is W321's $e_K$; the same compactness argument applies to the closed real subspace. To approximate a saturated vector with $M(F)=K$, choose a normalized $g\in C_c^\infty((\pi,\pi K^{1/6}))$ in the same field, orthogonal to $F$ in BOTH pairings
$\langle F,g\rangle_H$ and $\int(x/\pi)^6\overline Fg\,dx$.
Such a nonzero $g$ exists: three linearly independent smooth functions in this interval satisfy two homogeneous linear constraints. Its support gives $M(g)<K$. Thus
$$
F_t=\frac{F+tg}{\sqrt{1+t^2}},\qquad
\|F_t\|_2=1,\qquad
M(F_t)=\frac{K+t^2M(g)}{1+t^2}<K\quad(t\ne0),
\qquad F_t\to F\text{ in }\mathcal V.
\tag{W327}
$$
If $M(F)<K$, no perturbation is needed. Apply W326 only after fixing this strict slack, then normalize $G$ in $H$. Both the normalized moment and complete energy converge, so the actual sources eventually obey the ORIGINAL bound $M\le K$, not merely $K+\varepsilon$. The same construction works separately in the real and complex fields; it does not convexify one field into the other.

### Identify the completed minimum with the actual cofinal optimum

Let $n(A)$ be any positive integer schedule with $n(A)e^{-2A}\to\infty$. Define $m_{A,w,n(A)}^{\mathbb F}(K)$ as the infimum of $A Q_{\mathcal K_A^g}(\sigma)$ over ORIGINAL finite Gaussian sources of field $\mathbb F$ with support in $[A,A+w)$, at most $n(A)$ active sites, $Q_H=1$ and $Q_{6,A}\le K$. For EVERY $K>1$,
$$
\lim_{A\to\infty}\ \sup_{w>0}
\left|4\pi^3m_{A,w,n(A)}^{\mathbb F}(K)-e_K^{\mathbb F}\right|=0.
\tag{W328}
$$
The source classes are nonempty for all sufficiently large $A$, uniformly over $w>0$. For the lower bound use each source's ACTUAL normalized feature and W257: $M(\psi)=Q_{6,A}/Q_H$ and $4\pi^3 A Q_{\mathcal K_A^g}=\mathfrak E(\psi)\ge e_K^{\mathbb F}$. For the upper bound choose a completed minimizer, use W327 if its budget is saturated, and apply W326 at a fixed sufficiently small tolerance. Normalize the resulting original source by W257. For every large enough $A$, its count is at most $Ce^{2A}\le n(A)$, for EVERY $w>0$, its original moment is at most $K$, and its complete normalized energy is at most $e_K^{\mathbb F}+\eta$. The start and $C$ depend on $K$, the chosen accuracy and target, but not on $w$. Let the accuracy tend to zero. This proves the displayed uniform cofinal equality without interchanging independent extrema or claiming that any finite source attains the minimum. At $K=1$ the normalized feasible set is empty, as before.

The same core also realizes W322's confined lowest level. Let $\lambda_0^{\mathbb F}(\lambda)$ be the normalized minimum of $q_\lambda$ in the indicated field, and let $r_{A,w,n(A)}^{\mathbb F}(\lambda)$ be the original-source infimum of
$A Q_{\mathcal K_A^g}+\lambda Q_{6,A}/(4\pi^3)$ with $Q_H=1$ and the same support/count constraints, without a moment cap. Then for EACH fixed $\lambda>0$,
$$
\lim_{A\to\infty}\ \sup_{w>0}
\left|4\pi^3r_{A,w,n(A)}^{\mathbb F}(\lambda)
-\lambda_0^{\mathbb F}(\lambda)\right|=0.
\tag{W329}
$$
Use W326 on a confined lowest vector and the SAME exact W257 normalization; the lower bound holds for every source. The real minimum exists by restriction of the same real-coefficient closed form and compact embedding. For $\mathbb F=\mathbb C$ this is precisely W322's lowest level. There is no uniformity claim as $\lambda\downarrow0$. In particular, a negative completed confined level would give genuinely negative original finite sources in every sufficiently late narrow window; it cannot be dismissed solely as an added-completion direction. No such negative level is exhibited here.

W324--W329 close the source-realization gap for the specified completed forms and their EXACT moment-budget minima. The completed minimizer still need not itself be finite, and no sign for $e_K^{\mathbb F}$ or $\lambda_0^{\mathbb F}(\lambda)$ has been established. These source correspondences supply neither W258's vanishing negative allowance nor unrestricted complete positivity. Classical Möbius inversion, approximate identities, the published polynomial approximation and closed-form facts are reused; the additional content is their joint full-Gamma/moment transport back to the original sources, with exact budgets, fields and cofinal counts. This is paper mathematics without Lean/kernel certification, numerical experiments, exhaustive literature coverage or a priority claim.

## Quantitative recovery of an entire fixed-budget energy sublevel

W326 gives a start and count constant for each target separately. Here the complete-energy upper recovery can be made quantitative and uniform over the ENTIRE normalized fixed-budget bounded-energy class. This is one-sided energy recovery, not uniform approximation in the full Gamma graph norm. The quantitative ingredients are an actual half-line Möbius commutator and a slow logarithmic cutoff; the qualitative compactness, form core and polynomial approximation are reused.

Keep the SAME $\mathcal V_{\mathbb F}$, $\mathcal P$, complete $\mathfrak J$, $\mathfrak E=\mathcal P-\mathfrak J$ and original W257 normalization, separately for $\mathbb F=\mathbb R,\mathbb C$. Constants below are universal after fixing these owned norms and smooth scalar cutoffs. They are not numerical constants or an efficient certificate bound. For $K>1$, $B\in\mathbb R$ and $0<\eta\le1$ put
$$
L=2+K+B_++\eta^{-1}+(K-1)^{-1}.
$$
There is a universal $C>0$ such that EVERY $F\in\mathcal V_{\mathbb F}$ with $\|F\|_2=1$, $M(F)\le K$, $\mathfrak E(F)\le B$, EVERY $A\ge CL^{100}$ and EVERY $w>0$ admit an ORIGINAL finite Gaussian source $\sigma$ of the SAME field, whose actual normalized feature $\psi$ satisfies
$$
\begin{gathered}
\operatorname{supp}\sigma\subset[A,A+w),\qquad
\#\operatorname{supp}\sigma\le
\left\lceil e^{CL^{100}}e^{2A}\right\rceil,\\
Q_H(\sigma)=1,\qquad Q_{6,A}(\sigma)=M(\psi)\le K,\\
\mathcal N(\psi-F)\le\eta,\qquad
4\pi^3A Q_{\mathcal K_A^g}(\sigma)
=\mathfrak E(\psi)\le\mathfrak E(F)+\eta.
\end{gathered}
\tag{W330}
$$
Neither the common start nor the count bound depends on the vector or on $w$. Gaps and coefficients may depend on all these data and are uncontrolled. The exponent $100$ is a deliberately nonsharp universal choice. This does not establish any sign of the completed or original optimum.

### A Gamma-decreasing filter with a controlled moment cost

First work on $M(F)+\mathcal P(F)\le D$, $D\ge1$. Put $U=\mathscr TF$ and use W324's zero-extended profile $u(t)=(\pi e^t)^{9/4}U(\pi e^t)$. Let $\rho$ be real, nonnegative, smooth, supported in $[-1,1]$ and of integral one. For $0<h<e^{-2}$ set $r=\log(1/h)$ and
$$
u_h(t)=\int_{-1}^1\rho(s)u(t-2h-hs)\,ds.
$$
Let $U_h$ be its physical feature and $F_h=\mathscr SU_h$, using the ACTUAL inverse W324. With $b(\xi)=\int\rho(s)e^{i\xi s}ds$, the profile multiplier is $e^{2ih\xi}b(h\xi)$, whose modulus is at most one. Thus
$$
\begin{aligned}
\mathcal P(F_h)&\le\mathcal P(F),\\
\mathcal N(F_h-F)&\le C\sqrt D\,r^{-1/5},\\
\mathfrak E(F_h)&\le\mathfrak E(F)+CD r^{-1/5},\\
\sqrt{M(F_h)}&\le e^{Ch}\sqrt{M(F)}
   +C\sqrt D\,r^{-2/5}.
\end{aligned}
\tag{W331}
$$
In particular the filter pays the FULL Gamma form, with every debit still evaluated on the same reconstructed feature. It need not preserve the original high-frequency Gamma mass.

Here are the rate-producing estimates. A frequency split at $R=h^{-1/2}$, using $|e^{2ih\xi}b(h\xi)-1|\le Ch|\xi|$ at low frequency and $p(\xi)\ge c\log(2+|\xi|)$ at high frequency, gives
$\|U_h-U\|_W^2\le CD/r$. Both inputs are bounded in $H_6$. Define $\|G\|_{H_5}^2=\int_\pi^\infty(x/\pi)^5|G|^2dx$. Interpolating physical exponents $7/2$ and $6$ to $5$ gives
$\|U_h-U\|_{H_5}\le C\sqrt D\,r^{-1/5}$. A single term $n^4G(n^2x)$ has $H_5$ norm at most $n^{-2}\|G\|_{H_5}$, so $\mathscr S$ is bounded there by $\zeta(2)$. Also $\mathcal N(G)\le C\|G\|_{H_5}$. This proves the second line, without claiming a bounded inverse in $W$. W317's complete debit bound proves the third line from the first two.

For the last line set $v=e^{5t/4}u$, so $\|v\|_2=\pi^{7/4}\sqrt{M(U)}$. In these moment-normalized coordinates the inverse is
$S_6v(t)=\sum_{n\ge1}\mu(n)n^{-3}v(t+2\log n)$ on $t\ge0$. Let $R_a$ be right translation with zero extension. For $0<a<\log4$ the commutator $[S_6,R_a]v$ is supported on $[0,a)$; only $n\ge2$ occur. The full Gamma bound gives the uniform small-interval estimate
$$
\int_I|u(t)|^2dt\le
\frac{C\mathcal P(F)}{\log(1/a)}\quad (|I|=a,\ 0<a<e^{-1}).
$$
Indeed split at $a^{-1/2}$: the low-frequency contribution is at most $Ca^{1/2}\|u\|_2^2$, and the high-frequency contribution is at most $C\mathcal P(F)/\log(1/a)$. For $h\le a\le3h$ and $n\le N$, undoing the exponential weight in the boundary strip changes $n^{-3}$ to at most $Cn^{-1/2}$. Triangle inequality therefore bounds this partial commutator by $C\sqrt{DN/r}$. The remaining terms have norm at most $C\sqrt D N^{-2}$, by their $n^{-3}$ operator tail. Taking $N$ comparable to $r^{1/5}$ yields
$$
\|[S_6,R_a]v\|_2\le C\sqrt D\,r^{-2/5}
\quad(h\le a\le3h).
\tag{W332}
$$
The weighted filter is the average of $e^{5a/4}R_a$ over these $a$. Commuting $S_6$ through this average and using W332 proves W331's moment bound. For the fixed bounded initial range of $r$, enlarge $C$; the displayed small-interval argument is needed only for large $r$. A mere use of $\|\mathscr S\|\|\mathscr T\|$ would leave a fixed budget inflation and would not prove this bound.

### Cut off slowly in logarithmic position

Choose $0\le\chi\le1$ smooth, equal to one on $(-\infty,1]$ and zero on $[2,\infty)$; put $\chi_T(t)=\chi(t/T)$, $T\ge1$. Let $U_{h,T}$ have profile $\chi_Tu_h$ and put $F_{h,T}=\mathscr SU_{h,T}$. Then
$$
\begin{aligned}
\sqrt{M(F_{h,T})}&\le\sqrt{M(F_h)}+C\sqrt D/T,\\
\mathcal N(F_{h,T}-F_h)&\le C\sqrt D e^{-T/2},\\
\mathfrak E(F_{h,T})&\le\mathfrak E(F_h)
   +CDh^{-2}e^{-T/2}.
\end{aligned}
\tag{W333}
$$
For the moment, the Lipschitz cutoff gives
$\|[S_6,\chi_T]v_h\|_2\le CT^{-1}\sum_{n\ge1}|\mu(n)|n^{-3}\log n\,\|v_h\|_2\le C\sqrt D/T$.
The multiplier $\chi_T$ is a contraction; no uniform moment tail tightness is assumed. For the second line use the $H_5$ inverse and compare its exponential weight $e^{3t/2}$ with the moment weight $e^{5t/2}$ on $t\ge T$.

For the FULL Gamma estimate use the smoothing derivative bound
$\|e^{5t/4}u_h'\|_2\le Ch^{-1}\sqrt D$. With $d=(\chi_T-1)u_h$, its $H^1$ norm is at most $C\sqrt D h^{-1}e^{-5T/4}$, so $\mathcal P(d)\le CDh^{-2}e^{-5T/2}$, where $\mathcal P(d)$ denotes the same Fourier profile norm. Cauchy--Schwarz in that norm bounds its cross term against $u_h$ by $CDh^{-1}e^{-5T/4}$. W317 and the second line bound the COMPLETE debit change by $CD e^{-T/2}$. These three terms are bounded by the last line of W333. Thus the cutoff controls the whole energy; it does not localize only a favorable Gamma channel.

The compact theta image is smooth and supported between $\pi e^h$ and $R=\pi e^{2T}$. Its W324 inverse on $x\ge\pi$ is the finite sum over $n\le\lceil e^T\rceil$. Use that SAME finite sum on $x>0$ to obtain a compact smooth extension $f_{h,T}$. It vanishes below a positive multiple of $e^{-2T}$ and above $R$. Since $\|u_h^{(j)}\|_\infty\le C_j\sqrt D h^{-j-1/2}$, differentiation of the finite inverse gives
$$
\|f_{h,T}^{(k)}\|_\infty
\le C_k\sqrt D\,h^{-k-1/2}e^{(5+2k)T},\qquad
C_{f_{h,T}}\le C\sqrt D\,h^{-7/2}e^{33T}.
\tag{W334}
$$
The last constant is precisely the owned Poisson constant from W235, bounded through $(1+x)^{10}(xf''_{h,T})'$ on $x\le R$. It is not a new polynomial approximation claim.

### Create budget slack uniformly before filtering

For the normalized class in W330, W317 gives $\mathcal P(F)\le B_++CK$. Set
$D_0=1+K+B_++(K-1)^{-2}\le CL^2$.
Choose three fixed disjoint smooth bump shapes rescaled into an interval just above $\pi$ of length $c\min(1,K-1)$, with $c$ a sufficiently small universal constant. Every point in this interval satisfies $(x/\pi)^6\le(K+1)/2$. Normalize the shapes in $H$. In their three-dimensional span choose a unit $g_F$ orthogonal to $F$ in BOTH the $H$ and moment pairings, over the SAME field. Two homogeneous linear constraints leave a nonzero choice. The uniform derivative bounds of this span and W325 give
$M(g_F)\le(K+1)/2$ and $\mathcal P(g_F)\le C[1+(K-1)^{-2}]$.

For $t=c_1\eta/D_0$ with fixed sufficiently small $c_1>0$, put $F^\circ=(F+tg_F)/\sqrt{1+t^2}$. The same two orthogonalities used in W327 now give quantitative, uniform slack:
$$
\begin{gathered}
\|F^\circ\|_2=1,\qquad
M(F^\circ)\le K-s,\qquad
s\ge c\eta^2(K-1)/D_0^2\ge cL^{-7},\\
M(F^\circ)+\mathcal P(F^\circ)\le CD_0,\qquad
\mathcal N(F^\circ-F)\le\eta/10,\qquad
\mathfrak E(F^\circ)\le\mathfrak E(F)+\eta/10.
\end{gathered}
\tag{W335}
$$
The energy bound uses polarization: both the Gamma cross term and W317's full debit cross term are at most $CD_0$. This construction applies whether or not $M(F)=K$ and keeps real and complex constraints separate.

Apply W331--W334 to $F^\circ$, with $D=CD_0$, and choose
$r=C_1L^{100}$, $h=e^{-r}$, $T=8r+1$. The $\mathcal N$ filter error is at most $CL^{-19}$, its squared-moment increase at most $CL^{-38}$, and the cutoff moment increase at most $CL^{-98}$, after adjusting universal constants. Its energy increase is at most $CL^{-18}+Ce^{-r}$. In particular the physical feature $f=f_{h,T}$ has moment at most $K-3s/4$; its norm differs from one by at most $CL^{-19}$. These bounds, including the norm error multiplied by $K$, are smaller than the slack $s\ge cL^{-7}$ at a sufficiently large universal $C_1$. Also $|\mathfrak E(f)|\le CD_0$, so the energy change from final normalization is controlled.

Now consume W235--W236 and W325 without repeating their approximation proofs. At $P=e^{2A}$, W334 gives
$$
\|G-f\|_{\mathcal V}\le C\|G-f\|_X
\le e^{C_2L^{100}}e^{-2A},\qquad
\#\operatorname{supp}\sigma\le
\left\lceil e^{C_2L^{100}}e^{2A}\right\rceil.
\tag{W336}
$$
Here $G$ is an actual finite Gaussian physical feature: choose the deconflation gap small enough to make its additional $X$ error no larger than the Poisson bound and put every source in $[A,A+w)$. The support upper bound $R$ pays the degree, uniformly over $F$. For $A\ge C_3L^{100}$, with $C_3$ sufficiently large, the graph error in W336 and the preceding $\mathcal N$ error have total effect on the squared normalization norm less than $s/(4K)$; the additional squared-moment error is less than $s/4$. Consequently normalizing $G$ to $\psi=G/\|G\|_2$ leaves $M(\psi)\le K$. The complete-energy changes in W335--W336, including normalization, total at most $\eta$, and the $\mathcal N$ errors total at most $\eta$. W257's exact return proves W330. Only the one-sided inequality for energy was used; there is no asserted uniform graph-norm approximation to the original $F$.

### A quantitative comparison for the original optimum

This uniform recovery has a consumer in W328's ACTUAL constrained optimum. A unit smooth bump supported in the interval used above has $M<K$ and energy at most $B_*(K)=C_0[1+(K-1)^{-2}]$, for a fixed sufficiently large $C_0$. Hence the completed minimum $e_K^{\mathbb F}\le B_*(K)$. Set
$L_*=2+K+B_*(K)+\eta^{-1}+(K-1)^{-1}$.
For EVERY $0<\eta\le1$, $A\ge CL_*^{100}$, $w>0$ and integer site allowance $n\ge\lceil e^{CL_*^{100}}e^{2A}\rceil$, the original infimum defined in W328 obeys
$$
0\le4\pi^3m_{A,w,n}^{\mathbb F}(K)-e_K^{\mathbb F}\le\eta.
\tag{W337}
$$
The lower bound is the existing original-source normalization, and the upper bound applies W330 to a completed minimizer with $B=B_*(K)$. The additional content is the common quantitative start/count, not another existence or spectral criterion. More generally if a member of the ENTIRE class has $\mathfrak E(F)\le-\Delta$, taking $\eta\le\min(1,\Delta/2)$ gives an original source with $A Q_{\mathcal K_A^g}\le-\Delta/(8\pi^3)$ at these same uniform bounds. No negative member is exhibited.

The estimate does not show that $e_K^{\mathbb F}$ is nonnegative, identify the real and complex minima, or reduce the count constant to W228's positive fixed fraction of $e^{2A}$. It therefore does not prove W258, unrestricted complete positivity, full RH or strict Robin for EVERY integer $n>5040$. Classical smoothing and the already cited polynomial approximation are reused; the joint quantitative inverse-boundary/cutoff estimates and their exact-budget source transport are repository-derived, without a priority claim. Bounded bibliography retrieval is not exhaustive literature coverage. This is paper mathematics without Lean/kernel certification or scientific execution.

## Retain a Gamma fraction in the actual complete prime-power debit

The [existing higher-prime-power budget](broadbent2026mertens.md#retaining-a-gamma-fraction-by-the-classical-stechkin-comparison), equation (15), supplies the classical Stechkin comparison on arbitrary compact smooth tests. It is reused. Its application to W317 needs a further interface: the actual arithmetic test is an even extension of the half-line $B$ image, whereas the original positive Gamma form uses the zero-extended theta image WITHOUT $B$. A factor-two bound would spend the available reserve. The following comparison pays this interface with a support-independent bounded error and consumes it in a lower bound for the SAME complete physical form.

Keep W317's $\mathcal V$, $\mathcal P$ and complete $\mathfrak E$. For $F\in\mathcal V$ put $U=\mathscr TF$, retain its zero-extended profile $u=u_F$, and set
$$
S(F)=\|u\|_2^2=\|U\|_W^2,\qquad
b(t)=u(t)-\frac32\int_0^\infty e^{-5s/4}u(t+s)ds\quad(t\ge0),
\qquad g_F(r)=b(2|r|).
$$
Here $b(t)=(\pi e^t)^{9/4}BU(\pi e^t)$ is the ACTUAL $B$ image, not an independently chosen arithmetic profile. Write
$$
R_g(s)=\Re\int_{\mathbb R}g(r)\overline{g(r-s)}dr,\qquad
T_1(g)=2\sum_p\frac{\log p}{\sqrt p}R_g(\log p),
\qquad \alpha=\frac2{\sqrt\pi},\quad\kappa_S=\frac1{\sqrt5}.
$$
Let $T_{\ge2}(g)$ denote the corresponding sum over $p^j$, $j\ge2$, with coefficients $(\log p)p^{-j/2}$. Reuse the shifted energy $E_*(g)$ and the nonnegative $\mathcal D_{\rm odd}(g)$ and $\mathcal J(g)$ of equations (8), (15) in the cited application. Its bounded rational-frequency energy $\mathcal J$ is distinct from W317's complete debit $\mathfrak J$.

For a universal $C$, depending only on the fixed Gamma shift of W317, EVERY $F\in\mathcal V$ satisfies
$$
\|g_F\|_2^2\le S(F),\qquad
\left|E_*(g_F)-\frac{\mathcal P(F)}\alpha\right|\le CS(F).
\tag{W338}
$$
Its SAME complete physical energy has the lower bound
$$
\mathfrak E(F)\ge
\kappa_S\mathcal P(F)-\alpha T_1(g_F)
-\frac\alpha2\left|\int_{\mathbb R}g_F\right|^2-CS(F)
+\alpha\bigl[\mathcal D_{\rm odd}(g_F)+\mathcal J(g_F)\bigr].
\tag{W339}
$$
There is no support, sign, mean, coefficient, source-count or moment-budget-size restriction within $\mathcal V$. The primary-prime correlation and mean terms remain explicit and uncontrolled against the retained reserve. Thus W339 is an all-source estimate, not positivity of $\mathfrak E$, a positive source subclass or another RH criterion.

### Pair the actual Toeplitz and Hankel channels before applying the supplier

Initially take $F\in C_c^\infty((\pi,\infty))$. Its $u$ and $b$ are smooth on the closed half-line and compact there. The even $g_F$ belongs to $H^1$, though it need not be smooth at zero. Splitting its correlation integral at $0$ and $s$ gives, for $s\ge0$,
$$
2R_{g_F}(s)=
2\Re\int_0^\infty\overline{b(t)}b(t+2s)dt
+\int_0^{2s}\overline{b(t)}b(2s-t)dt.
$$
The second integral is real by reflection. W249/W284's ENTIRE prime Toeplitz-plus-Hankel pairing is consequently
$\langle b,(C+C^*+H)b\rangle=T_1(g_F)+T_{\ge2}(g_F)$. The actual energy therefore has the identity
$$
\mathfrak E(F)=\mathcal P(F)
-\alpha[T_1(g_F)+T_{\ge2}(g_F)]-\mathcal B_0(F),
\qquad |\mathcal B_0(F)|\le CS(F).
\tag{W340}
$$
The remainder $\mathcal B_0$ retains BOTH folded-model channels, W247's rank-two cutoff and the fixed Gamma shift. Their $W$ bounds are W232/W247 and the right Hardy interface used in W317. None is discarded or counted as a separately positive reserve. Every prime power, including the first prime $2$, has its original coefficient.

### Compare the full logarithmic forms with a bounded boundary cost

Put $k=5/4$, $c=3/2$, $r_0=1/4$. On the full line let
$$
(B_{\rm full}u)(t)=u(t)-c\int_0^\infty e^{-ks}u(t+s)ds.
$$
Its Fourier multiplier has squared modulus
$|h(\xi)|^2=(\xi^2+r_0^2)/(\xi^2+k^2)\le1$.
Let $v=\mathbf1_{t\ge0}b$ and $w=B_{\rm full}u-v$. Then
$$
w(t)=-cA_ue^{kt}\mathbf1_{t<0},\qquad
A_u=\int_0^\infty e^{-ks}u(s)ds,\qquad
|A_u|^2\le\frac{S(F)}{2k}.
$$
Thus $\|b\|_2\le\|u\|_2$; the scaling and even extension defining $g_F$ preserve this norm exactly.

Use the nonnegative digamma-difference form $\mathcal A$ with multiplier
$a(\xi)=\Re\operatorname{digamma}(k+i\xi)-\operatorname{digamma}(k)$.
The classical [digamma integral, DLMF 5.9.16](https://dlmf.nist.gov/5.9.E16), gives
$$
a(\xi)=\int_0^\infty K(s)(1-\cos(\xi s))ds,
\qquad K(s)=\frac{e^{-ks}}{1-e^{-s}}\le\frac1s.
$$
For profiles supported on opposite half-lines, the off-diagonal pairing of $\mathcal A$ is minus one half of the Hankel kernel $K(s+t)$. The classical Carleman inequality used in W176--W177 bounds its modulus by $\pi/2$ times the product of the $L^2$ norms. Also $\mathcal A(w)\le C|A_u|^2$: the Fourier density of $e^{kt}\mathbf1_{t<0}$ is a constant times $(k^2+\xi^2)^{-1}$, and $a(\xi)=O(\log(2+|\xi|))$. Polarization with the ACTUAL $w$ gives
$$
|\mathcal A(v)-\mathcal A(B_{\rm full}u)|\le CS(F).
$$
To pay even extension without a factor two, put $z=(v+v(-\cdot))/\sqrt2$. Reflection invariance and the SAME off-diagonal kernel give
$$
\mathcal A(z)=\mathcal A(v)-\frac12
\int_0^\infty\int_0^\infty K(s+t)\overline{b(s)}b(t)dsdt,
\qquad |\mathcal A(z)-\mathcal A(v)|\le CS(F).
$$
The unitary scaling $g_F(r)=\sqrt2z(2r)$ yields $E_*(g_F)=\mathcal A(z)$, with the supplier's exact multiplier
$\Re\operatorname{digamma}(5/4+i\tau/2)-\operatorname{digamma}(5/4)$.
Finally digamma recurrence gives
$$
\begin{aligned}
|h(\xi)|^2a(\xi)
={}&|h(\xi)|^2
 [\Re\operatorname{digamma}(1/4+i\xi)-\log\pi]\\
&+[\log\pi-\operatorname{digamma}(5/4)]|h(\xi)|^2
+\frac{1/4}{\xi^2+25/16}.
\end{aligned}
$$
The first term is W317's unshifted $m_\Gamma/\alpha$; the two remaining multipliers and W317's fixed Gamma shift are bounded. Hence
$|\mathcal A(B_{\rm full}u)-\mathcal P(F)/\alpha|\le CS(F)$.
This proves W338 with the entire logarithmic form intact. No Fourier truncation, derivative replacement for Gamma, independently optimized profiles or loss proportional to $\mathcal P$ is used.

### Consume the signed higher-power estimate on this exact test

Let $\kappa_0=-\gamma+C_{\rm odd}$ and $d_\xi$ have their existing supplier meanings, distinct from $\kappa_S$. Its equation (15) states
$$
\begin{aligned}
T_{\ge2}(g)\le{}&\frac12\left|\int g\right|^2
+(2\kappa_0+d_\xi+2)\|g\|_2^2
+(1-\kappa_S)E_*(g)\\
&-\mathcal D_{\rm odd}(g)-\mathcal J(g).
\end{aligned}
$$
On the compact core, smooth the even $H^1$ function $g_F$ in $H^1$ with a common bounded support. The finite prime correlations, mean, shifted energy and both bounded nonnegative energies converge. The compact-smooth supplier therefore applies to this actual $g_F$. Insert it into W340, use the UPPER side of W338 with its exact leading coefficient, and absorb only bounded multiples of $S(F)$. This proves W339. Both retained nonnegative energies belong to the SAME $g_F$ as the primary-prime and mean terms.

For general $F\in\mathcal V$, use W324's existing joint full-Gamma/moment core. The theta transform is bounded in $H_6$, since its $n$th dilation has norm $n^{-3}$ and $\sum n^{-3}<\infty$. Thus $u$ has an exponentially weighted $L^2$ bound from $M(F)$; $b$ and $g_F$ have finite $L^1$ norms, and their means pass under the same core approximation. W338 applied to differences gives convergence of $g_F$ in the shifted logarithmic form. W313--W314 apply also to the primary-prime and higher-power SUBSUMS, so each arithmetic pairing passes continuously in $\mathcal N$. The two retained nonnegative energies are $L^2$-bounded. W340's bounded remainder and W317's full form pass under the same graph approximation. This proves W338--W340 on the entire specified $\mathcal V$.

For an original finite Gaussian source normalized by $Q_H(\sigma)=1$, use W257 once: with $\psi=F/\|F\|_H$, the right side of W339 evaluated at $\psi$, divided by $4\pi^3$, bounds its original $A Q_{\mathcal K_A^g}$ from below. EVERY fixed $K>1$ and every such source with $Q_{6,A}\le K$ are included at W257's admitted start; no condition on the remaining primary-prime/mean term is added.

The Gamma fraction is the existing Stechkin supplier's fraction. The additional content is the actual half-line $B$/even-extension comparison with a bounded error independent of support, and its complete-source consumer W339. W317's complete-debit bound remains independently available. The primary-prime and mean terms have not been controlled against the retained reserve, and neither constrained optimum is shown nonnegative. This is paper mathematics without numerical/scientific execution, Lean/kernel certification, exhaustive bibliography or a worldwide-priority claim.

## An arbitrarily large Gamma reserve after centering higher prime powers

The fixed Stechkin reserve in W339 can be strengthened by reusing an existing unconditional one-line estimate. [Hiary--Leong--Yang, *Explicit bounds for the Riemann zeta-function on the 1-line*, arXiv:2306.13289v3, Theorem 2](https://arxiv.org/html/2306.13289v3#Thmtheorem2), at $\sigma=1$, gives
$$
\left|\frac{\zeta'}{\zeta}(1+it)\right|
\le154.5\,\frac{\log t}{\log\log t}\qquad(t\ge500).
$$
Only its consequence $\zeta'/\zeta(1+it)=o(\log|t|)$ is used; negative heights follow by conjugation. This classical supplier is cited rather than reproved. [Leong, arXiv:2405.04869v5, introduction and the paragraph before Lemma 3](https://arxiv.org/html/2405.04869v5), identifies two gaps in older Trudgian estimates: a factor $1/c$ and an equal-log-exponent restriction. In the selected supplier, the local proof locators are §6, Lemma 4, footnote 7, which explicitly uses equal logarithmic exponents, and §6.1, the displayed choices of $A_2$ and $\lambda_2$, which retain the full $1/d$ term. No older erroneous constant is imported here. The published theorem is an external input; its complete proof and numerical constants are not independently certified.

Keep the angular Fourier convention and every definition of the [existing higher-power account](broadbent2026mertens.md#the-actual-even-power-boundary-pairing). To avoid confusing its regular zeta function with a physical feature, denote it here by
$$
F_{\rm reg}(s)=-\frac{\zeta'}{\zeta}(s)-\frac1{s-1},\qquad
F_{\rm reg}(1)=-\gamma.
$$
In particular the pole has already contributed the separate rank-one term $\tfrac12|\int g|^2$ in that account; it is not part of the multiplier below. For $g\in C_c^\infty(\mathbb R;\mathbb C)$ put
$$
\epsilon(g)=T_{\ge2}(g)-\frac12\left|\int g\right|^2
-2\kappa_0\|g\|_2^2,\qquad \kappa_0=-\gamma+C_{\rm odd}.
$$
For EVERY $0<\delta<1$ there is a finite $C_\delta$, independent of $g$, its support, mean and coefficients, such that
$$
\begin{aligned}
|\epsilon(g)|&\le\delta E_*(g)+C_\delta\|g\|_2^2,\\
\mathcal Z(g)&\ge(1-\delta)E_*(g)-C_\delta\|g\|_2^2.
\end{aligned}
\tag{W341}
$$
Here $\mathcal Z$, $\mathcal D_{\rm odd}$ and $\mathcal J$ are the SAME nonnegative forms as equation (8) of the cited account, and $\mathcal J$ is still distinct from the complete debit $\mathfrak J$.

Indeed its exact multiplier formula (7) is
$$
m_\epsilon(\tau)=2\Re F_{\rm reg}(1+2i\tau)
+2\Re O(\tau)-2\kappa_0.
$$
For $\tau\ne0$, $1/(2i\tau)$ has zero real part. The supplier therefore gives $\Re F_{\rm reg}(1+2i\tau)=o(\log|\tau|)$ at infinity. The function $F_{\rm reg}$ is continuous at one and on the zero-free line, so this real multiplier is bounded on every compact frequency interval. The absolutely convergent odd-power series $O$ is bounded. By the already used digamma asymptotic,
$$
a_*(\tau)=\Re\operatorname{digamma}(5/4+i\tau/2)
-\operatorname{digamma}(5/4)\sim\log|\tau|.
$$
Thus for each fixed $\delta$ a single compact-frequency split gives
$|m_\epsilon(\tau)|\le\delta a_*(\tau)+C_\delta$ at EVERY real frequency. Pair it with $|\widehat g|^2d\tau/(2\pi)$ to obtain the first line of W341. Equation (8), namely
$\mathcal Z=E_*-\epsilon+d_\xi\|g\|_2^2-\mathcal D_{\rm odd}-\mathcal J$, gives its second line because both subtracted energies are bounded by $C\|g\|_2^2$. Using that second line back in the SAME exact identity preserves the useful upper estimate
$$
\epsilon(g)\le\delta E_*(g)+C_\delta\|g\|_2^2
-\mathcal D_{\rm odd}(g)-\mathcal J(g).
$$
These are applications of the existing scalar supplier and residual identity, not new zero-free-region or logarithmic-derivative results.

### Consume the small relative expense in the entire actual form

Use the actual $u_F$, $b=Bu_F$, $g_F(r)=b(2|r|)$, $S(F)$ and $\alpha=2/\sqrt\pi$ of W338--W340. Their bounded-error Gamma comparison is reused without modification. EVERY $F\in\mathcal V$ satisfies, for the SAME $g_F$ and each fixed $0<\delta<1$,
$$
\left|\mathfrak E(F)-\mathcal P(F)+\alpha T_1(g_F)
+\frac\alpha2\left|\int g_F\right|^2\right|
\le\delta\mathcal P(F)+C_\delta S(F).
\tag{W342}
$$
The complete lower estimate can retain both independently nonnegative energies:
$$
\begin{aligned}
\mathfrak E(F)\ge{}&(1-\delta)\mathcal P(F)-\alpha T_1(g_F)
-\frac\alpha2\left|\int g_F\right|^2-C_\delta S(F)\\
&+\alpha\bigl[\mathcal D_{\rm odd}(g_F)+\mathcal J(g_F)\bigr].
\end{aligned}
\tag{W343}
$$
The constants do not depend on support, coefficients, source count or moment-budget size. They may grow as $\delta\downarrow0$. No claim with $\delta=0$ or a uniform $C_\delta$ is made.

For the proof, W340 gives the exact centered difference in W342 as
$$
-\alpha\epsilon(g_F)-2\alpha\kappa_0\|g_F\|_2^2-\mathcal B_0(F).
$$
Apply W341 and the UPPER side of W338, with $\|g_F\|_2^2\le S(F)$ and $|\mathcal B_0(F)|\le CS(F)$. This proves W342. Use instead the refined upper estimate for $\epsilon$ to obtain W343. In particular BOTH folded-model channels, the rank-two cutoff and fixed Gamma shift remain paid in $\mathcal B_0$; none is dropped or counted as a positive reserve. The primary-prime and mean terms remain the original ones on the SAME actual test.

On the compact physical core the actual even test is in $H^1$ and compactly supported, so the same smoothing passage already used for W339 applies. For all of $\mathcal V$, reuse W324's joint full-Gamma/moment core and the continuity arguments after W340. W338 on differences gives shifted-energy convergence; the mean, both arithmetic subsums, the complete form and the two bounded nonnegative energies pass under that SAME approximation. This establishes W342--W343 on the entire domain without an extra sign, parity, frequency, support or budget restriction.

For an ORIGINAL finite Gaussian source normalized by $Q_H(\sigma)=1$, W257 again applies once: evaluate the right side of W343 at its actual $\psi=F/\|F\|_H$ and divide by $4\pi^3$ to bound $A Q_{\mathcal K_A^g}$ from below. This includes EVERY fixed $K>1$ and every original source with $Q_{6,A}\le K$ at its admitted start.

The additional application is the infinitesimal FULL-Gamma expense of the centered higher-power term and its two-sided, actual-source consumer W342, with W343 retaining any fixed fraction $1-\delta$. W338's half-line interface, the pole-continuum pairing, the classical scalar estimate and the existing core are reused. This is a repository synthesis without a priority claim. The low-frequency allowance $C_\delta S$ and the SAME-source primary-prime/mean terms still need joint signed control; W342 does not make either constrained minimum nonnegative. This is paper mathematics without numerical/scientific execution or Lean/kernel certification.

## Extract real sources without changing the original moment budget

The real and complex problems in W328--W329 and W337 have so far been kept separate. A classical rank-one decomposition identifies their values, even at each fixed original source count and window. It suffices to preserve the moment and improve the COMPLETE energy; there is no need to preserve each prime, Gamma or folded contribution separately.

The supplier is Sturm--Zhang, *On Cones of Nonnegative Quadratic Functions*, [Mathematics of Operations Research 28 (2003), 246--267, DOI 10.1287/moor.28.2.246.14485](https://doi.org/10.1287/moor.28.2.246.14485). The exact statement used here is Proposition 4, section 5.2, printed p.18 of the [author working paper, CentER Discussion Paper 2001-26](https://pure.uvt.nl/ws/portalfiles/portal/538603/26.pdf). It says that, for a real positive semidefinite matrix $X$ of rank $r$ and a real symmetric matrix $Q$, $Q\mathbin\bullet X=0$ is equivalent to a decomposition $X=\sum_{j=1}^r z_jz_j^T$ with $z_j^TQz_j=0$ for every $j$. Here $Q\mathbin\bullet X=\operatorname{tr}(QX)$. This result is reused, not reproved; the proposition number refers to the specified working-paper version.

### Balance the actual moment before choosing a real component

Fix ANY admitted $A$, $w>0$, and finite list of distinct physical sites in $[A,A+w)$. In their original coefficient coordinates write the three actual quadratic forms as
$$
Q_H(\sigma_c)=c^*\mathbf Hc,\qquad
Q_{6,A}(\sigma_c)=c^*\mathbf Mc,\qquad
A Q_{\mathcal K_A^g}(\sigma_c)=c^*\mathbf Lc.
$$
The matrices are real symmetric: the original Gaussian weights and kernels are real, as is the physical feature map in W257. The last matrix is the COMPLETE actual kernel, including both folded channels and their correction; it is not a selected prime or model form. Also $\mathbf H\succeq0$. If a real coefficient vector has zero $\mathbf H$ form, W257 makes its actual physical feature zero in $L^2(\pi,\infty)$, so its moment and complete energy are both zero. This handles any null directions without a strict-positive-definiteness assumption.

For EVERY complex source $\sigma_c$ on these sites with $Q_H(\sigma_c)=1$, there is a real source $\sigma_d$ using only the SAME sites such that
$$
\begin{aligned}
Q_H(\sigma_d)&=1,\\
Q_{6,A}(\sigma_d)&=Q_{6,A}(\sigma_c),\\
A Q_{\mathcal K_A^g}(\sigma_d)&\le A Q_{\mathcal K_A^g}(\sigma_c).
\end{aligned}
\tag{W344}
$$
Zero coefficients may be removed, so the active count cannot increase. Arbitrary positive and negative real coefficients remain allowed. Neither a coefficient bound nor a stable numerical extraction is asserted.

To apply the supplier, put $c=x+iy$, $X=xx^T+yy^T$, and $m=c^*\mathbf Mc$. Every real symmetric matrix $D$ satisfies $D\mathbin\bullet X=c^*Dc$. Hence
$$
\mathbf H\mathbin\bullet X=1,\qquad
(\mathbf M-m\mathbf H)\mathbin\bullet X=0.
$$
Apply the cited proposition with $Q=\mathbf M-m\mathbf H$. It gives at most two vectors $z_j$, since $\operatorname{rank}X\le2$. Set $t_j=z_j^T\mathbf Hz_j\ge0$, so $\sum_jt_j=1$. Terms with $t_j=0$ have zero moment and complete energy by the actual feature factorization just stated and can be discarded. For every remaining term let $d_j=z_j/\sqrt{t_j}$. Its original norm is one and its moment is EXACTLY $m$. Moreover
$$
c^*\mathbf Lc=\sum_{j:t_j>0}t_j\,d_j^T\mathbf Ld_j.
$$
Choose a term whose energy is no larger than this average. This proves W344 on the original sites, with no extra site, support enlargement, moment slack or approximation. Taking the real or imaginary part alone would not justify this step: its normalized moment need not satisfy the original cap. The balanced decomposition is the reused input that keeps that constraint.

### The same extraction applies to the completed physical vectors

All three forms $\|F\|_H^2$, $M(F)$ and $\mathfrak E(F)$ on W317's domain are invariant under complex conjugation. For the Gamma part this uses the EVEN real multiplier $p(\xi)$ and the real theta map. The moment and all complete debit kernels are real. Consequently $\mathcal V_{\mathbb C}$ is closed under taking real and imaginary parts, and these forms split as the sum of their values on those two parts.

For EVERY $F\in\mathcal V_{\mathbb C}$ with $\|F\|_H=1$, there is
$G\in\operatorname{span}_{\mathbb R}\{\Re F,\Im F\}\subset\mathcal V_{\mathbb R}$ such that
$$
\|G\|_H=1,\qquad M(G)=M(F),\qquad
\mathfrak E(G)\le\mathfrak E(F).
\tag{W345}
$$
Indeed choose a real $H$-orthonormal basis of that span, whose dimension is one or two. Restrict the moment and complete energy to it and apply the SAME cited finite-dimensional decomposition with $\mathbf H=I$ and $Q=\mathbf M-M(F)I$. All restricted entries are finite because the span lies in $\mathcal V$. The preceding weighted-average argument gives W345. No theorem for bounded operators on the whole Hilbert space, extra dimension, closure of a joint numerical range or interchange of extrema is required.

### Consume the extraction in every fixed source problem

Use $m_{A,w,N}^{\mathbb F}(K)$ from W328, allowing any positive integer count cap $N$, and $r_{A,w,N}^{\mathbb F}(\lambda)$ from W329 with that same cap. For EVERY admitted fixed $A,w,N$, EVERY $K>1$, and EVERY $\lambda>0$,
$$
\begin{aligned}
m_{A,w,N}^{\mathbb R}(K)&=m_{A,w,N}^{\mathbb C}(K),&
r_{A,w,N}^{\mathbb R}(\lambda)&=r_{A,w,N}^{\mathbb C}(\lambda),\\
e_K^{\mathbb R}&=e_K^{\mathbb C},&
\lambda_0^{\mathbb R}(\lambda)&=\lambda_0^{\mathbb C}(\lambda).
\end{aligned}
\tag{W346}
$$
The first line follows from W344: every feasible complex source has a real source on a subset of its original sites with the SAME moment and no larger complete energy. The penalized objective also cannot increase because its moment term is unchanged. Real sources are a subset of complex sources, proving the reverse infimum inequalities. Empty normalized feasible classes match, with infimum $+\infty$; no finite-source attainment is inferred. The second line follows identically from W345 and the already existing completed minima W321--W322. In particular a real completed minimizer can be chosen with the same moment as any given complex minimizer.

Thus W328, W329 and W337 compare one common real/complex value, rather than two unconnected values. The equality holds already at EACH finite source budget, before the cofinal limit. Any uniform complete-energy lower bound proved for all signed real sources at a fixed moment cap therefore holds for all complex sources at exactly that cap, with the same start, count schedule and allowance. A hypothetical complex negative original source similarly yields a real negative source without changing its moment or introducing sites. No separate estimate for each real and imaginary component is needed.

This application removes the scalar-field distinction from the actual constrained problem; it does not restrict the signed real sources to positive coefficients or force any term of W343 to have a favorable sign. The extracted source may change its individual Gamma, primary-prime, higher-power, mean and low-frequency contributions. Their joint COMPLETE sign, nonnegativity of the common $e_K$ and W258's vanishing scaled negative allowance remain unproved. The rank-one decomposition is established literature; its same-sites/exact-moment application here is a repository synthesis without a priority claim. This is paper mathematics without scientific execution, a numerical algorithm or Lean/kernel certification.

## Remove the mean by an exact null direction of the actual source form

The rank-one mean in W343 need not be estimated separately. The original odd kernel supplies a fixed zero-energy direction whose ACTUAL arithmetic profile has nonzero mean. Subtracting that direction preserves the complete energy and removes the mean. The auxiliary feature has a controlled finite moment, and no normalization of it is required. The original source's norm, count, window and moment constraints remain the ones being tested.

The classical xi null-vector and mixed-nullity results are already recorded in the [Lagarias account](lagarias2004li.md#mixed-nullity-and-the-theta-weighted-even-weil-interface), together with its full derivative family. They are not new results here. The following uses W255's own physical source map and the oddness in W38 to identify the direction in the DIFFERENT actual form $\mathfrak E$; no identity between that form and the classical full Weil form is assumed. The theta formula and its Fourier normalization are the existing [Romik supplier](../Analytic/romik2021orthogonal.md), equations (1.6)--(1.11). Adding radical vectors to adjust a functional already has a classical precedent in Connes--Consani--Marcolli, [The Weil proof and the geometry of the adeles class space](https://arxiv.org/abs/math/0703392v1), Proposition 6.4 and Lemma 7.3 (pp. 29--30 and 33). Their trace-pairing radical adjusts the degree $\widehat f(1)$ on the space in equation (4.20); this is not an identification with the present physical form or its unweighted mean $\ell(F)$. That degree-adjustment idea is reused as precedent; the bounds below concern the actual physical source and its auxiliary moment.

### Identify the mixed null direction before subtracting it

Let $F_\circ(x)=e^{-x}$ on $x\ge\pi$, and let $\mathfrak E(F,G)$ denote the Hermitian polarization of W317's complete form. Then
$$
\begin{aligned}
F_\circ&\in\mathcal V,\qquad
\mathfrak E(F_\circ,F)=0\quad(F\in\mathcal V),\\
g_{F_\circ}(r)&=\frac{\pi^{1/4}}4\Phi(r),\qquad
m_\circ:=\int_{\mathbb R}g_{F_\circ}(r)dr
=\frac{\pi^{1/4}}4\xi(1/2)>0.
\end{aligned}
\tag{W347}
$$
This is mixed nullity, not an inference from a single zero quadratic value. In W255's map the physical source $\delta_0$ has feature $F_\circ$. Since $L_0$ is odd in either argument, $L_0(0,a)=0$ for every real $a$. Polarizing the exact W255 source identity therefore gives $\mathfrak E(F_\circ,F)=0$ for every finite Gaussian source feature. The finite-feature core W326 and continuity of the polarized complete form in $M+\mathcal P$ extend this to all $\mathcal V$. The fixed feature belongs to that domain: its theta image has exponential physical decay, and its logarithmic zero extension has at most one jump, hence Fourier decay $O((1+|\xi|)^{-1})$, integrable against the owned logarithmic multiplier. Equivalently it is the same finite-Gaussian membership argument used in W317.

For its actual profile, $I\mathscr TF_\circ(x)=\sum_{n\ge1}n^2e^{-n^2x}$. Insert this into $B\mathscr TF_\circ$ and set $x=\pi e^{2|r|}$. The original theta series gives exactly $g_{F_\circ}=\pi^{1/4}\Phi/4$, with no Fourier rescaling or missing factor. The existing all-complex transform of $\Phi$ at zero and its positivity give the value and strict sign of $m_\circ$. The point $a=0$ is an auxiliary physical source, not an admitted site added to the original late-window Gaussian source.

### A fixed continuous centering map on the entire original domain

Define the linear functional and map
$$
\ell(F)=\int_{\mathbb R}g_F(r)dr,
\qquad
RF=F-\frac{\ell(F)}{m_\circ}F_\circ.
$$
There is a fixed finite $C_R$, independent of $F$, source count, support and moment-budget size, such that
$$
\begin{gathered}
RF\in\mathcal V,\qquad \ell(RF)=0,\qquad R^2F=RF,\qquad
\mathfrak E(RF)=\mathfrak E(F),\\
M(RF)\le C_RM(F),\qquad
\mathcal P(RF)\le C_R[\mathcal P(F)+M(F)].
\end{gathered}
\tag{W348}
$$
Indeed the change of variable in the ACTUAL profile gives
$$
\ell(F)=\int_\pi^\infty x^{5/4}B\mathscr TF(x)dx,\qquad
|\ell(F)|\le\sqrt{\frac25}\,\pi^{-5/4}
\|x^3B\mathscr TF\|_2\le C\sqrt{M(F)}.
$$
The last step is W238's cubic $B$ bound and W324's $H_6$ theta bound; no new Hardy or theta theorem is needed. The fixed $M(F_\circ)$ and $\mathcal P(F_\circ)$ now give both bounds in W348 by the triangle inequality in their form norms. Linearity of the actual profile gives $\ell(RF)=0$ and idempotence. W347 eliminates both mixed terms and the diagonal null term in the complete energy. The map preserves real-valued features when $F$ is real; signed coefficients are not restricted.

Neither the $H$ norm nor the auxiliary moment is asserted unchanged. In particular $RF$ can be zero. The argument never divides by $\|RF\|_H$; renormalizing it could destroy uniform control of its moment. W348 is a bounded change of the feature used to evaluate the energy, not an exact-budget replacement of the original source such as W344.

### Consume centering in the full Gamma-relative estimate

For EVERY $F\in\mathcal V$ and each fixed $0<\delta<1$, the SAME complete energy satisfies
$$
\begin{aligned}
\left|\mathfrak E(F)-\mathcal P(RF)+\alpha T_1(g_{RF})\right|
&\le\delta\mathcal P(RF)+C_\delta S(RF),\\
\mathfrak E(F)\ge{}&(1-\delta)\mathcal P(RF)-\alpha T_1(g_{RF})
-C_\delta S(RF)\\
&+\alpha[\mathcal D_{\rm odd}(g_{RF})+\mathcal J(g_{RF})].
\end{aligned}
\tag{W349}
$$
Apply the ALREADY established W342--W343 to $RF$ and use W348. This is their actual-source consumer with the mean charge eliminated exactly; their estimates and external logarithmic-derivative supplier are not reproved. Every remaining term belongs to the ONE profile $g_{RF}$. Both folded channels, their full correction, the rank-two cutoff and fixed Gamma shift stay paid as in W340. Constants have the same support/count/budget independence as before and may diverge as $\delta\downarrow0$. The positive form and primary-prime terms now use $RF$, so W349 is not claimed to dominate W343 numerically at every feature or to be a strict numerical improvement.

For an ORIGINAL source with $Q_H=1$, let $\psi=F/\|F\|_H$ be its W257 feature. Evaluate the second line of W349 at $\psi$ and divide its right side by $4\pi^3$ to bound the ORIGINAL $A Q_{\mathcal K_A^g}$. This includes EVERY original source with $Q_{6,A}\le K$ for EVERY fixed $K>1$, at the existing admitted start, with its original count and window. Its auxiliary feature obeys $M(R\psi)\le C_RK$; it is not normalized or passed off as a new source in that window. The two-sided line applies with the same exact W257 factor. It also covers $R\psi=0$, when the complete energy is zero.

Thus the explicit mean term can be removed from the actual all-source lower estimate without a sign assumption or an unpaid energy change. The remaining primary-prime term and low-frequency allowance still require a joint signed bound; their values change under $R$, and neither has been shown favorable. No nonnegativity of the common constrained minima, W258, full RH or strict Robin for EVERY integer $n>5040$ follows. The published theta/null-vector facts and W342--W343 are reused; the additional application is their exact physical null-direction realization, domain-controlled centering and original-source consumer, without a priority claim. This is paper mathematics without scientific execution or Lean/kernel certification.

## One fixed sixth-moment cap controls the entire signed source class

The previous source budgets ranged over every $K>1$. The actual mixed null direction W347 and the already established equal-moment extraction W345 give a quantitative reduction to the ONE fixed cap $4$, without losing any negative direction. The reduction is consumed below by a complete-energy bound for every original budget and by W330's original-source recovery. It does not assume the sign still sought in W349.

The quadratic mixing is classical; the rank-one extraction is the Sturm--Zhang supplier already cited in W344--W346 and is not reproved. The radical-adjustment precedent and its distinct adelic functional are recorded before W347. The application here uses the actual $e^{-x}$ direction, its actual sixth moment, and the already paid return to original Gaussian sources. No generic mixing theorem, new null-vector theorem or literature-priority claim is made.

### The fixed actual null vector fits below cap four

Retain exactly $H$, $M$, $\mathcal V$ and the COMPLETE $\mathfrak E$ of W317. Normalize the known null direction by
$$
z_\circ=\frac{e^{-x}}{\|e^{-x}\|_H}.
$$
Its moment and one convenient positive lower allowance are
$$
\begin{gathered}
\kappa_\circ:=M(z_\circ)
=\sum_{j=0}^6\binom6j\frac{j!}{(2\pi)^j}
<\frac{1223}{324}<4,\qquad c_*:=\frac{73}{324}<4-\kappa_\circ,\\
e_4:=\min_{\substack{F\in\mathcal V,\ \|F\|_H=1\\M(F)\le4}}
\mathfrak E(F)\le0.
\end{gathered}
\tag{W350}
$$
For the moment formula, substitute $x=\pi+y$ in the normalized exponential integral and integrate its degree-six polynomial expansion. Using $\pi>3$ bounds their sum by
$1+1+5/6+5/9+5/18+5/54+5/324=1223/324$.
The minimum is finite and attained by W321, agrees in both fields by W346, and is nonpositive because $z_\circ$ is feasible and has complete energy zero by W347. No nonnegative lower bound for it has been established.

### Compress an arbitrary signed feature and quantify its full energy

Define, for $m>1$,
$$
\theta_4(m)=
\begin{cases}
1,&m\le4,\\
(4-\kappa_\circ)/(m-\kappa_\circ),&m>4.
\end{cases}
$$
For EVERY $F\in\mathcal V_{\mathbb C}$ with $\|F\|_H=1$, writing $m=M(F)$, there is a REAL $G\in\mathcal V$ such that
$$
\|G\|_H=1,\qquad M(G)=\min(m,4),\qquad
\mathfrak E(G)\le\theta_4(m)\mathfrak E(F).
\tag{W351}
$$
First apply W345 to obtain a real unit $v$ with moment $m$ and complete energy no larger than that of $F$. If $m\le4$, take $G=v$. Otherwise set
$$
t^2=\frac{m-4}{4-\kappa_\circ},\qquad
Y=\frac{v+it z_\circ}{\sqrt{1+t^2}}.
$$
Since $v$ and $z_\circ$ are real, their cross terms in both the $H$ norm and moment vanish in this complex combination. W347 gives
$$
\|Y\|_H=1,\qquad M(Y)=4,\qquad
\mathfrak E(Y)=\frac{\mathfrak E(v)}{1+t^2}
\le\theta_4(m)\mathfrak E(F).
$$
Reuse W345 on $Y$ to extract the required real $G$ with the SAME moment and no larger COMPLETE energy. Thus complex mixing creates no restriction to complex final sources. Individual Gamma, prime and folded contributions are not asserted unchanged.

In particular, if $\mathfrak E(F)\le-\Delta<0$, put $d=\theta_4(m)\Delta$. Then
$\mathfrak E(G)\le-d$ and $d\ge c_*\Delta/m>0$.
The retained margin depends on the original feature; no universal negative margin or efficient extraction algorithm is claimed.

### Consume the reduction in every original budget

For $K>1$ set
$$
D_4(K)=\max\left(1,\frac{K-\kappa_\circ}{4-\kappa_\circ}\right).
$$
The SAME existing completed minima satisfy
$$
\begin{gathered}
e_K\ge D_4(K)e_4\quad(K>1),\qquad
e_K\le e_4\quad(K\ge4),\\
\mathfrak E(F)\ge\frac{e_4}{c_*}M(F)\quad(F\in\mathcal V).
\end{gathered}
\tag{W352}
$$
Indeed W351 makes $G$ feasible for $e_4$, so
$\mathfrak E(F)\ge e_4/\theta_4(m)$ for every unit $F$. For $m\le K$, the reciprocal is at most $D_4(K)$; since $e_4\le0$, this gives the first lower bound. Set inclusion gives the upper bound for $K\ge4$. Also $1/\theta_4(m)\le m/c_*$ for every $m>1$. Homogeneity now gives the global moment bound, including the zero feature.

This has a SAME-original-source consumer through W257. For every admitted original normalized source with $Q_H=1$ and $Q_{6,A}\le K$,
$$
4\pi^3 A Q_{\mathcal K_A^g}\ge D_4(K)e_4.
$$
Without normalization, every admitted finite original source obeys
$$
A Q_{\mathcal K_A^g}\ge\frac{e_4}{4\pi^3c_*}Q_{6,A}.
$$
These include arbitrary real or complex coefficients, counts and widths, with the ENTIRE kernel retained. The new coefficient is an unevaluated actual minimum, not a certified favorable number or a numerical improvement over earlier constants. A finite-source trial value supplies an upper bound on $e_4$; it cannot be inserted as its lower certificate.

### Return every compressed negative direction to legal original sources

The auxiliary $z_\circ$ is not a new site inserted in the original late window. Apply the existing recovery W330 to W351's completed $G$, at the exact budget $K=4$ and $B=0$. With
$$
\eta=\min(1,d/2),\qquad L=19/3+\eta^{-1},
$$
there is the SAME universal recovery constant $C$ such that EVERY $A\ge CL^{100}$ and EVERY $w>0$ admit a real ORIGINAL source satisfying
$$
\begin{gathered}
\operatorname{supp}\sigma\subset[A,A+w),\qquad
\#\operatorname{supp}\sigma\le\left\lceil e^{CL^{100}}e^{2A}\right\rceil,\\
Q_H(\sigma)=1,\qquad Q_{6,A}(\sigma)\le4,\qquad
A Q_{\mathcal K_A^g}(\sigma)\le-\frac{d}{8\pi^3}<0.
\end{gathered}
\tag{W353}
$$
W330 pays its own strict-slack step even when $M(G)=4$, and gives $\mathfrak E(\psi)\le\mathfrak E(G)+\eta\le-d/2$ for the recovered normalized feature. W257 supplies the displayed original factor. No original count, sites, gap or coefficient bound is asserted preserved by this recovery.

Consequently the conditional negative witnesses of W254, if any exist, can ALL be chosen inside the fixed original cap $4$ rather than a seed-dependent moment cap. This captures every possible negative direction; it does not replace the original goal by a positive subclass. W328/W337 already identify and approximate precisely this $e_4$ by actual cap-four source extrema. A vanishing lower allowance at that single cap would therefore pay all the other budgets through W352; such an allowance remains unproved.

The current W349 estimate can likewise be tested only on the normalized cap-four class when trying to exclude arbitrary negative features: W351 would move any negative feature into that class. Its centered auxiliary test then has $M(RG)\le4C_R$ and the SAME energy, by W348, and is still never renormalized. Every Gamma, primary-prime, low-frequency and folded term must remain on that one centered profile. Their required joint sign and the sign $e_4=0$ versus $e_4<0$ remain unresolved. This is a paper application of the existing null direction, classical rank-one extraction and owned source recovery, without scientific execution or Lean/kernel certification.

## Center both moments in the actual primary-prime discrepancy estimate

The mean-centering in W348 removes the higher-power mean charge. A second actual mixed-null direction removes the exponential pole moment at the same time. On the resulting ONE profile, the primary-prime term is the signed discrepancy of $\vartheta(x)$ from $x$, minus a nonnegative Green energy. Consuming this identity in W349 gives an all-source lower bound with that Green reserve retained. The discrepancy still needs a joint estimate against the full Gamma energy.

The classical xi derivative-null family is already recorded in the [Lagarias account](lagarias2004li.md#the-full-derivative-family-and-the-remaining-estimate). The pole-continuum identity is already owned by [`pole_continuum_completion`](../../D5/S3/Weil/ZetaGamma/PoleContinuumCompletion.lean), with its Green multiplier and digamma recurrence. These facts are reused, not reproved as new theorems. The additional interface below is their realization in the ACTUAL physical form W317 and their bounded simultaneous centering on its entire domain. The radical degree-adjustment precedent remains the one cited before W347.

### Realize the second mixed-null direction in the actual physical domain

Put $c_\Phi=\pi^{1/4}/4$, retain $z_0(x)=e^{-x}$, and define
$$
z_2(x)=\left(4x^2-22x+\frac{81}{4}\right)e^{-x},\qquad
\ell_0(F)=\int_{\mathbb R}g_F(r)dr,\qquad
\ell_1(F)=\int_{\mathbb R}\cosh(r/2)g_F(r)dr.
$$
All profiles here are W338's ACTUAL $g_F(r)=b_F(2|r|)$, with $b_F$ formed from $B\mathscr TF$. Then
$$
\begin{gathered}
z_2\in\mathcal V,\qquad
\mathfrak E(z_2,F)=0\quad(F\in\mathcal V),\qquad
g_{z_2}=c_\Phi\Phi'',\\
\ell_0(z_0)=c_\Phi\xi(1/2)>0,\quad
\ell_1(z_0)=c_\Phi/2,\quad
\ell_0(z_2)=0,\quad \ell_1(z_2)=c_\Phi/8.
\end{gathered}
\tag{W354}
$$
To check the actual-form interface, use W255's physical feature
$f_a(x)=e^{9a/2}e^{-e^{2a}x}$. Its second parameter derivative at zero is precisely $z_2$. The map $a\mapsto f_a$ is twice differentiable in the owned $X$ norm on a neighborhood of zero: its derivatives are fixed-degree polynomials in $x$ times an exponential with a uniformly positive decay rate. W325 transfers that convergence to $\mathcal V$. Differentiate the actual mixed identity $\mathfrak E(f_a,f_b)=L_0(a,b)$ twice at $a=0$. Oddness of $L_0$ in its first argument makes the result zero. W326's existing finite-Gaussian core and continuity of the mixed form extend this to every $F\in\mathcal V$. Thus mixed nullity belongs to the actual form, without identifying it with the classical full Weil form.

The same theta-series calculation used in W347 gives $g_{f_a}(r)=c_\Phi\Phi(a+|r|)$. Taking its second derivative yields $g_{z_2}=c_\Phi\Phi''$, since $\Phi''$ is even. The already owned transform values are $\int\Phi=\xi(1/2)$ and $\int\cosh(r/2)\Phi=\xi(1)=1/2$. Twice integrating the second derivative against these two weights gives the last line of W354. The theta decay pays every endpoint. This uses the existing derivative-null mechanism and transform normalization, rather than a new assertion about a different xi convention.

Both functionals are continuous in the actual sixth-moment norm. In fact the existing $H_6$ bounds for $B$ and $\mathscr T$, with $x=\pi e^{2|r|}$, give
$$
\|e^{5|r|/2}g_F\|_2^2
=\pi^{-5/2}\int_\pi^\infty x^6|B\mathscr TF(x)|^2dx
\le C M(F).
$$
Cauchy--Schwarz now bounds $|\ell_0(F)|+|\ell_1(F)|$ by $C\sqrt{M(F)}$. This is a moment estimate on the same actual source, not a pointwise bound on its Fourier transform.

### Remove both moments without changing the complete energy

Use the existing $R$ of W348, so $RF=F-\ell_0(F)z_0/\ell_0(z_0)$, and put
$$
R_\diamond F=RF-\frac{8\ell_1(RF)}{c_\Phi}z_2.
$$
There is a fixed finite $C_\diamond$, independent of support, source count, scalar field and moment-budget size, such that for EVERY $F\in\mathcal V$,
$$
\begin{gathered}
G:=R_\diamond F\in\mathcal V,\qquad
\ell_0(G)=\ell_1(G)=0,\qquad R_\diamond^2F=R_\diamond F,\\
\mathfrak E(G)=\mathfrak E(F),\qquad
M(G)\le C_\diamond M(F),\qquad
\mathcal P(G)\le C_\diamond[\mathcal P(F)+M(F)].
\end{gathered}
\tag{W355}
$$
The functional values in W354 give the two cancellations and idempotence. W347 and W354 eliminate every mixed and diagonal null contribution to the COMPLETE energy. The continuous functional bounds and the fixed $M+\mathcal P$ norms of $z_0,z_2$ give the two form-norm estimates. The map preserves reality and commutes with complex conjugation. It can give $G=0$ and is never followed by division by $\|G\|_H$. Neither its auxiliary norm nor its moment is claimed equal to the original one.

### Reuse the pole-continuum identity on this exact profile

For an even actual profile $g$, retain its real autocorrelation $R_g$ and primary-prime term $T_1(g)$ from W338. Define
$$
\begin{aligned}
\vartheta(x)&=\sum_{p\le x}\log p,\\
\mathcal D_\vartheta(g)&=2\int_{[1,\infty)}x^{-1/2}R_g(\log x)\,d(\vartheta(x)-x),\\
\mathcal G(g)&=\int_{\mathbb R}\frac{|\widehat g(\tau)|^2}{\tau^2+1/4}\,d\tau\ge0,
\end{aligned}
$$
where the Fourier transform is unitary, as in W231. The existing pole-continuum identity gives exactly
$$
T_1(g)=\mathcal D_\vartheta(g)
+2\left|\int_{\mathbb R}\cosh(r/2)g(r)dr\right|^2-\mathcal G(g).
\tag{W356}
$$
In particular $T_1(g_G)=\mathcal D_\vartheta(g_G)-\mathcal G(g_G)$ for $G=R_\diamond F$.

Here is the domain check for this reuse. If $D=\|e^{5|r|/2}g\|_2^2<\infty$, Cauchy--Schwarz and $|r|+|r-s|\ge|s|$ give $|R_g(s)|\le D e^{-5|s|/2}$. The primary-prime sum and continuous integral in W356 consequently converge absolutely, bounded respectively by $2D\sum_p(\log p)p^{-3}$ and $2D\int_0^\infty e^{-2s}ds$. The Green form is bounded by $4\|g\|_2^2$. Even smooth compact approximations converge in this weighted $L^2$ norm; the same bounds applied to the mixed differences pass the already owned compact-test pole-continuum identity to $g$. Its pole term is $2|\ell_1|^2$, its growing integral is $2\int_0^\infty e^{s/2}R_g(s)ds$, and its decaying Green multiplier is $(\tau^2+1/4)^{-1}$. In particular the growing integral alone is not the pole square: their difference is the Green form, with the sign in W356. No prime distribution error estimate is assumed by defining the Stieltjes discrepancy.

### Consume both cancellations in the full all-source inequality

For EVERY $F\in\mathcal V$ and each fixed $0<\delta<1$, put $G=R_\diamond F$ and $g=g_G$. W349 applied to this same $G$, followed by W355--W356, gives
$$
\begin{aligned}
\left|\mathfrak E(F)-\mathcal P(G)
+\alpha[\mathcal D_\vartheta(g)-\mathcal G(g)]\right|
&\le\delta\mathcal P(G)+C_\delta S(G),\\
\mathfrak E(F)\ge{}&(1-\delta)\mathcal P(G)
-\alpha\mathcal D_\vartheta(g)-C_\delta S(G)\\
&+\alpha[\mathcal D_{\rm odd}(g)+\mathcal J(g)+\mathcal G(g)],
\qquad \alpha=2/\sqrt\pi.
\end{aligned}
\tag{W357}
$$
The Green reserve is distinct from the supplier's bounded rational-frequency energy $\mathcal J$. Every term belongs to ONE centered actual profile; all primary primes, higher powers, folded channels, cutoff and fixed Gamma shift remain accounted for as in W349. The whole logarithmic Gamma form is retained. No separately favorable signs of correlations or coefficients, support restriction or new test criterion is imposed.

For an ORIGINAL normalized source with $Q_H=1$ and $Q_{6,A}\le K$, take its W257 feature $\psi$ with $\|\psi\|_H=1$ and put $G=R_\diamond\psi$. The same source therefore obeys
$$
\begin{aligned}
4\pi^3 A Q_{\mathcal K_A^g}(\sigma)
\ge{}&(1-\delta)\mathcal P(G)-\alpha\mathcal D_\vartheta(g_G)
-C_\delta S(G)\\
&+\alpha[\mathcal D_{\rm odd}(g_G)+\mathcal J(g_G)+\mathcal G(g_G)],
\qquad M(G)\le C_\diamond K.
\end{aligned}
\tag{W358}
$$
This includes every admitted original source at every fixed budget $K>1$, with its original window and count constraints. The auxiliary null vectors are not inserted as original late-window sites. At W351's universal cap $4$, the same estimate uses only $M(G)\le4C_\diamond$ and still covers every possible negative direction. No auxiliary renormalization is used, including when $G=0$.

The new interface removes both explicit moments and retains a nonnegative primary-continuum reserve in the actual all-source estimate. It does not give a favorable bound for the signed discrepancy $\mathcal D_\vartheta$ and the low-frequency allowance jointly against the remaining Gamma and positive energies. The change of auxiliary profile also supplies no pointwise numerical dominance over W349. The sign of $e_4$ remains unproved. This is an actual-source paper application of existing classical derivative/null and pole-completion results, without scientific execution, Lean/kernel certification or a literature-priority claim.

## Identify the actual complete energy and retain an exact signed arithmetic budget

The estimates W338--W358 compared the actual half-line Gamma form with an even classical test up to bounded terms. The actual form can instead be identified exactly on that test. This pays the folded and cutoff terms jointly and permits an exact signed budget with an explicit scalar allowance, rather than an unspecified $C_\delta S$ error. The signed primary-prime discrepancy remains uncontrolled.

Reuse the actual Fourier identity W39, the classical paired Hadamard product and zero counting already supplied in the [Lagarias and logarithmic-derivative account](broadbent2026mertens.md#an-upper-budget-in-the-actual-logarithmic-gamma-energy), and the classical Weil explicit formula. In the inspected [Suzuki v3 primary](https://arxiv.org/pdf/2606.09096v3), printed p.13, equation (3.1), the frequency zeros may be nonreal and carry their actual multiplicities; printed p.14, Lemma 3.1, also treats the compact $H^1_0$ domain. No RH premise or new Hadamard, explicit-formula or general de Branges criterion is used below. The application concerns the actual source map and its full-domain energy, without identifying Hilbert-space completions.

### Fix the classical normalization on the actual test

Retain $g_F$ from W338 and $c_\Phi=\pi^{1/4}/4$. For an even test $g$ in the displayed range, write $s(g)=\|g\|_2^2$ and use the unitary Fourier transform. Define its complete arithmetic Weil value by
$$
\begin{aligned}
\mathcal Q_W(g)={}&\int_{\mathbb R}
\left[\Re\operatorname{digamma}(1/4+i\tau/2)-\log\pi\right]
|\widehat g(\tau)|^2d\tau\\
&-T_1(g)-T_{\ge2}(g)
+2\left|\int_{\mathbb R}\cosh(r/2)g(r)dr\right|^2.
\end{aligned}
$$
The prime terms and pole moment are exactly those used in W338--W356, and retain every prime power. The signed Gamma integral is finite by W338 and the bounded rational digamma shift. The exponential weighted estimate before W355 makes both arithmetic sums and the pole moment finite. Thus this is the classical arithmetic form on the ACTUAL range, rather than a new completion chosen to enforce an identity.

For EVERY $F\in\mathcal V$, including signed real and complex features,
$$
\mathfrak E(F)=\alpha\mathcal Q_W(g_F),\qquad
\alpha=\frac2{\sqrt\pi}.
\tag{W359}
$$
Here $\mathfrak E$ is the ENTIRE actual form W317, including both folded channels, the rank-two cutoff and the fixed Gamma shift. They have not been independently dropped or assigned favorable signs.

### Verify the source-specific identity through the actual signed zero sum

Let $\mathcal F(z)=\int\Phi(t)e^{izt}dt$ be W7's actual entire function and write $\mathcal F(z)=\mathcal H(z^2)$ as in W39. Let $\Gamma$ be its complete zero set, with multiplicities $m_\gamma$. The actual xi normalization gives $|\Im\gamma|<1/2$, $0\notin\Gamma$, and invariance under sign and conjugation. No inclusion $\Gamma\subset\mathbb R$ is assumed.

For the physical Gaussian $f_a$ of W255 put
$$
g_a(t)=g_{f_a}(t)=c_\Phi\Phi(a+|t|),\qquad
v_a(z)=\int_{\mathbb R}g_a(t)e^{izt}dt.
$$
The transform in this definition is ordinary, without the unitary factor. At every $\gamma\in\Gamma$,
$$
v_{-a}(\gamma)=-v_a(\gamma),\qquad
\mathcal Q_W(g_a,g_b)
=\sum_{\gamma\in\Gamma}m_\gamma
 v_a(\gamma)\overline{v_b(\overline\gamma)}.
\tag{W360}
$$
The first equality follows from
$g_a(t)+g_{-a}(t)=c_\Phi[\Phi(t+a)+\Phi(t-a)]$ and $\mathcal F(\gamma)=0$. The second is the reused signed Weil explicit formula; conjugating the zero as displayed is essential.

The noncompact and summation interfaces in W360 can be paid explicitly. For $a\ge0$, twice integrating $2c_\Phi\int_0^\infty\Phi(a+t)\cos(\gamma t)dt$ gives
$|v_a(\gamma)|\le A(a)/(1+|\gamma|^2)$, where $A(a)$ is bounded by a fixed multiple of
$|\Phi'(a)|+\int_0^\infty(|\Phi|+|\Phi''|)(a+t)e^{t/2}dt$.
The existing full theta derivative bounds make $A(a)$ superexponentially decreasing at infinity. The first identity extends this bound to $A(|a|)$ for all real $a$. Zero counting gives $\sum_\gamma m_\gamma(1+|\gamma|^2)^{-2}<\infty$. Compact even cutoffs and smoothing of $g_a$ converge in weighted $H^1$; their second distributional derivatives have uniformly bounded weighted total variation, including the derivative jump at zero. They consequently retain a common $O((1+|\gamma|^2)^{-1})$ transform bound in the zero strip. Dominated convergence passes the classical compact explicit formula to W360. The prime correlations converge by the same exponential weighted bound used in W356, and the Gamma integral converges in its full logarithmic form norm.

For $\Im z,\Im w<-1/2$, absolute integration gives
$$
\int_{\mathbb R}v_a(\gamma)e^{iza}da
=-\frac{2ic_\Phi z\mathcal F(z)}{z^2-\gamma^2}.
$$
The zero sum and both source integrals may be interchanged by the preceding $A(|a|)A(|b|)$ majorant. Reuse the classical paired product for $\mathcal H$, with one root $\gamma^2$ per sign pair. Its logarithmic derivative gives
$$
\sum_{\gamma\in\Gamma}
\frac{m_\gamma}{(z^2-\gamma^2)(\overline w^2-\gamma^2)}
=\frac{2\mathcal D_{\mathcal H}(w^2,z^2)}
 {\mathcal F(z)\overline{\mathcal F(w)}}.
$$
The factor two counts the two frequency roots in each sign pair, with their multiplicities. Hence the double source Fourier transform of $\mathcal Q_W(g_a,g_b)$ is
$8c_\Phi^2z\overline w\mathcal D_{\mathcal H}(w^2,z^2)$.
The EXISTING W39 says that the transform of $L_0(a,b)$ is exactly
$z\overline w\mathcal D_{\mathcal H}(w^2,z^2)$. Weighted Fourier uniqueness and continuity therefore give
$$
\mathcal Q_W(g_a,g_b)=8c_\Phi^2L_0(a,b)
=\frac{\sqrt\pi}{2}L_0(a,b).
\tag{W361}
$$
There is no positive-zero-sum substitution in this argument: both nonreal conjugate zeros and the displayed signed pairing remain present.

Polarizing the existing W255 Gaussian identity proves W359 on every finite complex Gaussian feature. W326 is a core in the ACTUAL $M+\mathcal P$ norm. The classical arithmetic pairing above is continuous in that norm on its range: W338 controls its whole logarithmic Gamma pairing, the exponential weighted bound controls the complete prime and pole pairings, and the original actual form is continuous there by W317. Passage through that core proves W359 for all $F\in\mathcal V$. No global equality of operator domains or equality of unrelated completed norms is inferred.

### Consume the exact identification without an unspecified bounded remainder

Use precisely $\mathcal Z$, $\mathcal D_{\rm odd}$, $\mathcal J$, $\kappa$ and $d_\xi$ of equation (8) in the [owned higher-power account](broadbent2026mertens.md#an-upper-budget-in-the-actual-logarithmic-gamma-energy). With unitary Fourier normalization,
$$
\mathcal Z(g)=\int_{\mathbb R}
2\Re\frac{\xi'}{\xi}(1+2i\tau)|\widehat g(\tau)|^2d\tau\ge0,
\qquad
C_{\rm odd}=\sum_p\frac{\log p}{\sqrt p(p-1)},\qquad
c_{\rm a}=\log2+2C_{\rm odd}>0.
$$
The positivity is the existing unconditional right-boundary resolvent theorem, not a critical-line or RH assertion. All zeros in that supplier have their actual multiplicities; no zero-height truncation is made. The other two energies are nonnegative as before.

For EVERY $F\in\mathcal V$, with $g=g_F$, the complete form has the EXACT signed decomposition
$$
\frac{\mathfrak E(F)}\alpha
=\mathcal Z(g)+\mathcal D_{\rm odd}(g)+\mathcal J(g)
-\mathcal D_\vartheta(g)-c_{\rm a}s(g)
-\frac12|\ell_0(F)|^2.
\tag{W362}
$$
To consume the suppliers, first insert W356 in W359. Its two pole squares cancel exactly. The retained Green multiplier advances the quarter-Gamma argument to $5/4$ by the owned digamma recurrence. Thus
$\mathcal Q_W(g)=E_*(g)+[\operatorname{digamma}(5/4)-\log\pi]s(g)-\mathcal D_\vartheta(g)-T_{\ge2}(g)$.
The existing definitions give
$T_{\ge2}=|\int g|^2/2+2\kappa s+\epsilon$ and
$E_*-\epsilon+d_\xi s=\mathcal Z+\mathcal D_{\rm odd}+\mathcal J$.
Finally the classical quarter-value normalization yields
$$
\operatorname{digamma}(5/4)-\log\pi-2\kappa-d_\xi
=-\log2-2C_{\rm odd}.
$$
This fixes the scalar in W362; it is not absorbed into a newly chosen constant. The existing W342 logarithmic boundary estimate bounds the $\mathcal Z$ multiplier by $C(1+\log(2+|\tau|))$. Together with W338 it passes the exact supplier identity from the joint core to every actual profile, keeping its full frequency contribution. The odd and rational energies are bounded in $L^2$, and W356 pays the discrepancy and moments. Thus this consumption applies on the whole specified domain, without substituting a derivative norm for Gamma.

For an ORIGINAL source with $Q_H=1$, $Q_{6,A}\le K$, use its W257 unit feature $\psi$ and the EXISTING mean-centering $G=R\psi$ from W348. With $g=g_G$, the same original complete form satisfies
$$
4\pi^3 A Q_{\mathcal K_A^g}(\sigma)
=\alpha\left[
\mathcal Z(g)+\mathcal D_{\rm odd}(g)+\mathcal J(g)
-\mathcal D_\vartheta(g)-c_{\rm a}s(g)\right],
\qquad M(G)\le C_RK.
\tag{W363}
$$
The double-centering $R_\diamond$ may also be used, with its corresponding bound, but is not needed for cancellation of the explicit pole square in the exact identity. Neither auxiliary feature is renormalized. All original counts, windows, coefficients and prime powers remain in scope. W351 again permits the search for a negative direction to be restricted to the ONE full original cap $4$, with no positive-subclass replacement.

The already owned Stechkin comparison, equation (15) of the higher-power account, also gives a concrete LOWER estimate from this exact identity. With $\kappa_S=1/\sqrt5$, EVERY $F\in\mathcal V$ satisfies
$$
\frac{\mathfrak E(F)}\alpha\ge
\kappa_SE_*(g_F)-\mathcal D_\vartheta(g_F)
-(c_{\rm a}+2)s(g_F)-\frac12|\ell_0(F)|^2
+\mathcal D_{\rm odd}(g_F)+\mathcal J(g_F).
\tag{W364}
$$
Indeed insert that supplier's upper bound for $T_{\ge2}$ into the exact expression for $\mathcal Q_W$ above and use the displayed scalar identity. The full $E_*$ logarithmic Gamma energy is retained with its fixed fraction; the scalar debit is explicitly $2+\log2+2C_{\rm odd}$. No boundary-comparison constant is left unpaid. On the ORIGINAL source in W363, the same lower bound multiplied by $\alpha$ applies to $4\pi^3 A Q_{\mathcal K_A^g}$ with $g=g_{R\psi}$ and no mean-square term. It covers every original budget and coefficient with the already stated auxiliary moment control.

W362--W364 replace the previously unspecified low-frequency comparison loss by the explicit scalar $c_{\rm a}s(g)$ and preserve the entire nonnegative resolvent, odd and rational energies on the SAME actual profile. The remaining task is a signed bound for $\mathcal D_\vartheta(g)+c_{\rm a}s(g)$ against their joint sum, on the full allowed class. No favorable sign, numerical dominance over every earlier estimate, all-source positivity, sign of $e_4$, full RH or strict Robin for EVERY integer $n>5040$ follows yet. Classical Hadamard, Weil and higher-power results are reused; the actual exact interface and its all-source signed consumer are paper mathematics without scientific execution, Lean/kernel certification or a priority claim.

## A finite verified zero height controls the entire actual negative allowance

The exact interface W359 gives a quantitative use of finite zero verification on the ENTIRE actual source class. The allowance below is measured by the original sixth moment, without a fixed-support, finite-dictionary or theta-variance-norm restriction. It decreases with the verified height, but a fixed verified height does not remove it.

Reuse W317's complete-energy bound, W338's full logarithmic Gamma comparison, the exponential profile estimate before W355, W359's exact identification, and W257's original-source normalization. The analytic tools are classical Gaussian convolution, weighted interpolation, the signed Weil explicit formula and the already cited actual zero count; none is introduced as a new general theorem. The [existing whole-projector height supplier](fukushima2011dirichlet.md#verified-zero-height-and-a-whole-projector-strip-tail-budget) retains its different theta-variance domain and cutoff constants. Division by $\Phi$ is not assumed bounded on the present finite-moment domain. No literature-priority or Lean/kernel-certification claim is made.

### State the height premise and the full-source lower bound

For $T\ge3$, let $\mathsf{RH}(T)$ mean that every nontrivial zeta zero $\rho$ with $|\Im\rho|\le T$ has $\Re\rho=1/2$, including the height boundary. There is an absolute $C$, independent of $T$, the scalar field, source count, widths, support and coefficients, such that
$$
\mathsf{RH}(T)\quad\Longrightarrow\quad
\mathfrak E(F)\ge-\frac{C}{(\log T)^{1/3}}M(F)
\qquad(F\in\mathcal V).
\tag{W365}
$$
Here $\mathfrak E$ and $M$ are exactly W317's COMPLETE form and sixth moment. The constant is not numerically evaluated; no numerical improvement at a particular available height is asserted.

It suffices to consider $\mathfrak E(F)\le0$. The opposite sign already satisfies W365, and the zero source requires no division. Put $g=g_F$, $b=5/2$, and write
$$
\|v\|_a^2=\int_{\mathbb R}e^{2a|r|}|v(r)|^2dr,
\qquad
\mathcal L(v)=\int_{\mathbb R}\log(2+|\tau|)|\widehat v(\tau)|^2d\tau
$$
with unitary Fourier normalization. W317 gives
$\mathcal P(F)\le|\mathfrak J(F,F)|\le C\mathcal N(F)^2\le CM(F)$
on this nonpositive-energy class. W338, its shifted digamma multiplier and the exponential estimate then imply
$$
\|g\|_b^2+\mathcal L(g)\le CM(F).
\tag{W366}
$$
The moment by itself is not claimed to bound Gamma: the sign of the COMPLETE energy is used for precisely that step.

### Filter once and retain the signed Gamma comparison

For $0<\epsilon\le1$ use the normalized heat kernel
$$
K_\epsilon(r)=(4\pi\epsilon)^{-1/2}e^{-r^2/(4\epsilon)},
\qquad h_\epsilon=K_\epsilon*g,
\qquad \widehat h_\epsilon(\tau)=e^{-\epsilon\tau^2}\widehat g(\tau).
$$
The auxiliary $h_\epsilon$ remains even, also for complex $g$; no assertion that it is another actual profile is needed. The classical weighted convolution bound gives
$\|h_\epsilon\|_b\le2e^{b^2\epsilon}\|g\|_b$.
Split its unweighted Fourier error at $|\tau|=\epsilon^{-1/4}$. The low part is at most $\epsilon\|g\|_0^2$ and the rest is at most $\mathcal L(g)/\log(2+\epsilon^{-1/4})$. For $a=5/6$, weighted interpolation with $a/b=1/3$ therefore gives
$$
\begin{aligned}
\|g-h_\epsilon\|_0^2&\le\frac{CM(F)}{\log(2+\epsilon^{-1})},
&\|g-h_\epsilon\|_b^2&\le CM(F),\\
\|g-h_\epsilon\|_a^2
&\le\|g-h_\epsilon\|_0^{4/3}\|g-h_\epsilon\|_b^{2/3}
\le\frac{CM(F)}{[\log(2+\epsilon^{-1})]^{2/3}}.
\end{aligned}
\tag{W367}
$$

Let $q(\tau)=\Re\operatorname{digamma}(1/4+i\tau/2)-\log\pi$ and $q_0=q(0)$. The owned digamma integral gives $q\ge q_0$. The shifted nonnegative Gamma form with multiplier $q-q_0$ cannot increase under the filter. Thus the signed Gamma difference is bounded below by
$-|q_0|(\|g\|_0^2-\|h_\epsilon\|_0^2)$.
The nonnegative norm-square loss is at most $2\|g\|_0\|g-h_\epsilon\|_0$, so its cost is $CM(F)[\log(2+\epsilon^{-1})]^{-1/2}$. No absolute-value estimate spends the positive Gamma tail.

For weighted tests $v,w$, the same-source correlation estimate
$$
\left|\int v(r)\overline{w(r-s)}dr\right|
\le e^{-a|s|}\|v\|_a\|w\|_a
$$
bounds the complete prime-power pairing by
$2\sum_{n\ge2}\Lambda(n)n^{-a-1/2}\|v\|_a\|w\|_a$.
This series converges for the chosen $a>1/2$. Both exponential pole functionals are bounded in that SAME norm; on even tests they give W359's coefficient-$2$ cosh square. Polarization, W366 and W367 bound the change of the entire prime-and-pole part by
$C(\|g\|_a+\|h_\epsilon\|_a)\|g-h_\epsilon\|_a$.
Consequently
$$
\mathcal Q_W(g)\ge\mathcal Q_W(h_\epsilon)
-\frac{CM(F)}{[\log(2+\epsilon^{-1})]^{1/3}}.
\tag{W368}
$$
Every prime power and both pole contributions remain; no favorable correlation sign is assumed.

### Bound the entire unverified zero tail

Use ordinary transforms, without the unitary factor, in the zero formula:
$$
v(z)=\int g(r)e^{izr}dr,
\qquad v_\epsilon(z)=e^{-\epsilon z^2}v(z),
\qquad |v(z)|\le C\sqrt{M(F)}\quad(|\Im z|\le1/2).
$$
The last estimate follows from W366 by weighted Cauchy--Schwarz. For the complete frequency zero set $\Gamma$ and actual multiplicities $m_\gamma$ of W360, the classical signed formula is
$$
\mathcal Q_W(h_\epsilon)=
\sum_{\gamma\in\Gamma}m_\gamma
v_\epsilon(\gamma)\overline{v_\epsilon(\overline\gamma)}.
\tag{W369}
$$
For each fixed $\epsilon>0$, the filtered function and its first two derivatives have exponentially weighted $L^2$ and weighted $L^1$ bounds. Smooth compact even cutoffs give a common inverse-square transform majorant in the closed zero strip. Actual zero counting permits the signed sum to pass to the limit; the full Gamma norm, poles and absolutely convergent prime-power sums pass under the same approximation. Constants for this domain passage may depend on $\epsilon$ and are not used to estimate the tail.

Under $\mathsf{RH}(T)$, every term with $|\Re\gamma|\le T$ is a nonnegative square. On the remaining zeros, $|\Im\gamma|<1/2$ gives
$$
\left|v_\epsilon(\gamma)\overline{v_\epsilon(\overline\gamma)}\right|
\le CM(F)e^{\epsilon/2}e^{-2\epsilon(\Re\gamma)^2}.
$$
The owned count $N(u)\le C[1+u\log(2+u)]$, including both signs and all multiplicities, gives by summation by parts
$\sum_\gamma m_\gamma e^{-(\Re\gamma)^2/T}\le C\sqrt T\log(2+T)$.
Set $\epsilon=1/T$. For $|\Re\gamma|>T$,
$e^{-2(\Re\gamma)^2/T}\le e^{-T}e^{-(\Re\gamma)^2/T}$; therefore
$$
\mathcal Q_W(h_{1/T})
\ge-CM(F)\sqrt T\log(2+T)e^{-T}.
\tag{W370}
$$
Nonreal zeros retain their signed pairing throughout. W368, W370 and W359 prove W365, after increasing a single absolute constant. No numerical zero truncation or assumption about the unverified zeros has entered.

### Return the height allowance to every original source

The already defined completed minima and original sources now satisfy, under the SAME $\mathsf{RH}(T)$,
$$
\begin{gathered}
e_K\ge-\frac{CK}{(\log T)^{1/3}}\quad(K>1),
\qquad -\frac{4C}{(\log T)^{1/3}}\le e_4\le0,\\
4\pi^3 A Q_{\mathcal K_A^g}(\sigma)
\ge-\frac{C}{(\log T)^{1/3}}Q_{6,A}(\sigma).
\end{gathered}
\tag{W371}
$$
The last line is W257 and homogeneity on EVERY admitted finite original source, with arbitrary real or complex coefficients, counts and widths. No source class has been replaced by the filtered auxiliary test, and no auxiliary feature is normalized.

The existing published premise can be used at $T_0=3\cdot10^{12}$: [Platt--Trudgian, arXiv:2004.09765v1](https://arxiv.org/pdf/2004.09765v1), Theorem 1, printed p.2, verifies through $3000175332800$. Their computation is cited, not repeated or independently certified. W365--W371 supply a uniform height-dependent rate in the actual moment norm; they do not evaluate the constant or establish a numerical improvement at $T_0$. Letting the allowance vanish requires unbounded verified heights. A fixed $T_0$ proves neither $e_4=0$, the missing full signed dominance, RH nor strict Robin for EVERY integer $n>5040$. These are paper-level source applications without Lean/kernel certification or scientific execution.
