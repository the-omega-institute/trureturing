---
bibkey: desogus2026threegatespaywholecoarsetail
authors: trureturing research synthesis
year: 2026
title: "Pay the whole coarse-to-tail row, including the almost aligned pole"
doi: null
url: https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Weil/desogus2026threegates.md#pay-the-whole-coarse-to-tail-row-including-the-almost-aligned-pole
claim: "Repository applications beginning with pay the whole coarse-to-tail row, including the almost aligned pole. Each result uses the hypotheses stated in its section."
strata_touched: []
license: Apache-2.0
triage: anchor
---

# Research notes

The [source note](desogus2026threegates.md) carries the bibliography and statement of scope. The [earlier version](https://github.com/the-omega-institute/trureturing/blob/a46069ef1b286052dfe8a7f474365272030b5ab7/Library/Weil/desogus2026threegates.md#pay-the-whole-coarse-to-tail-row-including-the-almost-aligned-pole) records these sections in their original setting.

## Pay the whole coarse-to-tail row, including the almost aligned pole

The complete positive tail in (T80) does not bound the finite coupling Gram in (T82). The compact-probe row estimate (T83) also does not apply directly to every coarse vector: a step function's row has logarithmic endpoint singularities and need not be $H^1$. The following pays the **whole** polar-containing coarse space in its actual $L^2$ norm. Reuse the same physical realization, multiplier, zero extension, domains and exact positive-tail short. Classical Fourier series Parseval, continuous Plancherel, translation moments and the source's finite Schur implication are inputs. The consumer is a width-uniform actual Gamma coupling, followed by the complete arithmetic finite-short comparison; neither a general Fourier alias theorem nor a new Schur criterion is claimed.

Let $P_a^0$ denote the odd cell-average projection used in (T80), with actual equal cell width $\ell=\ell_a\le h_a<1$. Let $P_\ell$ denote cell averaging on the whole lattice of intervals $[j\ell,(j+1)\ell)$, $j\in\mathbb Z$. The physical endpoints $\pm a$ are lattice endpoints. Continue to use $\Pi_a$ for the projection onto $\mathcal V_a$, and $\Theta_a=I-\Pi_a$. Write $\Gamma$ for the whole-line archimedean operator with multiplier $A_\Gamma(t)$ from (T79); the physical row is its restriction after zero extension. Its scalar and the entire regular Gamma part are retained.

### The large scalar Gamma row cancels in the cell tail

Split the actual kernel as

$$
\kappa(u)=\frac{e^{-u/2}}{2u}+b(u),
\qquad b(u)\ge0,\qquad \int_0^\infty b(u)du<\infty.
$$

The nonnegativity uses $1-e^{-2u}\le2u$. At zero $b(u)=1/2+O(u)$, and at infinity it decays exponentially. Thus

$$
A_\Gamma(t)=c_\Gamma+L(t)+B(t),
\qquad L(t)=\tfrac12\log(1+4t^2),
\qquad |B(t)|\le4\|b\|_1.
$$

For a finitely supported cell-constant function
$p(y)=\ell^{-1/2}\sum_j d_j\mathbf1_{[j\ell,(j+1)\ell)}(y)$,
put $D(\theta)=\sum_jd_je^{-ij\theta}$ and

$$
c_m(\theta)=\int_0^1e^{-i(\theta+2\pi m)v}dv,
\qquad -\pi\le\theta\le\pi.
$$

Its exact Fourier values at the common aliases are
$\widehat p((\theta+2\pi m)/\ell)=\sqrt\ell\,D(\theta)c_m(\theta)$.
Fourier series Parseval of $e^{-i\theta v}$ on $(0,1)$ gives
$\sum_m|c_m(\theta)|^2=1$.
Cell averaging is the orthogonal projection onto the line with components $c_m(\theta)$ in each such Fourier fibre. Hence the squared row norm of $(I-P_\ell)L(D)p$ is the integral of $|D(\theta)|^2$ times the variance of the real numbers
$L_m=L((\theta+2\pi m)/\ell)$ under the weights $|c_m|^2$, with the common measure $d\theta/(2\pi)$.

For $m\ne0$ and $0<|\theta|\le\pi$,

$$
|c_m(\theta)|^2\le\frac{\theta^2}{\pi^2m^2},
\qquad
0\le L_m-L_0
\le C+\log(1+|m|)+\log^+(1/|\theta|),
$$

uniformly for $0<\ell\le1$. Indeed
$\pi|m|\le|\theta+2\pi m|\le3\pi|m|$ and
$L_m-L_0=\tfrac12\log[(\ell^2+4(\theta+2\pi m)^2)/(\ell^2+4\theta^2)]$.
Bounding the variance by the second moment centered at $L_0$ gives a uniform constant: the sum of $\log^2(1+|m|)/m^2$ is finite and
$\theta^2[\log^+(1/|\theta|)]^2$ is bounded. At $\theta=0$ all noncentral weights vanish, so the same statement holds. The term $\log(1/\ell)$ cancels in these differences; a full row bound before this cancellation would lose uniformity.

The scalar $c_\Gamma$ has no cell-tail component, and the bounded multiplier $B$ supplies only a fixed allowance. Therefore a fixed finite $G_0$, independent of $a$, $\ell$, the cell count and the coefficients, satisfies

$$
\boxed{
\|(I-P_\ell)\Gamma p\|_{L^2(\mathbb R)}
\le G_0\|p\|_2,
\qquad
\|\Theta_a(\Gamma p)|_{(-a,a)}\|_2\le G_0\|p\|_2.
}
\tag{T84}
$$

The second estimate follows because the restriction of $P_\ell\Gamma p$ is an odd physical cell-constant vector, killed by $\Theta_a$. It includes the physical endpoint jumps rather than discarding them. The finite step functions are in the operator domain by the same logarithmic Fourier decay used in (T82).

### Orthogonalize the actual pole before estimating it

The actual pole is almost cell-constant as $\ell$ decreases. Bounds on arbitrary coefficients in the raw basis $(\text{cell constants},s_a^{\rm ph})$ would not pay that conditioning. Instead use its exact orthogonal remainder

$$
 w_a=s_a^{\rm ph}-P_a^0s_a^{\rm ph}.
$$

It is nonzero, is odd, has zero integral on each cell, and lies in $\mathcal V_a$. Each $u\in\mathcal V_a$ has the unique orthogonal splitting
$u=p+zw_a$ with $p=P_a^0u$, and
$\|u\|_2^2=\|p\|_2^2+|z|^2\|w_a\|_2^2$.

On every cell the derivative of $s(y)=\sinh(y/2)$ is $s'(y)=\tfrac12\cosh(y/2)>0$, with ratio of maximum to minimum at most $e^{\ell/2}$. The variance identity
$\int_I|s-s_I|^2=(2\ell)^{-1}\iint_{I^2}|s(y)-s(x)|^2dxdy$
therefore gives fixed constants $c,C>0$ such that

$$
 c\ell^2\|s'\|_{L^2(-a,a)}^2
\le\|w_a\|_2^2
\le C\ell^2\|s'\|_{L^2(-a,a)}^2.
$$

Let $J_b$ be every jump of the zero-extended $w_a$, including those at $\pm a$. Interior jumps are differences of neighboring cell averages of $s$. The endpoint deviations have the same cellwise derivative allowance. Summing these estimates gives

$$
\ell\sum_b|J_b|^2
+\ell^2\|(w_a)'_{\rm pw}\|_2^2
\le C\|w_a\|_2^2.
$$

For $0<t<\ell$, a path of length $t$ meets at most one lattice jump. The integrated derivative part has squared norm at most $t^2\|(w_a)'_{\rm pw}\|^2$, and the integrated jump part at most $t\sum_b|J_b|^2$. Larger shifts use the usual $4\|w_a\|^2$ bound. Together with the genuine primitive estimate (T78), this supplies

$$
\boxed{
\begin{aligned}
\|\tau_t w_a-w_a\|_2^2
&\le C\min(t/\ell,1)\|w_a\|_2^2,\qquad t>0,\\
\frac1{2\pi}\int\frac{|\widehat w_a(t)|^2}{(\ell t)^2}dt
&\le\pi^{-2}\|w_a\|_2^2,\\
\frac1{2\pi}\int|\ell t|^{1/2}|\widehat w_a(t)|^2dt
&\le C\|w_a\|_2^2.
\end{aligned}
}
\tag{T85}
$$

For the last line use the classical translation-moment identity: integrating
$\|\tau_t w-w\|^2$ against $t^{-3/2}dt$ is a fixed positive multiple of its Fourier $|t|^{1/2}$ moment. The short-shift bound makes that integral $O(\ell^{-1/2}\|w\|^2)$. No smoothness across a jump, endpoint-free approximation or constant uniform in an unnormalized polar coefficient is assumed.

### The pole remainder also has a width-uniform Gamma row

For $0<\ell\le1$ and $\eta\ne0$,

$$
\left|\tfrac12\log(\ell^2+4\eta^2)\right|^2
\le C\left[
\mathbf1_{\{|\eta|\le1\}}|\eta|^{-2}
+\mathbf1_{\{|\eta|>1\}}(1+|\eta|^{1/2})\right].
$$

Apply this with $\eta=\ell t$, and use (T85), the multiplier split and Plancherel. It gives
$\|[\Gamma-\log(1/\ell)I]w_a\|_2\le G_1\|w_a\|_2$ on the whole line, for a fixed $G_1$.
Since $\Theta_aw_a=0$, restriction and projection remove the subtracted scalar exactly. Combining this with (T84) on the **orthogonal** splitting of $u$ gives a fixed $G_*$ such that

$$
\boxed{
\|\Theta_a(\Gamma u)|_{(-a,a)}\|_2
\le G_*\|u\|_2
\quad\text{for every }u\in\mathcal V_a.
}
\tag{T86}
$$

All constants are independent of the endpoint, the width, the finite rank and the choice of $\lambda$ in (T80). This is a uniform row estimate, not positivity of the Gamma-minus-prime core. The scalar cancellation has been paid separately for both actual orthogonal components, including the near-alignment of the original pole and cell constants.

### The complete finite coupling is now paid in $L^2$

The actual core row retains every $n<e^{2a}$ and both zero-extension prime translations. Reuse their full norm allowance $2W_a$. The rank-one pole has zero tail component because $\Theta_as_a^{\rm ph}=0$. Thus the same coupling for the true core and full form satisfies

$$
\boxed{
\|K_au\|_2\le(G_*+2W_a)\|u\|_2,
\qquad
K_a=\Theta_a C_a\Pi_a,
\qquad
K_a^*K_a\preceq(G_*+2W_a)^2\Pi_a.
}
\tag{T87}
$$

This bound concerns one complete row with its common physical projection. It uses a conservative triangle allowance for the prime terms; it neither independently adjusts their phases nor claims a cancellation between them. It loses their possible favorable common-source interference, but omits none of them. The true coefficient-$2$ pole remains in the finite diagonal below.

Let $H_a$ be the positive operator associated with the closed form restriction to the actual tail $\Theta_a\mathcal H_a$, using (T80), and let
$D_a=\Pi_a C_a\Pi_a-2|s_a^{\rm ph}\rangle\langle s_a^{\rm ph}|$
be the full finite compression. Reuse the exact positive-tail Schur identity, with $S_a^{\rm part}$ the actual finite short from (T83). Equations (T80) and (T87) supply the full finite-operator comparison

$$
\boxed{
\begin{aligned}
S_a^{\rm part}&=D_a-K_a^*H_a^{-1}K_a,\\
0\preceq D_a-S_a^{\rm part}
&\preceq\delta_a\Pi_a,
\qquad
\delta_a=\frac{(G_*+2W_a)^2}{\lambda}.
\end{aligned}
}
\tag{T88}
$$

The inverse is the positive operator of this tail restriction, not an inverse of an unproved positive full old operator. The Gram is the one defined by the complete $L^2$ rows, as in (T82). Unlike the compact-only $H^2$ allowance (T83), (T88) covers **every** vector in the actual finite space with its $L^2$ norm, including arbitrary coefficients and the normalized orthogonal polar remainder. No finite diagonal or short sign has been assumed.

### Moving the tail floor pays a smaller error at an explicit rank cost

The width-uniform proof allows $\lambda$ to grow with the endpoint. Take

$$
\lambda_a=(1+a)(1+W_a)^2,
\qquad
h_a=2\pi e^{c_\Gamma-2W_a-\lambda_a}
$$

and use the same reflected partition and actual pole. For a fixed $C_*$ independent of all parameters,

$$
\boxed{
0\preceq D_a-S_a^{\rm part}
\preceq\frac{C_*}{1+a}\Pi_a,
\qquad
\log\dim\mathcal V_a\sim4a e^{2a}.
}
\tag{T89}
$$

The rank statement follows from (T81) and the same unconditional $W_a\sim2e^a$. At $a=\tfrac12\log k$ its logarithm is asymptotic to $2k\log k$. This is a larger construction than the fixed-$\lambda$ partition with log rank $\sim4\sqrt k$; the increased resolution pays the uniformly smaller **whole-coarse** coupling debit. It is not an efficient finite certificate, a necessary lower cost for RH, or a sign bound. A large rank by itself proves no exhaustion.

There is a direct consumer for the remaining sign obligation. Suppose on an unbounded cofinal family of these actual endpoints one could establish

$$
 D_a\succeq-\epsilon_a\Pi_a,
 \qquad \epsilon_a\ge0,
 \qquad \epsilon_a\longrightarrow0.
\tag{T90}
$$

Then (T88)–(T89) give
$S_a^{\rm part}\succeq-(\epsilon_a+C_* /(1+a))\Pi_a$.
Completing the same positive tail square implies
$\mathcal Q_a(f)\ge-(\epsilon_a+C_* /(1+a))\|f\|_2^2$
for every admitted full vector at those endpoints, since $\|\Pi_af\|\le\|f\|$. Every fixed compact odd test is eventually admitted, with its full energy unchanged by zero extension. Letting the endpoint tend to infinity would therefore give its nonnegative complete Weil energy. The source's restricted odd criterion and exact support closure are separate existing suppliers for the final RH implication under the stated realization bridge.

Thus an asymptotically nonnegative full finite **compression**, allowing small negative finite eigenvalues, is a sufficient input once this complete vanishing coupling debit is paid. It is not necessary to certify a fixed positive gap or exact nonnegative finite barrier at every finite endpoint. No bound (T90) has been established here. The unsigned coupling estimate does not imply it, and a failed conservative finite barrier would not refute the complete form.

The actual finite compression must still retain its complete prime translations, Gamma potential and coefficient-$2$ pole on the common coarse space. Using this compression for the signed estimate at the original Robin maximizer still requires cofinal control of its negative eigenvalues and the source's full collar correspondence. All original coefficients, actual zero real parts, both signs, all heights and multiplicities, elementary correction and strict core are preserved. These are conditional paper-level actual-row and finite-short estimates, without Lean, numerical certification, a full old inverse or a mathematical-priority claim.

## An offcritical zero forces exponential descent of the actual compression

Reuse the compact odd zero-isolation argument in the primary's proof of its restricted Weil criterion, together with the same complete zero-side identity and physical realization used above. The extra estimate here concerns the physical $L^2$ normalization of those witnesses and their transfer to the **actual** finite compression (T88)–(T89). It keeps every actual zero, both ordinate signs and all multiplicities. It does not establish a lower bound for that compression or adopt the source's full RH argument.

### Normalize the isolating bump with a contracting convolution norm

Suppose one actual centered zero is $z_0=\rho_0-1/2=\delta+i\gamma$, $\delta>0$. There are no real nontrivial zeta zeros, so $\gamma\ne0$. Choose a real even nonnegative $\eta\in C_c^\infty(-r_0,r_0)$, $\int\eta=1$, whose bilateral Laplace transform $E(z)=\int\eta(x)e^{zx}dx$ has $d=|E(z_0)|>0$. A sufficiently narrow unit bump supplies this nonvanishing.

For fixed sufficiently large $b$ put

$$
\begin{aligned}
\eta_b(x)&=\tfrac12[\eta(x-b)+\eta(x+b)],\\
R_b&=|E(z_0)\cosh(bz_0)|,\qquad
\psi_b=\eta_b/R_b,\qquad r=b+r_0.
\end{aligned}
$$

Since $|\cosh(bz_0)|^2=\sinh^2(b\delta)+\cos^2(b\gamma)$, one has

$$
\boxed{
|\Psi_b(z_0)|=1,\qquad
q_b:=\|\psi_b\|_1=R_b^{-1}<1,\qquad
\kappa_b:=\frac{2\log R_b}{r}\longrightarrow2\delta
\quad(b\to\infty).
}
\tag{T91}
$$

The limit uses $\log R_b=\delta b+\log(d/2)+o(1)$; it requires no choice of an ordinate phase or a largest zero real part.

Write $\Psi_b$ for the bilateral Laplace transform of $\psi_b$. For this one fixed bump, reuse the source's fixed height cut, even zero-killing polynomial $P$, and real even polynomials $U_M(z)=u_M+v_Mz^2$ with uniformly bounded coefficients. Its real odd compact tests have transforms

$$
F_M(z)=zP(z)U_M(z)\Psi_b(z)^M,\qquad F_M(z_0)=1.
$$

The coefficient bound follows from the fixed invertible real-linear map $(u,v)\mapsto u+vz_0^2$, since $\Im(z_0^2)=2\delta\gamma\ne0$. The existing isolation step includes all other zeros: the polynomial removes the finite head, and a fixed rapid-decay majorant times $q_{\rm tail}^{2(M-M_0)}$, $q_{\rm tail}<1$, pays the whole infinite-height remainder. Thus $\mathcal Q(f_M)\le-2m_{\rho_0}$ for sufficiently large $M$.

Put the fixed-order differential operator corresponding to $zPU_M$ on just one convolution factor. Its $L^2$ norm has an $M$-independent bound, because the bump and polynomial are fixed and the two coefficients of $U_M$ are bounded. Young's inequality then gives fixed $C_b<\infty$ with

$$
\boxed{
\operatorname{supp}f_M\subset[-Mr,Mr],\qquad
\|f_M\|_2\le C_bq_b^{M-1},\qquad
\mathcal Q(f_M)\le-2m_{\rho_0}<0.
}
\tag{T92}
$$

No estimate for a growing derivative order is used. Constants and the starting index may depend on the chosen zero, bump and fixed height cut; uniformity over zero heights is not asserted. The same test has a fixed negative zero response while its physical norm decreases geometrically.

### Transfer the witness to the same full finite matrix

Let $m_a^{\rm odd}$ denote the infimum of $\mathcal Q_a(f)/\|f\|_2^2$ over nonzero admitted real odd tests; no existence of an extremizing vector is needed. Fix $0<\kappa<2\delta$ and choose $b$ with $\kappa_b>\kappa$. At an endpoint $a$, take $M=\lfloor a/r\rfloor-1$, so that the corresponding test is strictly inside the admitted interval. Equation (T92) gives its physical Rayleigh quotient at most $-c_\kappa e^{\kappa a}$ for every sufficiently large endpoint.

Let $u=\Pi_af_M$. It is nonzero, because a vector wholly in the actual positive tail cannot have negative energy. Exact tail completion gives $S_a^{\rm part}(u)\le\mathcal Q(f_M)$, and $\|u\|_2\le\|f_M\|_2$. Dividing the negative energy by the smaller norm strengthens the inequality. The whole-finite comparison (T89), with its original pole and common metric, therefore yields

$$
\boxed{
\lambda_{\min}(D_a)
\le-c_\kappa e^{\kappa a}+\frac{C_*}{1+a}
\le-\tfrac12c_\kappa e^{\kappa a}
\quad\text{for all sufficiently large }a.
}
\tag{T93}
$$

The full infinite-height contribution was paid before this projection. No shifted metric, replacement zero spectrum or whole-old inverse appears in this transfer.

Consequently an actual lower allowance on an unbounded cofinal sequence,

$$
\boxed{
D_{a_j}\succeq-M_j\Pi_{a_j},\qquad M_j\ge0,\qquad
\frac{\log(1+M_j)}{a_j}\longrightarrow0,
}
\tag{T94}
$$

would exclude every offcritical zero. This sufficient input allows growing negative finite eigenvalues; it need not tend to zero as in (T90). More generally a logarithmic allowance rate at most $\nu$ would exclude zeros with $\Re\rho>1/2+\nu/2$, and reflection gives the corresponding left bound. With the arithmetic clock $k=e^{2a}$, an offcritical displacement $\delta$ forces descent at least $k^\eta$ for every $0<\eta<\delta$; (T94) asks for a $k^{o(1)}$ negative allowance. Selecting a cofinal FIB schedule supplies none of this actual joint estimate.

### The available conservative allowance still has rate one

The existing whole Gamma floor, complete prime norm bound and true pole give

$$
\begin{aligned}
\|s_a^{\rm ph}\|_2^2&=\sinh a-a,\\
D_a&\succeq
[c_\Gamma-2W_a-2(\sinh a-a)]\Pi_a.
\end{aligned}
$$

Using the already-retained unconditional $W_a\sim2e^a$, the corresponding nonnegative lower allowance satisfies

$$
\boxed{
M_a^{\rm raw}:=2W_a+2(\sinh a-a)+|c_\Gamma|
\sim5e^a,\qquad
\frac{\log(1+M_a^{\rm raw})}{a}\longrightarrow1.
}
\tag{T95}
$$

It cannot contradict the forced rate $\kappa<2\delta<1$. The vanishing coupling debit pays the finite-short transfer but does not change this finite diagonal allowance. A joint arithmetic estimate reaching (T94), the source's independent full-form correspondence, and the original selected-maximizer signed Robin budget remain unproved. The witness rate and actual-matrix transfer are conditional paper deductions, without mathematical-priority or Lean-certification claims; the sufficient growth interface is not an achieved lower estimate.

## v2: the claimed induction step

The following induction and fold formulas are those of [arXiv:2609.20367v2](https://arxiv.org/abs/2609.20367v2), revised **20 September 2026**, 69 pages. At the arithmetic endpoint $a_k=(\log k)/2$, the source retains the pole term in $A_k=C_k-2|s_k\rangle\langle s_k|$. Lemma 6.27, under the old endpoint's positivity and inverse hypotheses, forms the actual harmonic extension

$$
H_k f=\binom{-A_k^{-1}B_{A,k}f}{f},\qquad
B_{A,k}=B_k-2s_kt_k^*,\qquad T_k=H_k^*A_{k+1}H_k.
$$

Theorem 8.5, printed pp.58–59, claims for every integer $k\ge7$, assuming $A_{k,-}>0$, a lower bound on this same extension by a strictly positive ground-coordinate coefficient plus a nonnegative transverse remainder, strictly positive when the transverse component is nonzero. This is the claimed estimate yielding $T_k>0$. The old-block positivity is an induction hypothesis, not an assumption of all-scale positivity. Theorem 1.2's restricted odd Weil criterion and the endpoint-to-all-support closure are separate consumers of the induction.

The load-bearing comparisons to inspect before any reuse are:

- Theorem 6.53 and Theorem 6.55: simultaneous ground/transverse budgets on the same common complement and the required transverse reserve.
- Lemma 8.1: placement of the full actual Schur response, with its positive saving and negative reference charge attached to the same contribution.
- Lemma 8.2: the homogeneous mixed and aligned-forcing estimate for all complex coefficients, not only a normalized scalar case.
- Lemma 8.4: the common-cut, transported form and endpoint-fold identities for the same harmonic vector, including the pole term, actual forcing and physical-pivot positivity.
- Certificate 6.62 and Certificate 8.3: the base at $Y=7$ and the all-$k$ ground margin, whose stated finite interval verification is paired with an analytic tail.

These are propositions that the source claims to prove. They are not merely extra conjectural hypotheses declared by its author; they also have not become independently verified project premises by being listed here. Checking scalar certificates alone would leave the actual-operator and function-space correspondence obligations untouched.

## v2: debit multiplicity and physical-pivot inputs

The displayed local formulas require a specific reconciliation before they can supply an all-scale estimate. In Lemma 8.4, equations (207)–(212) give two endpoint arms with the same positive target block $P$ and coupling $b$. Completing both squares deducts

$$
2D=2\|P^{-1/2}bx\|^2.
$$

Equation (212) explicitly calls $D=|\widehat h_0|^2/\Pi^{\rm phys}$ the **one-arm** debit. In contrast, (205) and MASTER-P3b use the once-deducted remainder $Q-D=E(1-u)$. At these displayed coefficients, that remainder alone does not bound the two-arm remainder. A reuse must identify the additional payment, or an explicit normalization or allocation that reconciles the same $Q$, $D$ and direct target diagonal. An overall change of units must transport all three together.

A scalar check isolates this issue without claiming to realize an arithmetic endpoint. In the one-defect model of Lemma 6.28, take both pieces to have measure one, $a_-=a_+=1$, $\beta=1/4$, $x_-=1/3$, $x_+=1$. Then the left pivot is $3/4>0$, $\gamma^c=1/3$, $g_-=0$, $h=\Pi^{\rm phys}=2/3>0$, and

$$
Q=D=\frac23,\qquad Q-D=0,\qquad Q-2D=-\frac23.
$$

Equivalently, the two displayed positive arm blocks $P=2/3$ and couplings $b=2/3$, minimized at $t_+=t_-=-1$, give $-2/3$ after subtracting the separately retained target diagonal. These are exact rational values. The example shows that the once-deducted estimate is insufficient for those local displayed formulas; it is **not** a counterexample to the actual Weil operator, nor does it show that all the other reserves in the complete argument fail.

The sign needed for the physical pivot is a separate input. With the notation of (124)–(135), positive $|R|,J$ and $1-\beta I>0$ give

$$
\Pi^{\rm phys}
=\frac{|R|}{J}\frac{1-\beta(I+J)}{1-\beta I}.
$$

Thus the old left-block condition alone does not supply the numerator's positivity. The algebra in Lemma 6.28 is valid under its stated positive-pivot condition; the relation $g=A^{\rm pre}x$ transports the forcing but does not establish that sign. The actual compression/shorting map must identify this pivot as one whose positivity follows from the permitted induction inputs. The review has not completed that identification. This is an unclosed proof input, not a claim that an old-block induction hypothesis is inherently circular.

## v2: a same-vector payment interface

The original square completion (209)–(212) retains two nonnegative arm squares. Write their sum as

$$
\mathcal S_k[F]=\sum_{\pm}
\|P_k^{1/2}t_\pm+P_k^{-1/2}b_kx_k\|^2.
$$

At the displayed coefficients, its exact accounting is

$$
\Phi_k=\mathfrak B_k|\gamma_k(f)|^2+\mathcal S_k[F]+Q_k-2D_k.
$$

Lemma 6.61 states the one-debit identity on the identified normalized vector $F_k^\#=H_kf_k^\natural$. Lemma 8.4 asserts the same identity on its general harmonic vector. Write $\mathcal C_k[F]=Q_k[F]-D_k[F]$. The displayed fold remainder is $\mathcal S_k[F]+\mathcal C_k[F]-D_k[F]$. Granting the source identification on the same $F$, it writes $\mathcal C_k=E_k(1-u_k)$ when $E_k>0$. The interface below uses $Q_k-D_k$ directly, so it remains meaningful at $E_k=0$ without dividing by $E_k$. This is a conditional accounting of the displayed form, not a verified transport identity for the actual Weil operator.

There is further coefficient slack in the source's parent-loss estimate. With $w_k=\log(1+1/k)$, put

$$
\mathcal L_k=\frac{439}{250}\sum_m\chi_m+\frac52W_k,
\qquad
\delta_k=-\log(kw_k)+\frac{439}{250}
\left(\frac{\sum_mV_{k,m}}{\log2}-\sum_m\chi_m\right).
$$

The coefficients in (203), (204) and MASTER-P3c give

$$
\mathfrak B_k-\mathcal L_k=\mathfrak g_k^{\rm M+}+\delta_k.
$$

The source bounds $0<kw_k<1$ and $\chi_m\le V_{k,m}/\log2$ make $\delta_k$ nonnegative. Nonnegative unused terms also arise from the two Young inequalities in Lemma 8.2 and from any excess of the exact inherited pivot over its certified floor. None of these sign statements supplies a comparison with the remaining $D_k$.

Throughout the proposed interface, $k$ is an integer at least seven, $A_{k,-}\succ0$, $f\in\mathcal K_k$, and $F=H_kf$ is the exact full-operator harmonic extension with the pole retained. Retain the order in Lemma 8.4: complete full-form transport, fixed-target gauge, simultaneous common-complement source short, then root-adapted endpoint fold. The one-defect and forcing identifications of Lemma 6.28, its positive multiplication coefficients, $1-\beta_kI_k>0$, $J_k>0$, $\Pi_k^{\rm phys}>0$, and the arm block $P_k\succ0$ must all hold in those coordinates. These correspondence and positive-pivot inputs remain unverified here; none is inferred from positivity of the future block.

A proposed unused remainder $\mathcal U_k$ is admissible only after establishing the common lower-form estimate

$$
\langle F,A_{k+1,-}F\rangle\ge
(\mathfrak g_k^{\rm M+}+\delta_k)|\gamma_k(f)|^2
+\mathcal R_k^\perp[f]+\mathcal S_k[F]+\mathcal U_k[F]
+Q_k[F]-2D_k[F].
$$

This lower bound is itself an unverified actual-family obligation. Conditional on it, a sufficient payment preserving the advertised ground coefficient and transverse reserve is

$$
D_k[F]\le\mathcal C_k[F]+\delta_k|\gamma_k(f)|^2
+\mathcal S_k[F]+\mathcal U_k[F]
\qquad\text{for every }f\in\mathcal K_k.
$$

Here $\mathcal U_k$ may contain only explicitly identified, proved nonnegative Young-residual or pivot-excess terms retained in that lower bound. Each must be disjoint from the expenditures already made in MASTER-P2 and the $3/5+2/5$ parent allocation, and from $\mathcal S_k$, the coefficient slack $\delta_k|\gamma_k(f)|^2$, and the transverse reserve $\mathcal R_k^\perp$ supplied by Theorems 6.53 and 6.55. It is not defined as the unknown difference. Taking $\mathcal U_k=0$ introduces no additional reserve; a nonzero choice needs the displayed lower-form proof. This interface is sufficient for the stated allocation scheme; positivity could also follow from a different allocation that spends part of the claimed ground margin. It is not asserted to be necessary for RH or for operator positivity.

The source reserves have distinct existing uses:

| Source input | Existing allocation | Additional obligation before using it for $D_k$ |
|---|---|---|
| Lemma 8.1, MASTER-P2 | Comparator saving and its negative reference charge are one inherited-response contribution. | Retain both terms; the saving is not an independent positive summand. |
| Lemma 8.2 | The certified inherited surplus is split $3/5+2/5$ to pay mixed and aligned forcing. | Identify the unused remainder and compare it with $D_k$ on the actual harmonic response. |
| Theorems 6.53 and 6.55 | The transverse budget supplies the reserved transverse term. | Prove any proposed reallocation while preserving the claimed transverse conclusion. |
| Lemma 8.4, (213) | One target diagonal splits into ground and transverse parts. | Keep the split and both expenditures in the same coordinates. |

The source does not identify an extra factor-of-two normalization in (209)–(213): the symmetric coupling is explicitly $\sqrt2\,b_k$, and the diagonal is retained once. No same-vector payment satisfying the interface above has been verified here. Harmonic restrictions could make the arm squares or parent remainders large enough; their quantitative consequence remains unverified. This narrows the reuse obligation without producing an actual-arithmetic counterexample or deciding the source's claimed RH conclusion. The coefficient calculation and conditional scalar accounting do not constitute new mathematical estimates.

The [v2 supplementary archive](https://doi.org/10.5281/zenodo.22864087), file `The_Three_Gates_Supplementary_V2.zip`, contains a Gate-II audit of full-comb scalarization. That audit explicitly limits its verdict to that particular risk and says it does not independently reprove every theorem. Its reported PASS therefore does not verify this second-arm payment. The archive describes its `master/` programs as finite scalar sweeps and its `Y7_end_to_end/` calculation as a conservative base-endpoint replication; those stated scopes do not supply the missing all-step, same-vector lower bound. These computations have not been rerun here.

## Full-form transport benchmarks and the v2 correspondence input

Proposition 5.3 must be read as an obligation about the whole form, including its diagonal. For a change of variables $x=\phi(u)$ with $J=\phi'>0$ and $g(u)=\sqrt{J(u)}f(\phi(u))$, substitution in the singular difference expression produces

$$
K(\phi(u),\phi(v))
\left|\sqrt{J(v)}g(u)-\sqrt{J(u)}g(v)\right|^2.
$$

Using only the transported off-diagonal kernel $\sqrt{J(u)J(v)}K(\phi(u),\phi(v))$ in an ordinary $|g(u)-g(v)|^2$ form leaves a multiplication term to account for, together with the transported endpoint potential. The exponential kernel identities in Lemma 5.1 do not by themselves perform this diagonal comparison. Before applying the later one-cell lower form, its full transported potential must be identified or bounded in the same coordinates. The bounded review has not completed the identification of the source's $c_A$ with all the later collar and fixed-target forms. No failure of the entire RH claim follows merely from this outstanding correspondence.

The source formulas give a specific normalization benchmark for this interface. Denote the archimedean form in (61), with the pole and prime terms excluded, by $\mathfrak a_{\mathrm{arch},a}$. For $a>0$, use the affine unitary

$$
(Tf)(t)=\sqrt2\,f(2t-1),\qquad 0<t<1.
$$

On the smooth compactly supported core, substitution in (12)–(15), (50) and (62) gives

$$
\mathfrak a_{\mathrm{arch},a}[T^{-1}g]
=\mathfrak b[g]+\bigl(c_0(a)-\log2\bigr)\|g\|_2^2
-\langle g,K_{\gamma,2a}^{(0,1)}g\rangle,
\qquad c_0(a)-\log2=-\log(4\pi a)-\gamma,
$$

where $K_{\gamma,2a}^{(0,1)}$ has kernel $2a\rho(2a|t-s|)$. The singular difference energy retains its coefficient, while

$$
V(2t-1)=-\log2-\frac12\log\bigl(t(1-t)\bigr).
$$

The original odd domain becomes $g(1-t)=-g(t)$. Extension of this core calculation requires the actual transported closed-form domain and common form-core contract. This affine map is not identified with the exponential $U_A$ or the paper's complete collar gauge. The benchmark states which scalar and regular-kernel terms occur before that identification; it neither supplies a new lower bound nor contradicts Proposition 5.3. Reusing the later $\mathfrak b$ estimates still requires the complete realization and allocation of these terms in the same direct/source forms. The displayed calculation is paper-level source bookkeeping, without a Lean validation of the integral or domain transport.

There is also a benchmark in the actual parent-cell coordinate of §6.9. Transport the same archimedean formula by $R_a$ from (8), before odd restriction. Its physical gamma kernel is $\rho(|y-z|)$, and its multiplication coefficient is

$$
c_0(a)+V(y/a)=-\log(2\pi)-\gamma-\frac12\log(a^2-y^2).
$$

Write $\mathfrak h_J$ for the singular quarter difference form on an interval $J$. Let $I=(\ell,r)\subset(-a,a)$, $w=r-\ell$, $f\in C_c^\infty(I)$, and let $E_If$ be its zero extension. The exterior strips give

$$
\mathfrak h_{(-a,a)}[E_If]-\mathfrak h_I[f]
=\frac12\int_I\log\frac{a^2-y^2}{(y-\ell)(r-y)}|f(y)|^2\,dy.
$$

The physical endpoint potential is $-\tfrac12\log(a^2-y^2)$; it cancels the numerator in this strip contribution. With $g(u)=\sqrt w\,f(\ell+wu)$, the resulting compression is

$$
\mathfrak a_{\mathrm{arch},a}^{\mathrm{ph}}[E_If]
=\mathfrak b[g]-\bigl[\log(2\pi w)+\gamma\bigr]\|g\|_2^2
-\langle g,K_{\gamma,w}^{(0,1)}g\rangle,
\qquad K_{\gamma,w}^{(0,1)}(u,v)=w\rho(w|u-v|).
$$

For a Mellin parent $C_m=[m,m+1)$ within $[1,e^{2a}]$, use $t=e^{y+a}$. Its physical interval is $I_m=(\log m-a,\log(m+1)-a)$, with $w=w_m$. The coordinate $u=\log(t/m)/w_m$ is the one used in (103)–(104). This calculation is a compression, whereas Theorem 6.53 takes an infimum over a free common complement. For the same form, prescribed data and admissible complement, zero extension is only one competitor and gives an upper comparison for that infimum. The physical compression has not been identified with the theorem's short of $\mathfrak b$. A nonsymmetric single-parent test also needs its reflected component and all cross terms to become an odd test. The pole and prime terms are excluded from these archimedean benchmarks; no counterexample to the actual odd Weil form is asserted.

The remaining realization must specify its full potential, starting interval, preceding map from the odd physical space, and relation between $A$, $a$ and $w_m$. The displayed proof of Proposition 5.3 does not identify these data. Lemma 6.16 preserves the target ground line and its orthogonal splitting; that alone is not a transformed-potential identity. Lemma 6.51 and Theorem 6.53 calculate on the already-specified $\mathfrak b$, and Lemma 8.4 invokes Proposition 5.3 again. These source dependencies locate the missing correspondence without proving that no such correspondence can exist.

The [existing small-support spectral supplier](suzuki2026screw.md) and [localization account](frankliebseiringer2006hardy.md) already cover the corresponding basic boundary energy and its small-window use. They should be reused; neither supplies this paper's all-scale collar correspondence. The supplementary scalarization audit limits its PASS to the stated scalarization risk and does not independently establish the complete diagonal identification.

## Relation to the FIB research gap

The retained-old-block, mixed-coupling and Schur-induction architecture is standard and is explicitly attempted at all scales in this source. Naming the support schedule after Fibonacci therefore supplies no architectural novelty. The project's [exact block reduction](../../D5/S3/Weil/ZetaLinear/ExactStickyReduction.lean) and [golden positivity induction](../../D5/S3/Weil/TestFunctions/GoldenPositivityInduction.lean) remain reusable under their own assumptions; this review did not rebuild them.

For an actual finite positive old block $H$, the additional estimate is $B^*H^{-1}B\preceq D$ for the matching new block and coupling; a semidefinite old block also needs the appropriate range condition. This source's claimed budget bridges are relevant candidates for detailed comparison with that obligation. They are not adopted as a supplier that has already closed it. The local scalar audit does not settle the full comparison. No external certificates, prime or zero samples, or Lean declarations were produced for this review.
