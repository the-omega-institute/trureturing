---
bibkey: rostampour2026geometricduality
authors: Mostafa Rostampour
year: 2026
title: Geometric Duality and Incremental Variational Principles for Thermodynamic Transport
doi: null
url: https://arxiv.org/abs/2612.03710v1
claim: "Section 6.3 gives the frozen nonseparable Schur functional. Remark 6.9 and Section 10.2 leave nonlinear coupled and boundary-driven entropy inequalities open."
strata_touched:
  - D5/S3/Weil/ZetaLinear/SchurComplementAssociativity
license: citation-only
triage: anchor
---

# Actual entropy at a nonseparable open boundary

## Source and scope

Rostampour's [Section 6.3, Eqs. (55)–(59)](https://arxiv.org/html/2612.03710v1#S6.SS3)
gives a positive frozen quadratic functional with mixed block coupling.
Theorem 6.8 in Section 6.5 treats nonlinear separable, no-flux steps;
Remark 6.9 and [Section 10.2](https://arxiv.org/html/2612.03710v1#S10.SS2)
explicitly leave the coupled and boundary-driven entropy extension open.
The analytic construction below addresses that question for an explicitly
chosen Bregman protocol. The existing Lean theorem covers elimination of
bounded operators. [Analytic proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1376#issuecomment-7387888549)

## Protocol and the two traces

Let $H=H^1(\Omega;\mathbb R^m)$ on a bounded Lipschitz domain,
$Bz=z+M\nabla z$ with $M\in L^\infty$, and let $L$ be bounded,
symmetric and uniformly positive. Assume $\varphi\in C^2(\mathbb R^m)$,
$0<\alpha\mathrm{Id}\le\varphi''\le\beta\mathrm{Id}$, set
$\psi=\varphi^*$, $\Phi(e)=\int_\Omega\varphi(e)$ and $S_{\rm sys}=-\Phi$.
For $\Delta t>0$, $e^{\rm old}\in L^2$ and $I^{\rm old}=\varphi'(e^{\rm old})$, choose the unique
minimizer over $H$ of

$$
\int_\Omega D_\psi(Bz\Vert I^{\rm old})
+\frac{\Delta t}{2}\int_\Omega\nabla z^T L\nabla z
+\Delta t\,P(\gamma z).
$$

Here $D$ denotes Bregman divergence and $\gamma z$ the Sobolev test trace.
Use $P(y)=\langle g,y\rangle_\partial$ for prescribed outward flux
$g\in L^2(\partial\Omega)$, or
$P(y)=\tfrac12\langle K(y-R),y-R\rangle_\partial$ for a passive reservoir,
with bounded symmetric $K\ge0$ and $R\in L^2(\partial\Omega)$.
Coercivity follows from $\|z\|_2\le\|Bz\|_2+\|M\|_\infty\|\nabla z\|_2$;
weak lower semicontinuity gives existence and strong convexity gives uniqueness.
Set $I^+=Bz$, $e^+=\psi'(I^+)$ and $\delta=e^+-e^{\rm old}$. The step is

$$
\langle\delta,Bv\rangle+\Delta t\langle L\nabla z,\nabla v\rangle
+\Delta t\langle g,\gamma v\rangle_\partial=0\qquad(v\in H),
$$

where the reservoir law is $g=K(\gamma z-R)$. The physical flux is
$J=-L\nabla z-M^*\delta/\Delta t$ with weak outward trace $g$. Constant tests give $\int_\Omega\delta=-\Delta t\int_\partial g$.
Testing by $z$ gives the exact identity

$$
\Delta S_{\rm sys}-\Delta t\langle g,\gamma z\rangle_\partial
=D_\Phi(e^{\rm old}\Vert e^+)+\Delta t\|\nabla z\|_L^2.
$$

The physical negative-entropy intensity is $I^+$, whose actual trace
$\gamma I^+$ need not exist or equal $\gamma z$. When it exists, the
physical boundary contribution $-\Delta t\langle g,\gamma I^+\rangle_\partial$
adds the defect $-\Delta t\langle g,\gamma I^+-\gamma z\rangle_\partial$
to the right-hand side. Static Schur positivity gives no sign for this term.

Trace matching holds if $M$ vanishes on a boundary collar, while $M$ may
remain nonzero in the interior. Then arbitrary prescribed outward fluxes
give the physical entropy lower bound, including nonzero net flux. For
reservoir entropy change $-\Delta t\langle g,R\rangle_\partial$, the exact total is

$$
\Delta S_{\rm sys}-\Delta t\langle g,R\rangle_\partial
=D_\Phi(e^{\rm old}\Vert e^+)+\Delta t\|\nabla z\|_L^2
+\Delta t\langle K(\gamma I^+-R),\gamma I^+-R\rangle_\partial\ge0.
$$

The data $g$, or $K,R$, may change arbitrarily between steps within these
spaces, including protocols with nonzero net flux. Each step retains the stated coefficient and trace
assumptions. For correspondence with the frozen functional, additionally
require $I^{\rm old}\in\operatorname{ran}B$. With $Bz^{\rm old}=I^{\rm old}$,
$D=(\Delta t L)^{-1}$, $C=MD$, $S=\varphi''(e^{\rm old})$ and
$T=S+CD^{-1}C^*$, the interior second variation is exactly Eq. (55),
$\|Bu\|_{S^{-1}}^2+\|\nabla u\|_{D^{-1}}^2$. Its gradient linear term
matches Eq. (56) with $j=-L\nabla z^{\rm old}$. This local frozen
correspondence does not derive the chosen nonlinear protocol from every
constitutive mixed Hessian.

## Sharp scalar interval boundary condition

For bounded scalar $M$ on $(0,1)$, define the left actual trace by
mean-square convergence over shrinking intervals. Then

$$
\forall z\in H^1(0,1),\quad
\lim_{\varepsilon\downarrow0}\frac1\varepsilon
\int_0^\varepsilon|Bz-z(0)|^2=0
\quad\Longleftrightarrow\quad
|M(x)|=O(\sqrt{x})\ \text{essentially near }0.
$$

The right endpoint has the exact condition $|M(x)|=O(\sqrt{1-x})$.
Thus matching at both endpoints is equivalent to
$|M(x)|=O(\sqrt{\operatorname{dist}(x,\partial(0,1))})$ near the boundary.
For sufficiency,
$\varepsilon^{-1}\int_0^\varepsilon|Mz'|^2\le C^2\int_0^\varepsilon|z'|^2\to0$.
For necessity, derivatives exhaust $L^2$. Uniform boundedness applied to
$w\mapsto\varepsilon^{-1/2}\mathbf1_{(0,\varepsilon)}Mw$ forces
$\operatorname*{ess\,sup}_{(0,\varepsilon)}|M|\le C\sqrt\varepsilon$,
and hence the stated pointwise essential bound. In particular Lipschitz
$M$ vanishing at both endpoints suffices without vanishing on a collar.

For smooth scalar $M,L$ on $[0,1]$ with $L>0$, nonnegative actual entropy for every
quadratic-entropy step, arbitrary compatible old data and prescribed
fluxes holds exactly when $M(0)=M(1)=0$. A nonzero endpoint permits a
concentrated flux derivative with unbounded negative boundary defect,
bounded bulk dissipation and vanishing Bregman defect. The weaker
stationary criterion for the lower bound by bulk dissipation alone is
$M(1)/L(1)\ge M(0)/L(0)$; it does not control dynamic steps.

## Constant coupling and fixed balanced fluxes

Take $\varphi(e)=e^2/2$ and $\Delta t=L=M=1$. For integers $n\ge2$, let
$h(s)=-s(1-s)^2$ on $[0,1]$ and zero for $s\ge1$, and set

$$
F(x)=1+n^{-2}h(n^3(1-x)),\qquad z'=F-F',\qquad
I^+=e^+=z+z',\qquad e^{\rm old}=I^+-F'.
$$

Then $\delta=F'$, $F=z'+\delta$ and the weak step holds with fixed
balanced outward fluxes $(g_0,g_1)=(F(0),-F(1))=(1,-1)$.
Every $L^2$ old intensity has an $H^1$ preimage under $v\mapsto v+v'$.
The frozen block has $T=2$, $C=D=S=1$ and is strictly positive. The
constructed step is the unique minimizer. The actual trace has
$z'(0)=1$ and $z'(1)=1-n$, which give boundary defect $-n$. Direct integration yields

$$
\Delta S_{\rm sys}-\sum_{i=0}^1g_iI^+(i)
=1-n+\frac1{5n}-\frac1{6n^5}+\frac1{105n^7}<0.
$$

This tends to $-\infty$, while bulk dissipation tends to $1$ and
$D_\Phi(e^{\rm old}\Vert e^+)=1/(15n)\to0$. Even constant positive
Schur data and fixed balanced fluxes cannot replace trace control.

## Gradients of the actual intensity and the auxiliary potential

For steady unit through-flow and $L=1$, the physical supply is
$1+M(1)-M(0)$ and $I'=1+M'$. The bound by $\int|I'|^2$ holds exactly
when $M(1)-M(0)+\int |M'|^2\le0$. For $M=x(1-x)/2$ the traces match
and the physical supply equals the constitutive bulk dissipation of $1$.
The integral of $|I'|^2$ equals $13/12$. A bound using the gradient of
$I$ therefore requires its own constitutive relation. The preceding
entropy identity uses the force $\nabla z$.

## Finite quantum Schur step and conserved PSD records

The analytic proof registered in [request #1379](https://github.com/the-omega-institute/trureturing-requests/issues/1379)
uses a finite product $H$ of Hermitian matrix spaces with pairing
$\langle X,Y\rangle=\sum_i w_i\operatorname{Tr}(X_iY_i)$, $w_i>0$.
Let $C$ be the PSD cone, $C^\circ$ its positive definite profiles,
$G:H\to E$ real-linear into a finite-dimensional real inner-product space,
$K=\ker G$, and $\pi_K$ the orthogonal projection onto $K$.
Take real-linear $M:E\to H$, $B=\mathrm{Id}+MG$, symmetric positive definite
$L$ on $E$, $\tau>0$, $\rho\in C$, $f\in H$, and $b=\pi_K(\rho-\tau f)$.
With $0\log0=0$, put $\Phi(R)=\sum_i w_i\operatorname{Tr}[R_i(\log R_i-I)]$
on $C$ and $+\infty$ otherwise. Its conjugate is
$\Phi^*(X)=\sum_i w_i\operatorname{Tr}e^{X_i}$. Consider

$$
F(z)=\Phi^*(Bz)-\langle\rho,Bz\rangle
+\frac\tau2\|Gz\|_L^2+\tau\langle f,z\rangle.
$$

If $b\in\pi_K(C^\circ)$, $F$ has a unique minimizer and
$\sigma=e^{Bz}>0$ satisfies $\pi_K\sigma=b$. If
$b\in\pi_K(C)\setminus\pi_K(C^\circ)$, its infimum is finite but no finite
full-space potential attains it. If $b\notin\pi_K(C)$, then
$\inf F=-\infty$, including infeasible records in $\overline{\pi_K(C)}$.
To prove the first two alternatives, write $z=k+y\in K\oplus K^\perp$.
Fenchel comparison with any feasible $R$ cancels the linear term in $k$;
the transport quadratic bounds $y$ on sublevels. For $R>0$, its spectral
floor controls negative eigenvalues of $k$, while trace exponential controls
positive ones, since
$\operatorname{Tr}e^{k_i+(By)_i}\ge e^{-\|(By)_i\|}\operatorname{Tr}e^{k_i}$.
Thus sublevels are compact. Strict convexity follows from strict convexity
of trace exponential and $\ker B\cap\ker G=\{0\}$; stationarity along $K$
requires a strictly feasible record. For the third alternative,
$J(b)=\inf\{\Phi(R):R\in C,\ \pi_KR=b\}$ is closed convex because $\Phi$
is bounded below with compact sublevels. On $K$, $J^*=\Phi^*$, so
biconjugacy gives $\inf_{k\in K}F(k)=-J(b)=-\infty$ for infeasible $b$.

For feasible $b$, let $P_i$ project onto the span of all feasible local
supports and set $(C_PX)_i=P_iX_iP_i$. A finite convex average gives a
feasible $R$ positive definite on every nonzero $P_i$. Replace only
$\Phi^*(Bz)$ by $\sum_i w_i\operatorname{Tr}_{P_i}\exp_{P_i}((C_PBz)_i)$,
with trace zero when $P_i=0$, and call the result $F_P$. Then
$\inf_H F=\min_H F_P$, with the original linear terms and transport
quadratic unchanged. Coercivity in $(y,C_Pk)$ and strict convexity give a
unique minimizing class modulo $K\cap\ker C_P$. Consequently both
$\sigma_i=\exp_{P_i}((C_PBz)_i)$, extended by zero, and $Gz$ are unique,
and $\pi_K\sigma=b$.

For equality of infima, compression interlacing gives $F\ge F_P$.
Starting from full support $Q$, if no feasible profile is positive definite
on $Q$, separate $b$ from the open image of such profiles in
$U=\pi_K(H_Q)$, where $H_Q$ consists of profiles supported on $Q$.
This yields $k\in U\subset K$ with
$\langle b,k\rangle=0$ and nonzero $W=C_Qk\ge0$. Every feasible profile
is supported on $Q'=\ker W$ inside $Q$. Along $z-tk$, $Gz$ and the total
linear term stay fixed, since $Bk=k$. For Hermitian $X$ and $W\ge0$,
$\operatorname{Tr}e^{X-tW}\downarrow
\operatorname{Tr}_{\ker W}e^{P_{\ker W}XP_{\ker W}}$.
Interlacing gives the lower bound. Absorbing off-diagonal blocks by Young's
inequality with $\varepsilon=t^{-1/2}$ gives a block-diagonal upper bound
whose kernel block converges to the compression of $X$ and whose complementary
block tends uniformly to $-\infty$. Min-max proves the upper limit.
Each reduction therefore preserves the infimum and the
same transport quadratic. Strict rank decrease ends at $P$.

Set $S=-\Phi$. At either a full or reduced minimizer, a finite balance
requires $\operatorname{supp}\rho_i\subseteq P_i$ at every vertex (take
$P_i=I$ in the full case). With spectral logarithms on the reference support,
$D_{\rm ext}(A\Vert B)=\operatorname{Tr}A(\log A-\log B)-\operatorname{Tr}A+
\operatorname{Tr}B$, and $D_{\rm ext}=+\infty$ without support containment,
testing the weak equation by $z$ gives

$$
S(\sigma)-S(\rho)-\tau\langle f,z\rangle
=\sum_i w_iD_{\rm ext}(\rho_i\Vert\sigma_i)+\tau\|Gz\|_L^2.
$$

If old support exceeds $P$, the convex minimizer and equality of infima
still hold, but this usual extended relative entropy is infinite.
The finite actual intensity on the reduced support is $C_PBz=\log_P\sigma$.
Its boundary supply matches exactly when
$\langle f,z\rangle=\langle C_Pf,C_PBz\rangle$; sufficient conditions are
$f=C_Pf$ and $\langle f,MGz\rangle=0$. With old support contained in $P$,
$\langle f,z\rangle$ is invariant under $K\cap\ker C_P$. For full support
the matching condition is precisely $\langle f,MGz\rangle=0$.
A connected graph gradient with constant matrix kernel tests positivity
of the weighted total prescribed matrix; a kernel spanned only by the identity
profile tests weighted total trace. Strict positivity characterizes the attained
full-space case in each respective record. This is an analytic application of the Gibbs and relative entropy identities.

### Channel records

For a channel Choi operator $J$ with $\operatorname{Tr}_{\rm out}J=I_{\rm in}$,
take the input marginal observables $A\otimes I_{\rm out}$ in $K$ and
include the other tomography observables being retained. These pairings
and positivity define the fiber of compatible channels. The identity
observable fixes the trace and ensures closedness of the projected
positive cone. Strict feasibility means that the fiber contains a
positive definite Choi operator. At singular feasible readings the
support reduction selects a Choi operator in the same fiber. Uniqueness
of the variational choice follows from the specified objective.
Uniqueness from the observations alone requires a singleton fiber.
