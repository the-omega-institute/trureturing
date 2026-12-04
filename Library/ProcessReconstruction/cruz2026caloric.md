---
bibkey: cruz2026caloric
authors: Clebson Cruz
year: 2026
title: Information-Geometric Bound for the Caloric Effect
doi: 10.48550/arXiv.2612.03866
url: https://arxiv.org/abs/2612.03866v1
claim: "The paper bounds the equilibrium caloric response through Kubo covariance. Section V asks for an extension to finite-time driving with system–environment interactions."
strata_touched:
  - D5/S3/Quantum/ProcessReconstruction/GibbsHiddenProcess
license: citation-only
triage: anchor
---

# Sharp finite-time caloric bounds for a driven qubit with Gibbs resets

The equilibrium response in Cruz depends on the Kubo covariance of the Hamiltonian and generalized force. A finite-time extension in a driven qubit with Gibbs resets gives sharp bounds on entropy, heat, input work and the information in a reset record. The proof treats the instantaneous gap and reset rate as prescribed functions of the physical clock. [Cruz, §V](https://arxiv.org/html/2612.03866v1#S5)

## Model and sharp bounds

Set $\hbar=k_B=1$. Fix $\beta>0$, a positive continuously differentiable gap $\Delta(t)$, a continuous reset rate $\gamma(t)\ge0$, and an integrable angular speed cap $v(t)\ge0$ on $[0,T]$. Write $\ell(t)=\int_0^t v(u)\,du$ and assume $\ell(T)\le\pi$. Let $n(t)$ range over the absolutely continuous unit axes starting at a fixed $n_0$ with $\lVert n'(t)\rVert\le v(t)$ almost everywhere. The terminal axis is free. With $\boldsymbol{\sigma}$ the Pauli vector, set
$$
H_t=-\frac{\Delta(t)}2 n(t)\cdot\boldsymbol{\sigma},\qquad
\omega_t=\tfrac12(I+p(t)n(t)\cdot\boldsymbol{\sigma}),\qquad
p(t)=\tanh(\beta\Delta(t)/2).
$$
The dynamics start at $\rho_0=\omega_0$ and follow $\rho'_t=-i[H_t,\rho_t]+\gamma(t)(\omega_t-\rho_t)$. On general matrices the reset term is $\gamma(t)(\operatorname{Tr}(X)\omega_t-X)$. At fixed time its Heisenberg reset map $A\mapsto\operatorname{Tr}(\omega_t A)I$ is the orthogonal projection onto the scalars for the Gibbs GNS inner product. This gives instantaneous GNS symmetry of the dissipator.

Let $G(t)=\int_0^t\gamma(u)\,du$. Implement the evolution by coherent propagation interrupted by Poisson resets at rate $\gamma$. At an event at $s$ the system is prepared in $\omega_s$. The probability law of the last reset time $R_t$, with $0$ recording no reset, is
$$
\mu_t(ds)=e^{-G(t)}\delta_0(ds)+\mathbf1_{(0,t)}(s)\gamma(s)e^{-(G(t)-G(s))}\,ds.
$$
The mixture of unitary propagation from the initial state and from each last reset gives the master equation. This realization yields a classical environment record with the same law for every drive.

Write $s(q)=h_2((1+q)/2)$ for the qubit entropy at Bloch radius $q$, with natural logarithms. Define $z(t)=\int p(s)e^{i\ell(s)}\,\mu_t(ds)$ and $b(t)=\operatorname{Re}(e^{-i\ell(t)}z(t))$. The maximum system entropy is $s(|z(t)|)$, and the maximum energy is $-\Delta(t)b(t)/2$. The same physical drive attains both maxima at every prefix. Its bath heat and input work attain the maxima
$$
Q_{\mathrm{bath}}^*(t)
 = \int_0^t\frac{\gamma(u)\Delta(u)}2\bigl[p(u)-b(u)\bigr]\,du,\qquad
W^*(t)=-\frac{\Delta(t)}2 b(t)+\frac{\Delta(0)}2 p(0)+Q_{\mathrm{bath}}^*(t).
$$
Here positive $Q_{\mathrm{bath}}$ denotes energy transferred to the bath. With this convention the same drive maximizes the entropy production $S(\rho_t)-S(\rho_0)+\beta Q_{\mathrm{bath}}(t)$.

## Proof and optimizer

Write $[x]_\times y=x\times y$ for the cross-product map. The Bloch vector $r(t)$ obeys $r'=-\Delta[n]_\times r+\gamma(pn-r)$. Let $R$ be the rotation satisfying $R'=-\Delta[n]_\times R$ and $R(0)=I$. In the interaction picture $m=R^{-1}n$ and $a=R^{-1}r$. The instantaneous coherent rotation fixes its own axis, so $m'=R^{-1}n'$ and the speed cap is unchanged. Solving $a'=\gamma(pm-a)$ yields $a(t)=\int p(s)m(s)\,\mu_t(ds)$. Conversely, any admissible interaction-picture axis $m$ determines a physical drive by solving $R'=-\Delta R[m]_\times$ and setting $n=Rm$. This rotation satisfies the original coherent equation and the physical speed is $\lVert n'\rVert=\lVert m'\rVert$.

Spherical distance between $m(s)$ and $m(u)$ for $s\le u$ is at most $\ell(u)-\ell(s)\le\pi$. Monotonicity of cosine gives
$$
m(s)\cdot m(u)\ge\cos(\ell(u)-\ell(s)).
$$
Integrating twice with positive weights $p\,d\mu_t$ yields $\lVert a(t)\rVert^2\ge|z(t)|^2$. Integrating once against the terminal axis yields $a(t)\cdot m(t)\ge b(t)$. Choose a unit $e$ perpendicular to $n_0$. The interaction-picture great circle $m_*(s)=\cos(\ell(s))n_0+\sin(\ell(s))e$ attains every pairwise bound and uses the full speed cap. Its physical drive is the inverse transform above. The entropy decreases with the Bloch radius, and the energy is $-\Delta(t)r(t)\cdot n(t)/2$. Thus this drive attains both maxima.

Only the dissipator contributes to $\operatorname{Tr}(H_t\rho'_t)$. Its contribution is $-\gamma(t)\Delta(t)[p(t)-r(t)\cdot n(t)]/2$. Time integration gives heat with the stated sign, and the absolutely continuous energy balance gives the work formula. All prefixes share the extremizer, so the accumulated heat, work and entropy production have the stated common maximizer.

If $\mu_t$ has full support and $0<\ell(t)\le\pi$, equality in the entropy bound forces equality in every pairwise dot product by continuity. Choose $u$ such that $0<\ell(u)<\pi$. The dot products with $m(0)$ and $m(u)$ give the plane components $\cos(\ell(s))$ and $\sin(\ell(s))$ in the oriented basis determined by these vectors. The components already have squared norm one, giving the great-circle parametrization. Equality for energy also forces the terminal spherical distance from $m(0)$ to equal $\ell(t)$ because the no-reset atom has positive weight. The speed cap then forces the path to traverse a shortest geodesic at cumulative length $\ell(s)$. For an antipodal endpoint the same argument applied to proper subarcs gives a great semicircle.

## Information left by a coarsened reset record

Fix a finite observation $Y$ obtained from $R_t$ by a stochastic kernel $K(y\mid s)$ that acts only on the timestamp. The probability $P_y=\int K(y\mid s)\,\mu_t(ds)$ is drive independent. For $P_y>0$ write $\mu_{t\mid y}(ds)=K(y\mid s)\mu_t(ds)/P_y$ and $z_y=\int p(s)e^{i\ell(s)}\,\mu_{t\mid y}(ds)$. The state conditional on $R_t=s$ has interaction-picture vector $p(s)m(s)$, and the state conditional on $Y=y$ has the average of these vectors under $\mu_{t\mid y}$. The same pairwise bound in each conditional law shows that the maximal system entropy given $Y$ is $\sum_y P_y s(|z_y|)$. The drive above attains it for every fixed kernel.

Subtract the drive-independent mean branch entropy to obtain the exact maximum of the information in the full record about the system conditional on $Y$:
$$
\max_n I(R_t:\mathrm{system}\mid Y)=\sum_{y:P_y>0}P_y s(|z_y|)-\int s(p(s))\,\mu_t(ds).
$$
For a continuous timestamp the conditional information is defined by summing the integrals of the quantum relative entropy of each branch to its conditional average. Expanding those integrals gives the displayed entropy difference. The positive Gibbs eigenvalues are bounded away from zero over $[0,T]$, which makes the integrals finite. Refining the recorded time lowers this residual information by concavity of entropy under mixture of the refined conditional states.

At constant gap $p$ is constant and, if $Y$ is a constant, the residual information equals $S(\rho_t)-S(\omega_0)$. For constant $\gamma>0$ and constant $v$, direct integration yields
$$
z(t)/p=\frac{\gamma e^{ivt}+iv e^{-\gamma t}}{\gamma+iv}.
$$
When $0<vt\le\pi$, the timestamp distribution has full support and the phases vary over it. Strictness of the triangle inequality gives a positive entropy gain on the optimal drive at constant instantaneous equilibrium entropy. With the same clock, gap and reset rate, a stationary control axis keeps the system at its initial Gibbs state. This example isolates the effect of the direction of the driven eigenbasis. The clock, precession term, reset mechanism and observation kernel are specified inputs to the finite-time bound.


## A common reset record with different entropy responses

Fix a constant gap $\Delta>0$, a constant rate $\gamma>0$, and a laboratory axis $n(t)=\operatorname{Rot}_{e_z}(\nu t)e_x$ with $\nu>0$. Use the same bare energy $H_t=-(\Delta/2)n(t)\cdot\boldsymbol{\sigma}$, Gibbs states and reset mechanism as above. Allow the coherent Hamiltonian to be $-(h/2)n(t)\cdot\boldsymbol{\sigma}$ for a real $h$, so its difference from $H_t$ commutes with the bare energy at every time. Prepare all models in $\omega_0$. All $h$ have the same dissipator, instantaneous stationary state and last reset law.

In the frame rotating at $\nu e_z$, the coherent angular velocity is the constant vector $-h e_x-\nu e_z$ of length $d=\sqrt{h^2+\nu^2}$. If $a(u)$ is the rotation of $e_x$ about this vector for duration $u$, its scalar product with $a(v)$ is $h^2/d^2+(\nu^2/d^2)\cos(d(u-v))$. The final Bloch vector in this frame is $p\int a(t-s)\,\mu_t(ds)$. It follows that
$$
\frac{\lVert r_h(t)\rVert^2}{p^2}
=1-\nu^2\int\!\!\int
\frac{1-\cos(d(s-u))}{d^2}\,\mu_t(ds)\mu_t(du).
$$
For $|h_2|>|h_1|$ and $0<t\le 2\pi/\sqrt{h_2^2+\nu^2}$, this gives strictly lower system entropy at $h_2$. Indeed $F(x)=(1-\cos x)/x^2$ strictly decreases on $(0,2\pi)$. For $0<x<\pi$, the numerator $x\sin x-2(1-\cos x)$ of its derivative is negative by $\tan(x/2)>x/2$. For $\pi\le x<2\pi$, the numerator is negative since $\sin x\le0$. The product reset law gives positive weight to pairs of distinct times with distance smaller than $t$, so the comparison is strict after integration. The two models also have identical statistics for every readout of the timestamp. Their system entropy gains, and hence the information retained in the system about the full timestamp, differ.

## Entropy reconstruction from energy populations

Consider the prescribed Hamiltonian $H_t=(\omega/2)n(t)\cdot\boldsymbol\sigma$, with $n(t)=\operatorname{Rot}_{e_y}(\nu t)e_z$ and $\omega,\nu>0$. Set $m=\tanh(\beta\omega/2)\in(0,1)$. The instantaneous Davies-form dissipator has downward and upward rates $\kappa(1+m)/2$ and $\kappa(1-m)/2$, with $\kappa>0$. It also has a dephasing term $\eta(t)(\sigma_n\rho\sigma_n-\rho)/2$ with measurable $0\le\eta\le\bar\eta$, $\bar\eta>0$. The initial state is Gibbs. In the rotating frame the Bloch coordinates obey
$$
x'=-\nu z-\omega y-dx,\qquad y'=\omega x-dy,\qquad
z'=\nu x-\kappa(z+m),\qquad d=\kappa/2+\eta .
$$
The observation is $z=2p_e-1$, the exact energy population on fresh preparations. The rates, Hamiltonian and physical clock specify the evolution model.

### Initial observability and sharp entropy error

Put $D=\kappa/2+\bar\eta$ and fix $0<T\le\min(1/\nu,1/(4\omega),1/D)$. Differentiating $|r|^2$ gives
$$
(|r|^2)'\le-\kappa(|r|^2-m^2)-\kappa(z+m)^2 ,
$$
so $|r|\le m$. The two integral equations are
$$
z(t)+m=\nu\int_0^t e^{-\kappa(t-u)}x(u)\,du,\qquad
x(t)+iy(t)=-\nu\int_0^t z(u)e^{-\int_u^t d+i\omega(t-u)}\,du.
$$
They give $|x+iy|\le\nu mt$ and $z+m\le\nu^2mt^2/2$. Thus $z\le-m/2$ on this horizon. The real part of the second integral gives $x\ge ct$ with $c=\nu m/(4e)$. Its summands lie in the sector of angles $[0,\omega t]$, so $0\le w=y/x\le2\omega t$ for $t>0$.

The observed $z$ fixes $x=(z'+\kappa(z+m))/\nu$. Cancellation of the unknown damping gives $w'=\omega(1+w^2)+(\nu z/x)w$. Subtracting the equations for two models gives coefficient $a=\omega(w_1+w_2)+\nu z_1/x_1\le-1/(4t)$ on $w_1-w_2$ and forcing $\nu(z_1/x_1-z_2/x_2)w_2$. The integrating factor from $u$ to $t$ is at most $(u/t)^{1/4}$, so the initial term vanishes as $u\downarrow0$. Bounding the forcing using $x_i\ge ct$ and $w_i\le 2\omega t$ gives
$$
\|w_1-w_2\|_\infty\le
\frac{2\nu\omega T}{c}\|z_1-z_2\|_\infty+
\frac{8\nu\omega m}{c^2}\|x_1-x_2\|_\infty .
$$
Here the second term uses $\int_0^t(u/t)^{1/4}\,du/u=4$. Thus equality of $z$ implies equality of the entire state and of $d=-(x'+\nu z+\omega y)/x$ almost everywhere. The same estimate bounds the state error by a constant times $\|z_1-z_2\|_{W^{1,\infty}}$.

All records have uniformly bounded second derivatives almost everywhere, say $|z''|\le V$. For $f=z_1-z_2$ with $\|f\|_\infty=\epsilon$, a one-sided difference over $r\le T/2$ gives $\|f'\|_\infty\le2\epsilon/r+Vr$. Choose $r=\sqrt{\epsilon/V}$ for small positive $\epsilon$. Qubit entropy $s(q)$ has $|s'(q)|\le\operatorname{atanh}(m)$ for Bloch radii $q\le m$. This gives an $O(\sqrt{\epsilon})$ entropy bound. For any deterministic noisy observation, the midpoint of the compatible entropy range has this worst-case order.

To prove sharpness, start at the interior constant dephasing rate $\bar\eta/2$ and add a fixed positive admissible increment $a$ during the last $h$ units of time. Let $e$ be the Bloch vector difference and $u$ the rate increment. Variation of constants gives $e=O(h)$ throughout the burst. Uniformly in that interval,
$$
(e_x(t),e_y(t))=-(x_0(T),y_0(T))\int_{T-h}^t u(s)\,ds+O(h^2).
$$
The equation $e_z'=\nu e_x-\kappa e_z$ gives $\|e_z\|_\infty=O(h^2)$, while the terminal squared radius decreases by $2ah(x_0(T)^2+y_0(T)^2)+O(h^2)$. The derivative of $s(\sqrt q)$ is at most $-1/2$ for $0<q\le m^2$, with the same limit at zero. The entropy separation is therefore $\Omega(h)$. A midpoint population record with $h$ proportional to $\sqrt\epsilon$ gives minimax entropy error $\Theta(\sqrt\epsilon)$.

For exact finite samples with maximum gap $H$, two compatible records satisfy $|f(t)|\le V(t-t_j)(t_{j+1}-t)$ on every sampling interval, by the second-derivative bound and agreement at the endpoints. Their entropy diameter is $O(H)$. For a lower bound, choose a burst of length $h$ within the final gap, with $u=a$ on the first half and $u=b\in[-4a,-2a]$ on the second half. Choose $4a<\bar\eta/2$. The above expansion, integrated against $\nu e^{-\kappa(T-t)}$, gives
$$
e_z(T)=-\nu x_0(T)h^2(3a+b)/8+O(h^3)
$$
uniformly in $b$. There is an exact zero by continuity for small $h$, with $b=-3a+O(h)$. All sampled populations then coincide. The squared terminal radius increases by $2ah(x_0(T)^2+y_0(T)^2)+O(h^2)$, giving entropy separation $\Omega(h)$. Equally spaced refining schedules have minimax entropy error $\Theta(H)$, and arbitrary schedules have the maximum-gap upper bound and a lower bound proportional to the final gap as that gap tends to zero.

### Smooth all-time indistinguishability

Fix $L>0$, let $\lambda$ be the positive root of $\lambda e^{3\pi\lambda/2}=1$, and set $\kappa=\lambda L$. Choose $0<\omega<\kappa$, $\nu=\sqrt{L^2-\omega^2}$, and $\bar\eta=\kappa$. The baseline $d_0=\kappa$ is isotropic damping toward the Gibbs vector $r_G=(0,0,-m)$ with constant precession around $(0,-\nu,\omega)$. For its rotation $R(s)$, the solution is
$$
r_0(t)=e^{-\kappa t}R(t)r_G+\kappa\int_0^t e^{-\kappa s}R(s)r_G\,ds .
$$
The rotated coordinates are $x_R(s)=m\nu\sin(Ls)/L$ and $y_R(s)=m\nu\omega(1-\cos(Ls))/L^2$. In particular
$$
x_0(t)=\frac{m\nu}{\kappa^2+L^2}\bigl[\kappa+e^{-\kappa t}(L\sin(Lt)-\kappa\cos(Lt))\bigr],
\qquad x_0'(t)=m\nu e^{-\kappa t}\cos(Lt).
$$
The first minimum after zero is a quadratic zero at $t_*=3\pi/(2L)$. All later minima are positive because the oscillation amplitude decreases. The integral for $y_0$ gives a uniform positive lower bound $Y=\kappa\int_0^{t_*}e^{-\kappa s}y_R(s)\,ds$ for $t\ge t_*$.

For $t>t_*$ put $A=(\omega y_0-x_0')/x_0-\kappa$ and let $F>0$ solve $F'=AF$ with $F(t_*+1/L)=1$. For $h=t-t_*\downarrow0$ the analytic quotient gives $A=a/h^2+b/h+g(h)$ with $a=2\omega y_0(t_*)/x_0''(t_*)>0$ and $g$ analytic near zero. Hence $F$ is $e^{-a/h}h^b$ times a positive analytic factor and extends by zero with all derivatives zero at $t_*$. As $t\to\infty$ the baseline tends to its stationary solution with $x_0>0$ and $y_0/x_0=\omega/\kappa$, so $A\to\omega^2/\kappa-\kappa<0$. Thus $F$ is bounded and integrable.

For sufficiently small $C>0$ define $u=CF/(1+\omega C\int_{t_*}^t F)$ after $t_*$ and extend by zero. Then $u'=Au-\omega u^2$ and $0<u<\min(\kappa/(2\omega),Y)$ after $t_*$. Define
$$
d_1=\kappa+\omega u,\qquad x_1=x_0,\qquad z_1=z_0,\qquad y_1=y_0-x_0u .
$$
The two smooth dephasing rates lie in $[0,\bar\eta]$. The change in the $y$ term cancels the change in damping in the $x$ equation, and the $z$ equation uses only $x,z$. In the $y$ equation use $(x_0u)'=(\omega y_0-\kappa x_0)u-\omega x_0u^2$. This verifies the second trajectory globally with the same initial state. For every $t>t_*$, $0<x_0u<y_0$ and the second state has strictly higher entropy.

With heat defined as energy into the system, $\dot Q=-\omega\kappa(z+m)/2$ and $\dot W=\omega\nu x/2$. The additional dephasing term is along the energy axis and contributes zero heat. The pair has identical population, mean heat and mean work trajectories for all times and distinct integrated entropy production $S(\rho_t)-S(\rho_0)-\beta Q(t)$ after $t_*$. The construction compares these specific observer records. Equality of statistics for a monitored environment would require specifying its instrument.

One explicit instrument unravels the additional dephasing as independent phase flips by $\sigma_{n(t)}$ at Poisson intensity $\eta(t)/2$. The two flip outcomes over an infinitesimal interval contribute $\eta(t)(\sigma_n\rho\sigma_n-\rho)\,dt/2$ to the averaged evolution. A flip preserves the instantaneous energy because $\sigma_n$ commutes with $H_t$. An observer who records the phase-flip events can distinguish the two models even from the no-flip probability $\exp(-\tfrac12\int_0^t\eta(s)\,ds)$ at any $t>t_*$. The full no-flip probability curve recovers $\eta$ almost everywhere by logarithmic differentiation. This record uses an explicit environmental instrument in addition to the system energy data.

For any fixed finite $k$, the ambiguity with $C^k$ rates persists as $\kappa$ decreases slightly below the displayed value at fixed $L,\omega$. The first minimum of $x_0$ becomes negative, and the later minima stay positive. Let $t_0$ be the upward crossing immediately after the first minimum. Then $t_0$ tends to $t_*$ and $x_0'(t_0)>0$ tends to zero. The coefficient $A$ now has a simple pole at $t_0$ with residue $b=\omega y_0(t_0)/x_0'(t_0)-1$, which tends to positive infinity. Its fundamental solution is $(t-t_0)^b$ times a positive analytic factor near $t_0$. For $b>k$, the same formula for $u$ extends by zero with $k$ continuous derivatives. The eventual decay and the positive lower bound for $y_0$ still hold, so the pair again agrees on all three records and separates in entropy after the crossing. For real analytic rates, equality on the initial observation interval determines the rates on any connected common domain by the identity theorem.

Gong, Zhou and Schirmer study parametric model discrimination for driven dephasing qubits. Xiao and coauthors identify time-dependent rates numerically from local observable traces using a finite Fourier representation. Recent work by Stankovic and coauthors uses tailored drives with sparse records for parameter estimation. The results above address uniqueness for a whole bounded function class, including an all-time collision at fixed Hamiltonian and fixed longitudinal relaxation. [Gong et al.](https://arxiv.org/abs/1412.4283) · [Xiao et al.](https://doi.org/10.1109/TQE.2021.3093055) · [Stankovic et al.](https://arxiv.org/abs/2612.03352v1) · [Formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1412)
