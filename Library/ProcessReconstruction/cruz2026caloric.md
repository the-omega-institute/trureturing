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
