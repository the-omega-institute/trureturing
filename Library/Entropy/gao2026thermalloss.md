---
bibkey: gao2026thermalloss
authors: Yuan Gao; Gerardo Adesso
year: 2026
title: "Gaussian Is All You Need: Rényi Optimizers and Optical Channel Simulation"
doi: null
url: https://arxiv.org/abs/2611.33955v1
claim: "The paper leaves the finite-Schmidt-rank simulation fidelity of thermal-loss and general multimode Gaussian channels open. The formalized scalar obstruction shows that the pure-resource overlap candidate is strictly suboptimal already for rank two in the positive-noise non-entanglement-breaking region."
strata_touched:
  - D5/S3/Quantum/QuantumChannels/FockAttenuator/ThermalRankTwoFidelity
license: citation-only
triage: anchor
---

# Gao and Adesso, finite-rank thermal-loss simulation

## Verified locator

[Pinned arXiv record](https://arxiv.org/abs/2611.33955v1).
[Theorem 4 and its simulation model](https://arxiv.org/html/2611.33955v1#S6.SS1).
[Discussion of thermal loss](https://arxiv.org/html/2611.33955v1#p29.1).

Gao and Adesso state in the Discussion that the exact finite-entanglement
simulation fidelity for thermal-loss channels remains open.
The simulation model uses arbitrary adaptive tests and a shared maximally
entangled resource of Schmidt rank $M$.
[Discussion](https://arxiv.org/html/2611.33955v1#p29.1) ·
[Simulation model](https://arxiv.org/html/2611.33955v1#S6.SS1)

## Formalized obstruction

Fix the attenuation amplitude $t=\sqrt\eta$ and the thermal parameter
$z=\sqrt{N_B/(1+N_B)}$ in the interval $0<z<t<1$. Put

\[
s=\frac{t-z}{1-tz}.
\]

After the gain-$t$ Braunstein–Kimble noise-mode transformation, the ideal
thermal bath amplitude and the normalized rank-two resource amplitude have
products

\[
w_k=\sqrt{\frac{(1-z^2)(1-t^2)}{1+s^2}}(zt)^k
\left(1+st-k\,s\frac{1-t^2}{t}\right).
\]

The Lean module proves absolute summability, evaluates the signed sum as
\[
\left(\sum_{k\ge0}w_k\right)^2=1-s^4,
\]
and proves
\[
1-s^4<\left(\sum_{k\ge0}|w_k|\right)^2.
\]
The strict inequality follows because the affine factor is eventually
negative while the geometric factor is positive. The square of the absolute
sum is the Hellinger fidelity of the two diagonal bath laws.

The common noise-mode dilation and fidelity monotonicity identify this scalar
quantity as a strict achievable lower bound for the corresponding rank-two
thermal-loss simulator. The formalized result refutes the direct extension of
the pure-loss formula $1-s^4$ to positive thermal noise. The optimal rank-two value remains open.

## Reduction to a thermal bath fidelity

Let $Q_t$ conjugate the two resource modes by the two-mode squeezer with
parameter $-\operatorname{atanh}(t)$ and keep the receiver mode. In the
Heisenberg picture the retained annihilation operator is
$(b-ta^\dagger)/\sqrt{1-t^2}$. The gain-$t$ Braunstein–Kimble
characteristic-function formula turns an arbitrary resource $\sigma$ into
an attenuator with bath $Q_t(\sigma)$. For a joint resource of $n$ pairs this
readout retains all bath correlations. Every adaptive tester acts on the
joint bath by a common channel. Conversely, $n$ locally prepared squeezed
probes of mean occupation $E$ give simulator outputs of Schmidt number at
most $M$ across the reference–receiver cut. Applying the same $Q_t$ readout
to their ideal outputs gives thermal baths of mean
$N_B+t^2(\sqrt{E+1}-\sqrt E)^2/(1-t^2)$. They converge in trace norm as
$E\to\infty$. The triangle inequality in purified distance gives a uniform
bound over the compared bath states. The exact squared operational optimum
is therefore the supremum of
$F(\tau_{N_B}^{\otimes n},Q_t^{\otimes n}(\sigma))$ over the trace-norm closed
convex hull of rank-at-most-$M$ pure resource states. Finite mixtures in this
hull are preparable by LOCC from the rank-$M$ maximally entangled state.
[Dell’Anno, De Siena and Illuminati, Eq. (4)](https://arxiv.org/html/0910.2713v2#S2.E4) ·
[Takeoka and Wilde, Eqs. (42)–(48)](https://arxiv.org/html/1611.09165#S0.E42)

For $M=1$ and $0\le z<t<1$, the exact squared fidelity is
$[(1-z^2)(1-t^2)/(1-zt)^2]^n$. Photon counting bounds root fidelity by the
classical Hellinger affinity. Its tangent at the vacuum resource bath is
weighted by $h^k$ with $h=z/t$. The partial transpose of
$Q_t^*(h^{\widehat N})$ is $C y^{\widehat N_c}$ on the passive mode
$c=(b-ta)/\sqrt{1+t^2}$, tensored with the identity on its complement.
Here $C=(1-t^2)/(1-ht^2)$, $y=(h-t^2)/(1-ht^2)$ and $\widehat N$ is the
number operator. Integrating the Fock diagonal of the Weyl operators
against the radial Gaussian gives the eigenvalues $C y^k$. Since
$|y|<1$, the operator norm is $C$. Its tensor power bounds the tangent
expectation by $C^n$ on all separable resources. The vacuum resource
attains the bound. At $z\ge t$ the target is entanglement breaking and
admits exact rank-one simulation. These channel-level arguments are
analytic. Lean checks the explicit rank-two scalar inequality above.
[Namiki, Eqs. (8)–(10), for a coherent-state average benchmark](https://arxiv.org/html/1104.1017#S0.E8) ·
[Takeoka and Wilde, fixed-bath fidelity](https://arxiv.org/html/1611.09165#S0.E34) ·
[Tserkis, Dias and Ralph, Gaussian simulation resources](https://arxiv.org/html/1803.03516#S5.E11)

The reviewed sources supply the fixed-bath fidelity and Gaussian resource
formulas. Priority for the optimized rank-one adaptive fidelity and the
strict rank-two comparison remains undetermined.
