---
bibkey: camilolandieliens2019renyissa
authors: Giancarlo Camilo, Gabriel T. Landi, Sebas Eliëns
year: 2019
title: "Strong subadditivity of the Rényi entropies for bosonic and fermionic Gaussian states"
doi: 10.1103/PhysRevB.99.045155
url: https://arxiv.org/abs/1810.07070v2
claim: "The paper expresses the Rényi entropies of bosonic and fermionic Gaussian states through the symplectic or covariance eigenvalues, proves subadditivity for all orders (bosons) and for orders up to two (fermions), proves strong subadditivity at order two for bosons, finds numerical violations of strong subadditivity above order two for bosons and above about 1.3 for fermions, and conjectures that strong subadditivity holds for bosonic Gaussian states for orders up to two and for fermionic Gaussian states for orders up to one."
strata_touched:
  - D5/S3/Quantum/Thermal/GaussianRenyiStrongSubadditivity
  - D5/S3/Quantum/Analysis/BosonicRenyiStieltjes
  - D5/S3/Quantum/Analysis/FermionicRenyiStieltjes/PositiveKernel
  - D5/S3/Quantum/Thermal/FermionicRenyiMatrixSSA
  - D5/S3/Quantum/Analysis/BosonicRenyiStieltjes/PoissonWeight
license: citation-only
triage: anchor
---

# Camilo, Landi and Eliëns, strong subadditivity of Gaussian Rényi entropies

## Verified locator

DOI: https://doi.org/10.1103/PhysRevB.99.045155 (Phys. Rev. B 99, 045155, published 31 January 2019).

Source: https://arxiv.org/abs/1810.07070v2

G. Camilo, G. T. Landi and S. Eliëns, arXiv:1810.07070v2 (the latest version). Quotations are from the v2 TeX source (`RenyiGaussian_v2.tex`).

## Statement

For an $N$-mode bosonic Gaussian state with covariance matrix $\Gamma$ ($\Gamma+i\Omega\ge0$) and symplectic eigenvalues $\sigma_i\ge1$, Eq. `renyi_bosonic_1` gives
$$S_\alpha(\rho)=\frac1{\alpha-1}\sum_{i=1}^N\ln\Big[\Big(\frac{\sigma_i+1}2\Big)^\alpha-\Big(\frac{\sigma_i-1}2\Big)^\alpha\Big],$$
and strong subadditivity is $S_\alpha(\rho_{AB})+S_\alpha(\rho_{BC})-S_\alpha(\rho_{ABC})-S_\alpha(\rho_B)\ge0$ (Eq. `RCMI`). For bosons the source states (Section 4):

> It provides clear evidence that SSA is violated for all $\alpha>2$, while no violation is found for $0\le\alpha\le2$. We conjecture that this result holds true in general.

and for fermions: "Again, we lack a formal proof for SSA to hold for $\alpha \in [0,1]$, but we conjecture it to be true." The final section asks "to prove the conjectured domains of validity of the SSA for the Rényi-$\alpha$ entropies" and suggests Schur-complement techniques. Order two is proved in the source (Hadamard–Fischer) and by Adesso, Girolami and Serafini, Phys. Rev. Lett. 109, 190502 (2012).

## Encoding and boundary

The repository defines the bosonic Gaussian Rényi entropy of a physical covariance matrix through the eigenvalues of $V^{1/2}(i\Omega)V^{1/2}$ (the symplectic eigenvalues with both signs) and proves strong subadditivity over pairwise disjoint mode sets for every order $0<\alpha\le2$, $\alpha\ne1$. The proof writes the entropy as a positive mixture $n c_\alpha+\int_0^1w_\alpha(x)\ln\det(V+ix\Omega)\,dx$ and applies Koteljanskii's classical determinant inequality to the Hermitian positive definite matrices $V+ix\Omega$. Order one (von Neumann strong subadditivity, Lieb–Ruskai), order zero, the violation half for $\alpha>2$, the full fermionic matrix conjecture and non-Gaussian states are outside this conclusion.

## Balanced inequalities at orders up to two

Gross and Walter's discussion in §I proves Gaussian transfer at order two
and asks about von Neumann entropy. Sun's Theorem 2 characterizes the pure
Gaussian Rényi-2 cone. At every fixed order 0<α≤2, the balanced linear
inequalities of all finite-mode bosonic Gaussian marginal entropies are
exactly the balanced inequalities of classical Gaussian differential
entropy over arbitrary finite party dimensions.
[Gross–Walter, §I](https://arxiv.org/html/1302.6990) · [Sun, Theorem 2](https://arxiv.org/html/2612.03820v1)

At order one, integrating log(ν²−t²) for 0<t<1 gives the single-mode
entropy 1−log 2+(1/2)∫₀¹log(ν²−t²)dt, including ν=1. This extends the
positive log-determinant representation above to the von Neumann
case. Interpolate the covariance by V+itΩ. Realifying this common
Hermitian matrix doubles each party's quadratures and squares each
principal determinant. Balance cancels the differential-entropy
constants and the marginal mode counts. Any Gaussian-valid balanced
inequality holds along the pencil and hence after positive integration.
The high-temperature covariances λ(K⊕K) recover the classical balanced
inequality for each real block covariance K. Together these give
equality of the closed entropy cones after quotienting by additive
party contributions.
[Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1369)

In particular, the conditioned Zhang–Yeung inequality holds for
bosonic Gaussian von Neumann entropy vectors. Sun's five-party state
violates it and gives an explicit separation from this class.
[Sun, §4 and Remark 1](https://arxiv.org/html/2612.03820v1#S4)

## Violation at each fixed finite order above two

Take the precision matrix J with rows (2,1,0), (1,2,1) and (0,1,2),
and set K=J⁻¹. The covariance λ(K⊕K) is physical for λ≥2+√2.
The classical Markov condition J_AC=0 cancels the leading logarithmic
part of the Rényi conditional mutual information. The first correction
to the single-mode entropy is (α−2)/(6ν²). Schur complements give an
inverse-square trace combination of −1/2, so the conditional mutual
information is −(α−2)/(12λ²)+O_α(λ⁻⁴). This proves strict violation at
sufficiently large λ for each fixed finite α>2 and complements the
positive finite-order validity result. [Three-mode proof](https://github.com/the-omega-institute/trureturing-requests/issues/1369#issuecomment-7372852794)

At order infinity, use separate quadrature precision matrices with
unit diagonal and off-diagonal entries e in the AB and BC pairs,
respectively. The two classical Markov identities cancel the
conditional log determinants. Expanding the next term of the
min-entropy at large covariance scale λ gives the coefficient
−5e⁴/32+O(e⁵) of λ⁻¹. Small fixed e>0 and large λ give a strict
violation here as well.
[Min-entropy proof](https://github.com/the-omega-institute/trureturing-requests/issues/1369#issuecomment-7373303343)

## Fermionic scalar positive kernel

For 0<α<1 and |λ|≤1, the single-mode entropy is
hα(λ)=log(((1+λ)/2)^α+((1−λ)/2)^α)/(1−α). The module
`D5/S3/Quantum/Analysis/FermionicRenyiStieltjes/PositiveKernel` gives the explicit density

wα(x)=2α sin(πα)(1−x²)^(α−1) /
[π(1−α)((1+x)^(2α)+(1−x)^(2α)+2(1−x²)^α cos(πα))]

and the representation hα(λ)=log 2+∫₀¹wα(x)log(1−λ²x²)dx,
with an integrable logarithmic integrand, positive density for 0≤x<1,
and exact density mass α/(2(1−α)). This is a repository derivation from
the existing bosonic scalar theorem at orders α and 2α by difference
of squares. Multiplying the bosonic formula of order β by β−1 makes
β=1 a zero identity; thus α=1/2 is included. The bosonic pure-mode
endpoint gives |λ|=1, zero modes are immediate, and evenness gives
negative λ.

The scalar theorem supplies the positive kernel for the fermionic
matrix problem. `FermionicRenyiMatrixSSA` defines the entropy of a finite
Hermitian contraction as half the sum of hα over its entire spectrum.
Its determinant mixture is half the integral of
wα(x)[log det(I+xH)+log det(I−xH)], plus (dim H)log 2/2.
Unitary spectral diagonalization gives the two determinant products.
For pairwise disjoint arbitrary principal index sets, the original
`GaussianRenyiStrongSubadditivity.log_koteljanskii` applies directly to
both common global positive definite pencils; positive integration
and cancellation of dimensions give strong subadditivity.
The matrix theorem includes eigenvalues ±1, empty index sets and
arbitrary finite dimensions, with no commutativity assumption.
The actual Gaussian CAR density-operator entropy correspondence,
balanced transfer and limiting orders zero and one remain separate
formalization obligations of
[Request #1410](https://github.com/the-omega-institute/trureturing-requests/issues/1410).
The related scalar resolvent formula in Ferro, Pfeiffer and Spitzer
([arXiv:2404.07068v1](https://arxiv.org/abs/2404.07068v1)) predates this
repository derivation. He proves strict SSA violations for every finite
α>1 in [DOI 10.5281/zenodo.24666624](https://doi.org/10.5281/zenodo.24666624).
The full text of Jiang's version 2 proves the forward balanced transfer
at order one and leaves its reverse inclusion open
([DOI 10.5281/zenodo.24796672](https://doi.org/10.5281/zenodo.24796672),
Theorem 4 and Appendix A5).

## Common balanced inequality cone for fermionic Gaussian states

The independently reviewed mathematical proof establishes, for every finite
party set, equality between the balanced classical Gaussian logdet inequality
cone and the common balanced inequality cone of all finite Gaussian CAR
restriction entropy vectors at orders in any subset of (0,1) accumulating
at zero. The equality holds already for faithful number-conserving states
at those positive orders, and for all even Gaussian states over [0,1].

For a positive-definite real block covariance K, choose a fixed sufficiently
small t>0 so C=tK is a strict positive contraction. Its number-conserving
Gaussian state has principal correlation matrices tK_I. If L(K) denotes
a balanced logdet combination, the derivative at zero of the corresponding
entropy combination equals (L(K)+L(I−tK))/2. Letting t tend to zero yields
L(K)/2. Thus a classical strict violation transfers to one fixed faithful
state at all sufficiently small positive orders. The positive determinant
kernel supplies the forward implication. Fixed positive-order equality,
including the von Neumann case, remains open. At order zero the entropy
equals (rank(I+iΓ_I)−n_I)log 2, so Ingleton holds by representable subspace
rank inequalities, whereas some classical Gaussian covariances violate it.

[Proof, full-text literature comparison and independent audit](https://github.com/the-omega-institute/trureturing-requests/issues/1410#issuecomment-7400878572)

## Sharp normalized Ingleton violation at each positive order

For all fixed 0<α≤1 the same four-mode faithful gauge-invariant CAR
Gaussian family gives the normalized Ingleton difference Jα/Iα(A:B)
tending to −1. Use the classical covariance K with unit diagonal,
K_AB=1/4, K_AC=K_AD=K_BC=K_BD=1/2, and K_CD=0. The one-particle
symbol is Dε K Dε with Dε=diag(√ε,√ε,1/2,1/2).
The mutual information Iα(A:B) has strictly positive leading order
ε^α for α<1 and ε for α=1, while both conditioned mutual
informations are of strictly smaller order. Iα(C:D) vanishes
identically. This rules out every strictly positive uniform
Ingleton-relaxation coefficient at any fixed positive order.
[Exact proof and independent mathematical review](https://github.com/the-omega-institute/trureturing-requests/issues/1410#issuecomment-7402116449)
