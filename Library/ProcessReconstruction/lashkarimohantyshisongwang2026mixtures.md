---
bibkey: lashkarimohantyshisongwang2026mixtures
authors: Nima Lashkari; Jignesh Mohanty; Bowen Shi; Yuntai Song; Zhencheng Wang
year: 2026
title: Relative entropy of mixtures of excited states in conformal field theory
doi: null
url: https://arxiv.org/abs/2612.02581v1
claim: "Section 5.5 gives a one-mode entropy lower bound for a free fermion primary and conjectures the small-mixture law for general primaries at fixed interval fraction above one half."
strata_touched:
  - D5/S3/Quantum/EnvironmentRecords
license: citation-only
triage: anchor
---

# Interval entropy of free fermion primary mixtures

Equations (108)–(111) give the rank-one update of the interval covariance
for the single-fermion primary and its modular frequency density.
Equations (141)–(144) use one high-frequency occupation effect to give a
lower bound at scaling dimension 1/2, and Eqs. (138)–(139) give the
single-fermion exponent. Equation (148) conjectures the exponent and
logarithmic factor for general primaries. [Section 5.5](https://arxiv.org/html/2612.02581v1#S5.SS5)

At fixed interval fraction 1/2<x<1, take a product of m independent
single-fermion primaries with total dimension m/2. Restrict each species
to finitely many disjoint modular frequency bands and to its
one-particle sector. A coherent projection onto tuples of total band
index M has vacuum probability comparable to e^(−2πM) and primary
probability at least a constant times M^(m−1)e^(−2π(1−x)M). Its
finite-mode projection is even and belongs to the interval algebra.

For a small primary mixture weight t, that binary test gives a
relative-entropy lower bound of order
t^(1/x)[log(1/t)]^((m−1)/x), including the conjectured logarithmic power.
For the matching upper bound, the finite-mode primary Fock density
is a sum of a vacuum term and a positive creation-operator update.
Tensor expansion and decomposition by total modular energy bound
the high-shell trace by two-point orthogonality and the sandwiched
Hilbert–Schmidt norm of the low shells by the four-point Wick rule
and weighted Cauchy–Schwarz. This gives a finite-cutoff-uniform bound
of order λ^(1−1/x)(1+log λ)^((m−1)/x) for the hockey-stick divergence
of the primary relative to the vacuum. The integral formula gives
the same entropy order as the lower bound. Hiai's martingale
convergence theorem carries the upper bound to the interval algebra.
[Hirche–Tomamichel, Corollary 2.3](https://arxiv.org/abs/2306.12343) · [Hiai, Theorem 4.1(v)](https://arxiv.org/abs/1805.02050)

The two bounds establish the order from Eq. (148) for independent
single-fermion products of dimension m/2 at fixed interval fraction
1/2<x<1. The logarithmic factor for m≥2 comes from the multiplicity
of tuples at comparable total modular frequency. The conjecture for
general primaries remains open.
[Proofs and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1359)

## Consecutive modes in one chiral species

For a positive integer charge q, Eqs. (98)–(99) give a single chiral
Dirac primary formed by adding q consecutive modes to the sea.
The scaling dimension is q²/2. Their modular transforms share the
single-mode envelope from Eq. (111) and have polynomial factors of
degrees 0 through q−1. The rank-q Fock density update and the
four-point Wick bound for antisymmetric creation coefficients give
a cutoff-uniform hockey-stick tail with logarithmic power (q²−1)/x.
For the lower bound, projecting onto a coherent shell of separated
bands retains a Vandermonde determinant. Its squared degree
q(q−1) and the shell multiplicity of order M^(q−1) give the same
power. Thus the order of the vacuum-to-mixture interval relative
entropy is t^(1/x)[log(1/t)]^((q²−1)/x) on the chiral Dirac CAR algebra
and its even observable algebra. [Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1370)

## The half-circle endpoint for integer charge

Let $R$ be the vacuum restricted to the half-circle and $S_q$ the
restriction of the positive integer charge $q$ primary. For fixed $q$
and $t\downarrow0$,
$$
D_A(R\Vert(1-t)R+tS_q)
=\Theta_q\!\left(t^2[\log(1/t)]^{2q^2-1}\right).
$$
This holds on the interval CAR algebra and its even and gauge-invariant
subalgebras. It extends the unit-charge critical order of Section 5.4
and supplies the endpoint for the consecutive-mode model above.

Use the finite creation-operator expansion of $S_q$ and set
$b=q^2-1$. Truncation at total positive modular band label $M$ splits
each creation operator into low and high parts. The sum of high-part
density traces is $O_q((1+M)^b e^{-M/2})$. The low-part density has
quadratic relative-entropy form $\operatorname{Tr}X\,D\log(R)[X]$
of order at most $(1+M)^{2b+1}$, uniformly in the finite cutoff.
In the occupation basis this form weights an entry of the creation
operator product by the geometric mean of the vacuum probabilities
and the factor $w/(2\sinh(w/2))$, where $w$ is the difference of the
signed modular energies. For off-diagonal entries the decay in one
signed band gains one power of $M$ in the count. On the diagonal,
the probability of the union of the two occupied subsets bounds
the contribution by their common indices. The hockey-stick integral
then bounds the entropy by a constant times $t^2(1+M)^{2b+1}$ plus
$t$ times the high-part trace. Take $M=\lceil2\log(1/t)\rceil$ and
pass to the local algebra by monotone convergence.

The lower bound uses a single projective measurement consisting of
mutually orthogonal coherent effects at distinct total labels $N$,
along with the complementary effect. The Vandermonde determinant
gives vacuum probabilities comparable to $e^{-N}$ and primary
probabilities at least a constant times $N^b e^{-N/2}$. For $N$
up to $\log(1/t)$, the measured relative entropy gains at least
a constant times $t^2N^{2b}$ per shell. Summing gives the lower bound.
The finite gauge-invariant measurement uses coherence within each
shell and distinguishes many shells at once.

[Complete proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1370#issuecomment-7402166126)

The same method gives a uniform estimate across the half-circle.
On a fixed compact set of interval fractions $x\in(0,1)$, put
$b=q^2-1$ and let $M$ be the largest integer satisfying
$t(1+M)^b e^{xM}\le1$. The relative entropy is comparable, with
constants uniform in $x$, to
$$
t^2\sum_{N=0}^{M}(1+N)^{2b}e^{(2x-1)N}.
$$
The quadratic estimate groups the two retained creation tuples by
the maximum of their total positive labels. Fixing this maximum
and summing over a signed energy difference saves two band sums.
On the diagonal the same bound follows by counting common occupied
modes. The single projective measurement reads every retained
coherent shell and gives a matching sum. For
$x=1/2+\theta/\log(1/t)$, the sum divided by
$[\log(1/t)]^{2b+1}$ converges to
$\int_0^2 u^{2b}e^{2\theta u}\,du$ uniformly on compact sets of
$\theta$. This gives two-sided crossover bounds for the integer-charge
Dirac family. The exact coefficient in this logarithmic window is
given below. The general-primary crossover of Section 8 remains open.

[Uniform crossover proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1370#issuecomment-7402703234)

## Exact coefficient in the half-circle window

For the single-species charge-$q$ primary put $d=q^2$.
For a product of $m$ independent unit-charge species put $d=m$.
In either family, with $L=\log(1/t)$ and $x=1/2+\theta/L$,
$$
\frac{D_A(R_x\Vert(1-t)R_x+tS_x)}{t^2 L^{2d-1}}
\;\longrightarrow\;
\frac{1}{2\pi^{2d-2}\Gamma(d)^2}
\int_0^2 u^{2d-2} e^{2\theta u}\,du
$$
locally uniformly in $\theta$. This holds for the interval CAR algebra
and its even and gauge-invariant subalgebras. At half-circle the
coefficient is $2^{2d-2}/[(2d-1)\pi^{2d-2}\Gamma(d)^2]$.

The upper estimate keeps creation energies below $(2+\delta)L$.
The positive part of the rank-$q$ Fock update above that threshold
has trace small enough to discard its entropy contribution. In the
retained quadratic form, an occupation matrix element connecting
two disjoint creation tuples gives the leading weighted exterior
measure. For a shared spectator occupation, the exact factor is the
vacuum probability of the union of the two occupied subsets. Each
shared index is counted once, and the kernel in the signed energy
difference removes another sum. The contribution from shared
occupations is lower order. The independent-species argument obtains
the corresponding leading term by factoring its Wick contractions.
The leading radial weight is $U^{d-1}e^{(x-1/2)U}/[\pi^d\Gamma(d)]$
to leading order. The Laguerre determinant supplies this normalization
for a single species, and simplex integration supplies it for the
product.

For the lower estimate, restrict to selected positive-energy modes
and keep a particle-number block with total energy at most
$(2-\delta)L$. The full insertion is rank one there. Within this
block the perturbed density admits a uniform quadratic comparison
with the vacuum, and the same weighted exterior measure gives the
limit of its coefficient. This measures the coherence within the
retained block. Taking $\delta$ to zero matches the two bounds.

For charge one the source integral gives a further term. Define
$\Phi(\theta)=(e^{4\theta}-1)/(4\theta)$ with $\Phi(0)=1$. Then
$$
D_A=t^2\big[L\Phi(\theta)-1-(1/2+2\theta)e^{4\theta}\big]
       +O(t^2/L)
$$
uniformly on compact $\theta$ sets. The finite second coefficient
comes from canceling the two simple poles in the renormalized
quadratic and large-resolvent contributions to Eq. (122).

[Single-species proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1370#issuecomment-7580580908) · [Independent-species proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1359#issuecomment-7580581502)

## Exact crossover as the interval approaches the full circle

For fixed positive integer charge $q$, let $x$ be the interval
fraction, $t$ the primary weight, and $L=\log(1/t)$. If
$(1-x)L\to a\in[0,\infty]$, then
$$
\frac{D_A(R_x\Vert(1-t)R_x+tS_{q,x})}{t}
\;\longrightarrow\;
e^{-a}\sum_{k=0}^{q^2-1}\frac{a^k}{k!}.
$$
The right-hand side is the survival function of a unit-rate Gamma
law of shape $q^2$. It has endpoint values one and zero. The result
holds on the interval CAR algebra and on its even and gauge-invariant
subalgebras. The same survival function gives the limit of
$\sup_{0\le Q\le I}(S_{q,x}(Q)-\lambda R_x(Q))$ when
$(1-x)\log\lambda\to a$ and $\lambda\to\infty$.

The consecutive added modes contribute a full exterior product in
the finite-mode Fock density. Its trace tends to one, and its modular
energy density contains the square of a Vandermonde determinant.
Multiplying the individual energies by $1-x$ gives a limit with
density proportional to the squared Vandermonde times the product
of unit-rate exponential densities on positive energies. The sum
has Gamma shape $q^2$ by homogeneity.

A finite binary test keeps exactly $q$ particles in positive energy
bands and tests whether their total band index is above $L+O(\log L)$.
Its vacuum probability is $o(t)$, and the primary probability tends
to the Gamma survival function. For the upper bound, creation
coefficients below $L-O(\log L)$ have a vacuum-conjugated operator
norm controlled by the cutoff. This makes the low contribution
negligible in the optimized binary test at likelihood threshold of
order $1/t$. The high contribution has the same Gamma tail. Integration
of the finite-mode testing divergence and convergence along the local
CAR exhaustion give the entropy upper bound. On compact subsets of
$0<(1-x)L<\infty$, the error in the normalized entropy is
$O_q((\log L)/L)$, with a constant depending also on the compact set.

For a fixed finite mixture of distinct positive integer charges,
the limit is the corresponding mixture of Gamma survival functions.
One binary effect takes the union of the threshold tests in the
orthogonal charge sectors. Convexity of the testing divergence
gives the matching upper bound.

The source gives an exact integral for charge one and separate
asymptotics at fixed interval fraction or fixed mixture weight.
Its charge-one integral recovers the shape-one limit.
[Lashkari et al., Sections 5.3–5.5](https://arxiv.org/html/2612.02581v1#S5.SS4)

[Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1370#issuecomment-7580032107)

## Exact Ising vacuum–spin exchange on a single interval

Section 8 asks whether exchanging the Ising vacuum and spin primary
preserves the mixture divergence at fixed source weight. In the
diagonal Ising theory, for every proper connected interval (I) and
(0<y<1),
[
D_I(omega_0Vert yomega_0+(1-y)omega_sigma)
=
D_I(omega_sigmaVert yomega_sigma+(1-y)omega_0).
]
The same exchange holds for optimal binary tests on (I).

Spin-flip averaging fixes both states, so relative entropy and
testing can be evaluated on the neutral interval algebra. The Majorana
fermionization identifies that algebra with the even local CAR in the
Neveu–Schwarz and Ramond sectors. Reflecting the opposite-moving field
within the interval and combining the two real fields gives a local
complex CAR. The NS vacuum occupies negative half-integer labels and
the selected Ramond ground occupies negative integer labels, with
the zero-mode choice determining the sign of a half-unit shift (U).
Their interval number covariances satisfy (C'=U C U^*) and
(JCJ=1-C), where (J) conjugates the local test functions. The
particle–hole involution associated with the antiunitary (UJ)
exchanges (C) and (C') and preserves the even CAR. The two states
are quasifree, so the covariance exchange determines the swap of
their expectations. Finite test spaces invariant under (UJ) keep
the exchange under compression. The swap preserves the mean state
and thus extends to the locally normal interval algebra.

The pure-pair equality was already given in Eq. (188). The local
involution extends that equality to the mixed alternatives at every
source weight. The fermionization and its zero-mode convention follow
from Section 2.4 of Karch, Tong and Turner and Section 3.2 of Fukusumi,
Tachikawa and Zheng.
[Original question](https://arxiv.org/html/2612.02581v1#S8) ·
[Ising fermionization](https://arxiv.org/html/1902.05550#S2.SS4) ·
[Ramond zero modes](https://arxiv.org/html/2103.00746#S3.SS2)

## Real charges and the Ising near-full crossover

The near-full Gamma limit holds for every nonzero real charge (b)
in the level-one chiral current experiment. For a fixed charge difference,
let (R_x) be the vacuum, (S_x) the shifted state, and (x) the interval
fraction. If (x	o 1), (t	o 0), and ((1-x)log(1/t)	o a), then
[
rac{D_A(R_xVert(1-t)R_x+tS_x)}{t}
longrightarrow Pr{Gamma(b^2,1)>a}.
]
The same limit holds for the optimized testing divergence at each threshold
(u/t) with fixed (u>0), and a binary measurement achieves the entropy
limit. For independent currents the shape is the sum of the squared
charge differences. A finite mixture of fixed shifted alternatives
averages the corresponding tails.

In the interval coordinate where vacuum modular flow is translation, the
current is thermal at inverse temperature (2pi). The charge shift has
displacement density
(b^2[sinh(pi x k)/sinh(pi k)]^2/k) at frequency (k>0).
At fixed positive frequency cutoffs the relative modular distribution
follows from the Weyl expectation of the displaced vacuum. Increasing
the frequency bands gives the full Petz moment. The substitution
(s=z(1-x)) in that moment yields the limiting Laplace transform
((1+z)^{-b^2}). A pair of testing bounds at logarithmically shifted
thresholds turns this spectral limit into the operational tail. The
lower bound uses the von Neumann version of Ke Li's lemma. The upper
bound uses Cauchy–Schwarz and the relative Tomita identity.

For the Ising vacuum and spin primary, the spin-flip expectation and
then the constant Dirac gauge expectation preserve both states.
After folding, the gauge fixed-point algebra is the level-one current
net and the Ramond half shift has charge magnitude (1/2). Thus the
full connected Ising interval has Gamma shape (1/4), in either source
orientation. The geometric scale and test concern a single interval.
[Pautrat–Wang, Theorem 1](https://arxiv.org/html/2010.02177v3#Thmdefi1) ·
[Bischoff–Tanimoto, Proposition 3.8](https://arxiv.org/html/1111.1671v3#S3.Thmtheorem8)

## The parabolic limit for conformal primary states

Let the vacuum and a primary vector of total dimension (Delta>0)
belong to the same vacuum Hilbert space of a Haag-dual conformal net.
Assume geometric vacuum modular flow and scalar intersection of the
shrinking complementary algebras. Strong additivity and irreducibility
give the latter condition. As (x	o1), the rescaled vacuum modular
generator converges in its unitary group to the positive parabolic
generator. Its spectral law in the primary is (Gamma(2Delta,1)).
Thus for (t	o0) with ((1-x)log(1/t)	o a), the optimum testing
divergence at threshold (u/t) for fixed (u>0) converges to the
Gamma tail at (a). On hyperfinite interval algebras the reverse
mixture entropy divided by (t) has the same limit. One binary test
per interval attains it.

For cyclic separating vector representatives, the product of the
inverse vacuum and relative interval modular unitaries is a Connes
cocycle of the complementary states, by reciprocal spatial derivatives.
The standard-form square-root estimate bounds its error on the primary
vector by a constant times the square root of the predual distance of
the complement restrictions. Weak-* compactness of the decreasing
unit balls makes that distance tend to zero. Norm approximation by
cyclic separating vectors transfers the testing limit to any vector
in the common representation.

For a general vector the limiting tail is that of its parabolic
spectral measure at continuity points. In a lowest-weight module of
weight (h>0), the normalized (n)-th Möbius descendant has density
[
 rac{n!}{Gamma(n+2h)}
 [L_n^{(2h-1)}(y)]^2,y^{2h-1}e^{-y},qquad y>0 .
]
The (n=0) measure is the chiral Gamma law, and independent
left and right lowest-weight vectors add their shapes. A single
current excitation in the vacuum current net, including an affine
(SU(2)_k) current component, is a weight-one Virasoro primary
and gives the tail (e^{-a}(1+a)).

[Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1929) ·
[Hiai, reciprocal spatial derivatives](https://arxiv.org/html/2004.02383#S13.Thmthm17) ·
[Groenevelt, Proposition 3.2](https://arxiv.org/abs/math/0302342)

## The critical real-charge half-circle and the fixed-interval power

Let R_x be the chiral level-one current vacuum on an interval of
fraction x, and let S_x^b be its coherent shift of real charge b.
Write D_x(t) = D(R_x || (1−t)R_x+t S_x^b) and L = log(1/t).
For b² = 1/2 and x = 1/2+θ/L, the analytic proof gives
D_x(t) ∼ (t²/2) log L, uniformly on each bounded set of θ.
For a full-field vertex pair the transfer requires a normal
conditional expectation onto the current subnet that preserves
both states. The transition dimension in this normalization is b²/2 = 1/4.

The finite-band Bogoliubov–Kubo–Mori form grows as log M+O(1)
at modular energy cutoff M. The critical Fourier integral at
nonzero modular frequency ν exponentiates to coth(π|ν|), which
fixes the coefficient of log M. A sandwiched Rényi moment at order
2+1/M controls the mass of the testing integral above the nonlinear
threshold for the lower bound. The coherent displacement norm
controls the truncation error at a larger cutoff for the upper bound.

At fixed 1/2 < x < 1, for any nonzero real b and any positive
integer Q ≥ |b|, there are positive constants c,C such that
for all sufficiently small t,

    c t^(1/x) L^(−1/x) ≤ D_x(t) ≤ C t^(1/x) L^((Q²−1)/x).

An occupation test in a single oscillator near modular energy
(L+log L)/x gives the lower bound. Current attenuation that
preserves the vacuum transfers the integer-charge upper bound to lower
charges. This gives log D_x(t)/log t → 1/x. The sharp logarithmic
factor for general noninteger charge remains open.

[Source question and Fisher singularity](https://arxiv.org/html/2612.02581v1#S5.SS5) ·
[Gaussian Rényi formulas](https://arxiv.org/html/1706.09885#Thmtheorem22) ·
[Proofs and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1931)
