---
bibkey: choekang2026noiseplacement
authors: Mingi Choe and Moon-Jin Kang
year: 2026
title: Noise Placement and Global Mixing in Open Quantum Systems
doi: null
url: https://arxiv.org/abs/2612.13133v1
claim: "The conclusion leaves optimal noise placement at fixed total rate and optimal system-size scaling open."
strata_touched:
  - D5/S3/Quantum/Dynamics/ObserverOrbitClosure
license: citation-only
triage: anchor
---

# Finite observation kernels for a depolarized Heisenberg chain

The model uses uniform nearest-neighbor isotropic exchange on an
open spin chain of at least two sites and full Pauli depolarization
at selected sites.
The source computes the one-ended observation depth and exhibits
a conserved reflection for an odd chain with one central
reservoir. Its conclusion asks about the scaling and placement
of the reservoirs. [Model](https://arxiv.org/html/2612.13133v1#as1_S5.SS1) · [Observation depth](https://arxiv.org/html/2612.13133v1#as1_S5.SS2) · [Reflection](https://arxiv.org/html/2612.13133v1#as1_S5.SS7)

With one reservoir, let the two arms have lengths $\ell\le R$.
The common kernel of the first $k$ maps $C B^j$ is obtained from
the commutant of the first $k$ Hamiltonian derivatives of the
boundary Pauli sums. For $1\le k\le\ell$, its elements act as
identity on the noisy site. On the two arm prefixes of length
$k$ they lie in the span of identity and prefix swap, with
arbitrary operators on the unobserved sites. The derivative
algebra contains the collective unitary action on the two
prefixes, whose commutant gives the two-dimensional factor.

If $\ell<R$, the first unpaired site separates the earlier
matched Pauli controls. For $k>\ell$, the common kernel is
identity on the noisy site, the short arm and the first
$\min(k,R)$ sites of the long arm. It is arbitrary on the
remaining sites. On traceless operators the exact observation depth
is $R$.
If $\ell=R$, the kernel stabilizes at the span of identity and
whole-chain reflection.

For any nonempty noise placement, the semigroup converges to
the maximally mixed state from every input whenever at least
one noisy site is away from the center. For a sole central
reservoir, the limiting channel preserves the probabilities of
the two reflection sectors and sends each sector to its own
maximally mixed state. The count of derivatives uses the
specified Hamiltonian and noise, and the comparison of mixing
times remains open. [Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1897)

## Exact depth for multiple reservoirs

At each order, take the prefixes visible from each reservoir
inside the adjacent quiet stretches. If two supports overlap,
the two matched Pauli sums at a shared site have distinct
partners. Their commutator isolates an individual Pauli there,
and the matched exchange bonds propagate the separation to the
other sites in both supports. Only disjoint paired prefixes
retain their swaps. If there are $b$ such prefix pairs and $u$
unseen quiet sites, the complex kernel dimension before
removing scalars is $2^b4^u$.

At order $k$, each exterior quiet stretch can hold at most $k$
sites and each interior stretch can hold at most $2k$. The
kernel is scalar for two or more reservoirs exactly when these
coverage bounds hold and every reservoir touches a stretch
strictly shorter than its bound. Shortening one interior gap by
one site resolves two adjacent reservoirs. The exact minimum
depth over placements of $m$ reservoirs on $N$ sites, for
$1\le m<N$, is

$$
\left\lceil\frac{N-m+\lceil m/2\rceil}{2m}\right\rceil .
$$

For one reservoir the extra unit excludes equal arm lengths.
When all sites are noisy the undamped traceless space is zero
and the depth is zero. The formula optimizes the order at which
the traceless common kernel vanishes. Quantitative mixing also depends on
the Gramian and the reservoir rates. [Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1897)

## Repeated quiet triples at fixed local and total rates

The repeated layout in Proposition 5.1 has $N=5n+2$, with $n$
quiet triples and $2n+2$ noisy sites. The two end sites are noisy.
Each triple and its adjacent noisy sites form a five-spin cell.
The cell-to-cell exchange bonds join two noisy spins.
[Repeated geometry](https://arxiv.org/html/2612.13133v1#as1_S5.SS4)

Let $J$ be the exchange strength, $\gamma$ the per-axis rate
at each noisy site, and $g=\gamma/J$. The local observation
estimate gives a five-spin quadratic norm with dissipation in
reserve. Tensor these norms and use that reserve to absorb the
symmetric part created by conjugating each intercell exchange.
The argument retains all exchange bonds. With
$e=g/[10^6(1+g^2)]$, the full spectral gap is at least $Je/12$,
uniformly in $N$ at fixed $g$.

The product norm has condition number at most
$( (1+5e)/(1-5e) )^n$. Converting to worst-case trace distance
therefore costs a term linear in $N$ inside the mixing bound.
For trace accuracy $\eta$, the resulting upper bound is
$O_g(J^{-1}[N+\log(1/\eta)])$ at fixed local rate and
$O_a(J^{-1}N[N+\log(1/\eta)])$ at fixed total rate
$a=3(2n+2)\gamma/J$. The corresponding powers at fixed accuracy
are one and two. Proposition 5.1 and the fixed-total conclusion
give powers three and four for this layout. The optimal powers
remain open. [Proof, explicit constants and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1899)

## A lower front at fixed total rate

The Hamiltonian conserves the number of down spins. Put
$\Gamma=3\sum_j\gamma_j$. Starting polarized, each realization
of the Pauli dynamics stays within the excitation sectors
reachable by the number of $X$ or $Y$ jumps it has experienced.
For the projection onto at most $k$ excitations, the resulting
measurement probability is at least the Poisson lower tail
with mean $2\Gamma t/3$. The equilibrium probability is the
binomial lower tail with parameters $N$ and $1/2$. The
difference bounds worst-case half trace distance from below.
For fixed accuracy this gives a placement-independent lower
time of $3N/(4\Gamma)-O(\sqrt{N}/\Gamma)$.

For equal rates on all sites, write $r=4\Gamma/(3N)$. The
tensorized qubit depolarizing log-Sobolev inequality gives
entropy decay with exponent $2r$. The Hamiltonian commutator
contributes zero to entropy production. The polarized product
trajectory has bias $e^{-rt}$ on each spin and commutes with
the exchange Hamiltonian. Together these give the cutoff
center $\log N/(2r)$ with window $O(1/r)$. Along this product
trajectory the trace distance at $(\log N+2c)/(2r)$ tends to
$2\Phi(e^{-c}/2)-1$, where $\Phi$ is the standard normal
cumulative distribution function. [Kastoryano and Temme, Theorem 22 and Lemma 25](https://arxiv.org/abs/1207.3261v2)

With the Hamiltonian set to zero, the output spins for a
polarized input are independent at arbitrary rates. Testing
with their bias-weighted polarization and applying Jensen's
inequality makes the uniform cutoff center optimal to leading
order over all rate allocations. Pairwise averaging the rates
also minimizes the polarized-input distance exactly at each
time by convex order. For the interacting chain, the universal
lower time and the achievable uniform-rate time differ by a
logarithmic factor. [Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1901)

## Where equal rates maximize the spectral gap

Let $r_j=4\gamma_j$ and let $r$ be their mean. If the two smallest
$r_j$ sum to at least $r$, every nonuniform allocation has a
real relaxation eigenvalue strictly between zero and $r$.
Uniform damping has gap exactly $r$. This gives the unique
spectral-gap maximum within the stated region, including every
two-site allocation.

An exchange commutator changes Pauli weight by one. Eliminating
the positive even-weight block at a real decay parameter gives a
Hermitian Schur complement on odd weights. At the mean rate,
the total polarization has zero quadratic form and a nonzero
image whenever rates differ. A separate trial vector avoids the
singular part when the even block touches the mean rate.

For a small imbalance $\gamma_j=\Gamma/(3N)+\varepsilon a_j$
with $\sum_j a_j=0$, the gap drops by $c(a)\varepsilon^2$ to
leading order. The coefficient satisfies
$c(a)\ge (2r/(NJ^2))\sum_{k=1}^{N-1}(\sum_{j=1}^k a_j)^2$.
The cumulative sums are the path edge flows sourced by the rate
imbalance. The global fixed-tolerance trace-mixing optimum
remains open. [Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1903)
