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

## The global spectral-gap optimum on three sites

For $N=3$ the restriction on the two smallest rates can be
removed. Let $a,b,c$ be the rates $4\gamma_j$, let
$r=(a+b+c)/3>0$, and let $J>0$. Every nonuniform allocation has a
positive real decay eigenvalue below $r$. Uniform rates attain
$r=4\Gamma/9$, the unique optimum over the entire nonnegative
fixed-total simplex.

For a largest rate below $2r$, the odd-weight Schur complement
gives the comparison above. When the central rate equals $2r$,
the only singular even-weight part at $r$ is on the endpoint
pair. The first-order trial perturbation of total magnetization
uses only single-site Pauli factors, whose exchange observations
are on adjacent pairs. The Schur quadratic form therefore
remains finite and has a negative direction as the real decay
parameter approaches $r$ from below.

When the central rate exceeds $2r$, the traceless part of
endpoint reflection has decay eigenvalue $a+c$. If both endpoints
have zero rate, the reflection is stationary. A real decaying
eigenvalue still follows from the cubic
$x(x-b)^2+36J^2x-8J^2b$, which changes sign between zero and $b/3$.

In the remaining case one endpoint has rate at least $2r$. Set
that rate to $a=2(b+c)+h$ with $h\ge0$. The decay generator leaves
an explicit eight-dimensional real Pauli subspace invariant. Its
characteristic polynomial has positive constant term by
accretivity and endpoint observability. Substituting $a=2(b+c)+h$
into its value at $r$ gives the negative of a polynomial with
nonnegative coefficients, strictly positive also at $h=0$.
The resulting real root is an eigenvalue of the full generator
by invariance. The unrestricted comparison for $N\ge4$ and
the trace-mixing optimum at fixed tolerance remain open.
[Exact block, polynomial and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1907)

## Sharp short-time contraction and its optimal allocation

Let $S$ consist of $b$ noisy sites, with $1\le b<N$. Suppose each
noisy site has at most one quiet neighbor. Use physical time and
write $K=D-i[H_N,\cdot]$, $r_j=4\gamma_j$ for $j\in S$, and
$F_k=\{v:\operatorname{dist}(v,S)=k\}$. For a site $v\in F_k$, put
$R_v=\sum_{j\in S:\,|j-v|=k}r_j$. With $m$ the largest distance
to $S$, the induced Hilbert–Schmidt norm on traceless operators is

$$
\|e^{-tK}\|_{2\to 2}
=1-\frac{(8J^2)^m\min_{v\in F_m}R_v}
{(2m+1)!\binom{2m}{m}}\,t^{2m+1}+O(t^{2m+2}).
$$

The general expansion is Theorem 2.7 of Achleitner, Arnold and
Carlen. Their coefficient is the least squared norm of
$D^{1/2}K^m$ on unit vectors in the last nonzero derivative kernel,
divided by $(2m+1)!\binom{2m}{m}$. This incorporates the freedom
to choose a different least-contracted direction at each time.
The squared semigroup norm has twice the displayed loss
coefficient. The repository's
[exact derivative-layer pivot](../../D5/S3/Observer/Linear/DerivativeLayerExactPivot.lean)
already proves the monic shifted Legendre minimization used in the
denominator. [General expansion](https://arxiv.org/html/2109.10784v5#S2.Thmthm7)

Here the last-layer minimum can be evaluated on the full operator
space. Write $V_k=\bigcap_{i<k}\ker D^{1/2}K^i$ on traceless
operators. The space $V_1$ acts only on the quiet sites. Inductively,
if $V_k$ acts only on sites at distance at least $k$, a Pauli word
$P$ there can reach a noisy site $j$ in $k$ steps only by following a
shortest path from a nonidentity factor at a site $v\in F_k$ to $j$.
Each step must use the next exchange bond since it can extend the
support by at most one edge. A damping factor consumes a step
without extending the support. There is at most one such path
into a given $j$ by the restriction on its quiet neighbors.

The intermediate path sites have distance less than $k$ to $S$,
so their input factors are identities. On a nonidentity input
factor $\sigma^a\otimes I$, the bond commutator
$i[J\sum_c\sigma^c\otimes\sigma^c,\cdot]$ produces two orthogonal
Pauli words of amplitude magnitude $2J$. Its three outputs for
$a=X,Y,Z$ are orthogonal, since their ordered pairs of distinct
Pauli labels belong to different commutators. The output on $I\otimes I$
is zero. Iterating along the path therefore multiplies squared
norm by $(8J^2)^k$ on the source's traceless factor and preserves
the inner-product orthogonality of the different Pauli inputs on
that factor and every spectator site. Each output has precisely
one noisy site in its support, so the path images for different
$j$ are orthogonal and $D^{1/2}$ multiplies each by $\sqrt{r_j}$.
Thus for $X=\sum_P x_P P\in V_k$ in the normalized Pauli basis,

$$
\|D^{1/2}K^k X\|_2^2
=(8J^2)^k\sum_P |x_P|^2
\sum_{v\in\operatorname{supp}P\cap F_k}R_v .
$$

Its kernel removes exactly the sites at distance $k$ and proves the
induction step. At $k=m$ the minimum on the unit sphere is attained
by a single Pauli on a site minimizing $R_v$. Since the channel is
Hermiticity-preserving, its norm on real Hermitian traceless
operators is the same as on their complexification. Every real
traceless direction is proportional to a difference of states,
using a sufficiently small perturbation of the maximally mixed
state. This coefficient therefore also governs the worst
short-time relative Hilbert–Schmidt distinguishability loss
between input states.

At fixed placement and budget $\Gamma=3\sum_{j\in S}\gamma_j$,
each receiving reservoir contributes to at most one $R_v$.
Giving equal total rate to these disjoint groups yields
$\sup\min_{v\in F_m}R_v=4\Gamma/(3|F_m|)$. If some reservoirs
receive no shortest path from $F_m$, the supremum is approached
by decreasing their positive rates to zero. For a single endpoint
reservoir, $m=N-1$ and the only group rate is $4\gamma$.

There is also a closed optimum over the restricted layouts.
For fixed $N,b$ and total budget, minimize the power of the loss
at zero, then maximize its coefficient. Put $q=N-b$,
$m_*=\lceil q/b\rceil$ and $h=q-b(m_*-1)$. The optimum power is
$2m_*+1$ and the supremum of its coefficient is

$$
\frac{(8J^2)^{m_*}}{(2m_*+1)!\binom{2m_*}{m_*}}
\,\frac{4\Gamma}{3h}.
$$

To prove this, an exterior quiet run has length at most $m$ and
uses one reservoir. An interior run has length at most $2m$ and
uses two. The runs use distinct reservoirs, so $q\le bm$. At
depth $m_*$ an exterior run contributes one site to $F_{m_*}$
exactly at length $m_*$. An interior run contributes one at
length $2m_*-1$ and two at length $2m_*$. Summing these
contributions gives $|F_{m_*}|\ge h$. To realize equality, pair
the $b$ reservoirs into $\lfloor b/2\rfloor$ interior runs and
give the remaining reservoir, if any, an exterior run. Place
consecutive runs between adjacent noisy pairs. Start at length
$2(m_*-1)$ in each interior run and $m_*-1$ in the exterior run.
The remaining $h$ sites fit within the one- and two-site
increments, each of which contributes exactly one farthest
site. Zero-length runs just put their reservoir sites next to
their neighbors. Each active group uses at most two reservoirs,
so attaining the supremum with strictly positive rates requires
$h\ge\lceil b/2\rceil$. When this holds, start with one increment
per run and distribute the rest among the interior runs. This
activates all reservoirs and attains the coefficient.

This solves the short-time Hilbert–Schmidt placement and rate
problem in the stated layout class. Choe and Kang's global
fixed-tolerance trace-mixing optimum remains open.
[Source model and placement question](https://arxiv.org/html/2612.13133v1)
[Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1906)

## Exact first-layer contraction with shared reservoirs

Suppose every quiet site borders a reservoir. Join two quiet
sites by an edge of weight $r_j=4\gamma_j$ when they share
reservoir $j$. A reservoir with one quiet neighbor gives a
boundary weight there. The quiet-site graph is a union of paths.
On an $L$-vertex path, write $w_1,\ldots,w_{L-1}$ for edge
weights and $w_0,w_L$ for the boundary weights, using zero at a
missing boundary. Let $\mu$ be the least of the singleton costs
$w_{i-1}+w_i$ and the adjacent-pair costs $w_{i-1}+w_{i+1}$ across
these paths.

The least first-layer Gram eigenvalue on traceless quiet
operators is $8J^2\mu$. When $\mu>0$ the depth is one, and the
Hilbert–Schmidt norm loss is $\frac23 J^2\mu\,t^3+O(t^4)$.
A zero pair cost gives a quiet correlation invisible in the first
derivative. Subsequent derivatives depend on the exchange bonds
between physically adjacent quiet sites.

The Gramian, divided by $4J^2$, is a weighted sum of spin
Casimirs. At each quiet site the adjoint Pauli action splits into
spin zero on the identity and spin one on the traceless factors.
On a contiguous segment of active spin-one factors, each
exterior bond contributes twice its weight. On internal bonds
write $Q_i=(S_i+S_{i+1})^2$. The three-spin angular-momentum
decomposition gives $Q_i+Q_{i+1}\succeq 2I$. Assign mass to
consecutive pairs of bonds with each bond's weight as capacity.
The adjacent inequality gives an internal lower bound of twice
the largest total assigned mass. By bipartite vertex-cover
duality this is twice the least weight of a cover of the path of
internal bond indices. Inserting the two boundary indices into
the cover leaves consecutive selected indices at distance at
most two. Their weights include a singleton or adjacent-pair
cost, hence at least $\mu$ in total. The segment bound extends to
the full tensor sum. A single Pauli or the spin-one singlet on a
pair realizes the corresponding minimum.
[Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1908)
