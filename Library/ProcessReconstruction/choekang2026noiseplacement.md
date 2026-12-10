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
