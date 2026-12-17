---
bibkey: tu2026algebrapagecurve
authors: Jingxin Tu, Pim van den Heuvel, Jeremy van der Heijden, Erik Verlinde
year: 2026
title: A Page Curve for Generalized Entropy from Algebra Inclusions
doi: null
url: https://arxiv.org/abs/2612.11891v1
claim: "A finite-index inclusion supplies a two-sided generalized entropy bound. Section 5 asks for additional physical input to compare entropies at infinite index."
strata_touched:
  - D5/S3/Quantum/Information/OrthogonalRecordEntropy
license: citation-only
triage: anchor
---

# Conditional entropy under an energy cutoff

In the matrix example, the black hole side of equation (2.8) is minus
the entropy of the emitted system conditioned on the retained system.
For a type I tensor factor, choose a Hamiltonian with ground energy
$h_0$ and an unbounded discrete spectrum of finite multiplicity. Compare the original
conditional entropy with that of the normalized projection onto energies
at most $L$. The mean energy bound $E$ and Hamiltonian are independent
inputs. The general infinite-index trace comparison remains open.
[Source, Sections 2 and 5](https://arxiv.org/html/2612.11891v1)

For $h_0<E<L$, let $F_{\leq L}(x)$ and $F_{>L}(y)$ be the sector entropy
suprema at mean energies at most $x$ and $y$. Over
arbitrary quantum side information, the worst error in either sign is

$$
\sup_{(1-q)x+qy\leq E}\bigl[h(q)+q(F_{\leq L}(x)+F_{>L}(y))\bigr],
$$

where $q$ is the discarded probability and the energies must be
feasible in their sectors. The binary entropy $h(q)$ survives when the
side-information marginals coincide. Purifying the retained sector and
taking a product in the discarded sector realizes the positive error.
Purification duality gives the negative error. The proof and the
finite-dimensional formalization target are recorded in the request.
[Exact optimization and proof](https://github.com/the-omega-institute/trureturing-requests/issues/1884)

As $L$ grows, the worst error tends to $(E-h_0)\beta_c$, where
$\beta_c$ is the convergence abscissa of $\operatorname{Tr}e^{-\beta H}$.
Uniform convergence holds exactly when this abscissa is zero. A
counting function asymptotic to $K L^d$ gives error asymptotic to
$(d+1)(E-h_0)\log L/L$. Winter bounds the normalized projection error.
Shirokov's entropy discontinuity theorem gives the same spectral
coefficient for ordinary entropy along energy-bounded sequences.
[Winter, Section IV](https://arxiv.org/html/1507.07775v6#S4) · [Shirokov, Proposition 4](https://arxiv.org/html/1602.05930v1#S3.SS4)

## Limited quantum side information

Shift the Hamiltonian to ground energy zero and write $E$ for the
excitation budget. For a memory of dimension $r$, let $e_i$ be the
discarded energies in increasing order, including multiplicity.
Define $b_L(r)$ by $\sum_{i=1}^r e^{-b_L(r)e_i}=1$. If some Gibbs
partition function is finite, the supremum of
$S(C|B)_{\rho_{\leq L}}-S(C|B)_\rho$ is
$E b_L(r)+O_{E,H}(\log(L)/L)$, uniformly in $r$. The root follows
from the maximum entropy per unit of energy at Schmidt rank at most
$r$. A purified tail with the optimizing Gibbs weights attains the
main term.

For the positive signed error, the exact cutoff formula replaces the
unrestricted low-sector entropy by its maximum at rank at most $r$.
The high-sector term stays unrestricted. The formula follows by
minimizing conditional entropy over the convex energy-constrained
head state set, whose extreme points are pure states.

If $\log N(t)/t\to\beta_c$ for the spectral counting function and
$\log r(L)/L\to\kappa$, this signed supremum tends to
$E\min(\beta_c,\kappa)$. The opposite signed supremum tends to
$E\beta_c$ even for a trivial side register. A lacunary spectrum
with the same Gibbs abscissa can make the first limit fail. For
$N(t)\sim Kt^d$ and $r(L)\geq2$ with $\log r(L)/\log L\to\kappa$,
the negative signed supremum is asymptotic to
$(1+\min(d,\kappa))E\log L/L$. For every
fixed $r\ge 2$ the signed decrease is asymptotic to $E\log(a)/a$,
where $a$ is the least discarded energy. For $r=1$ it has order
$1/a$. The memory restriction specifies side information available
at the observation. An erasure work calculation also requires a
physical memory model.
[Signed formulas and proof](https://github.com/the-omega-institute/trureturing-requests/issues/1887)

## Pure input optimum and finite spectral reduction

For $0<E<L$, suppose the discarded sector is nonempty. The largest
negative signed error over pure inputs is the maximum Shannon entropy
at mean energy at most $E$ on one ground vector and the first $r-1$
discarded levels, or all discarded levels if there are fewer.
Rank-one interlacing bounds the energy of the passive rearrangement
of the memory spectrum on this list. A pure state with those Schmidt
weights attains the bound.

When the retained sector has dimension at least two, a rank-two input
gives strictly greater error than every pure input. Inserting a small
probability $z$ in a second retained eigenvector adds an entropy term
of order $z\log(1/z)$ while adjusting the tail probability costs
order $z$. A singleton retained sector has a pure optimizer.

For the mixed optimum, fixing the joint retained block of rank $k$
allows a completion of rank $k$ by convex extremality. The discarded
system marginal then needs only the first $rk$ discarded energies,
with multiplicity. Thus if the retained system has dimension $m$,
the mixed value is attained with at most $r^2m$ discarded system
directions. This reduces the original optimization to a finite head
matrix and a rectangular tail factor, preserving the off-diagonal
coherence between them.
[Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1889)

## Energy threshold for a fixed retained block

Fix the normalized retained block $\sigma$ and the discarded weight
$0<q<1$. Put $p=1-q$, let $\lambda$ be the decreasing spectrum of
$\sigma$, and let $b$ be the decreasing spectrum of its memory marginal. The
least input entropy compatible with the block is the entropy of
$(p\lambda_1+q,p\lambda_2,\ldots)$. The largest compatible memory
entropy comes from $w_i=\max(p b_i,c)$ with $\sum_i w_i=1$. These two
values are achieved together precisely when the memory law
$(w-pb)/q$ fits in the discarded system and its passive energy is
within budget. The passive energy pairs the largest probabilities
with the lowest discarded energies. This yields the exact negative
signed error whenever the threshold holds.

With only one accessible discarded direction, the two entropy terms
share the squared singular values of the tail factor. Aligning its
Gram matrix with $\sigma$ and orienting its memory spectrum in the
opposite order to $b$ attain both spectral extrema for those singular
values. Write $d=\min(\operatorname{rank}\sigma,r)$ for memory
dimension $r$ and $\beta_i=b_{r+1-i}$. When some $\lambda_i>\beta_i$
for $i\le d$, the normalized squared singular values are
$s_i=p(\lambda_i-R\beta_i)_+/[q(R-1)]$, where the unique $R>1$
gives $\sum_{i=1}^d s_i=1$. Otherwise a rank-one tail suffices.
A pure tail always suffices for a qubit memory in this setting.
A three-dimensional memory admits a fixed-block example in which
every optimal tail has rank two.
[Sharp threshold, optimizer and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1891)

## Qubit memory at any feasible tail energy

Let $b_1\ge b_2$ be the retained memory eigenvalues and $Y$ the
upper bound on the normalized tail energy. With a simple tail
ground energy $a_1$ and a second level $a_2$, set
$\delta=(Y-a_1)/(a_2-a_1)$. Use $\delta=0$ for a one-dimensional
tail, and $\delta=1/2$ when the tail ground space has dimension at
least two. The optimal smaller Schmidt weight of a pure tail is
$z=\min\{\delta,\max\{0,(1/2-pb_1)/q\}\}$. The exact maximum of
$S(C|B)_\sigma-S(C|B)_\rho$ is

$$
S(\sigma)-S(b)-H(p\lambda_1+q,p\lambda_2,\ldots)+h(pb_1+qz).
$$

Attach the pure tail to one top retained eigenvector. The largest
eigenvalue of a mixed tail bounds its possible gain in memory
entropy and the minimum joint entropy it must incur. Comparing
the two binary entropy slopes shows that the gain cannot exceed
the cost. Mixed ties exist precisely when one tail direction is
accessible, the retained joint spectrum is $(1/2,1/2)$, and the
retained memory is maximally mixed.
[Exact qubit formula, equality case and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1892)

## Two discarded modes with pure qutrit memory

Suppose the joint retained state has spectrum $(1-\lambda,\lambda)$,
its qutrit memory marginal is pure, and the discarded system has
dimension two. Set $\delta=\min\{1/2,(Y-a_1)/(a_2-a_1)\}$ for
distinct tail energies and $\delta=1/2$ for equal energies.
When $q\le 2/3$, put $s=\max\{0,\lambda-\delta/p\}$ and
$u=\min\{1/2,s+\delta\}$. The exact maximum is

$$
h(\lambda)+h(q)+q h(u)-h(p\lambda+qs).
$$

A pure tail attains this value exactly when $\delta\ge p\lambda$.
Below that value, the displayed optimizer has a rank-two tail
and every optimal tail is mixed.

For arbitrary $q$, write the sorted tail memory spectrum as
$(1-u,u-w,w)$. On the complementary pair of qubits, the least
possible smaller factor eigenvalue is $\max\{w,u-\delta\}$.
A two-by-two positive block with eigenvalues $u-w,w$ realizes
it. At each feasible $u$, a clipped affine choice of $w$ maximizes
the entropy difference. Evaluating the resulting piecewise
function at the endpoints and roots of polynomials of degree
at most three gives the exact answer. At $q=9/10$, $\lambda=1/2$
and $\delta=p\lambda$, an explicit mixed completion strictly
improves on the best pure tail.
[Proof, cubic calculation and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1893)

## Tail rank and the low-probability entropy coefficient

Take a uniform rank-$N$ retained block with a pure marginal on a
memory of dimension $N+1$. Let $F_s(q,E)$ be the optimum with
discarded weight $q$, tail rank at most $s\le N$, and normalized
mean tail energy at most $a_1+E$. Repeat each shifted energy
$a_j-a_1$ exactly $s$ times. Let $G_s(E)$ be the maximum entropy
of a probability law on the lowest $N$ of these levels, or all
available levels when there are fewer, with mean at most $E$.
For $0<q\le N/(N+1)$,

$$
h(q)+qG_s(E)\ \le\ F_s(q,E)\ \le\ h(q)+qG_s(E)+(N-1)q^2 .
$$

Purification replaces the tail Hamiltonian by $H_Q\otimes I_s$.
Passive rearrangement bounds the energy of the tail memory
eigenvalues. When its spectrum has $N+1$ positive eigenvalues,
move the smallest weight into the lower energy levels. The
entropy comparison follows from $1-q\ge q/N$. A coherent
completion realizes the first-order coefficient. The probability
range is sharp uniformly over tail spectra and budgets. Above
it, a pure tail can give a uniform marginal on all $N+1$ memory
levels while attaining the merged joint spectrum.

For a simple ground energy, the rank-$(N-1)$ coefficient reaches
$\log N$ exactly at excess energy $(a_2-a_1)/N$. The rank-$N$
coefficient already equals $\log N$ at the ground. Below that
gap-dependent budget, every optimum has tail rank at least $N$
for sufficiently small positive $q$. Some optimum has rank
exactly $N$. The construction that achieves the first-order
value occupies just the ground mode on the discarded system.

When $s\dim Q\le N$, the value at every $0<q<1$ is
$h(q)+qG_s(E)+\log N-H(x_0)$, where $x_0$ has $s$ entries
$p/N+q/s$ and $N-s$ entries $p/N$. The entropy deficit from
departing from the Gibbs memory law covers the gain from making
the auxiliary marginal less uniform. For a simple tail spectrum
below the mean energy of the uniform law on the selected repeated
levels, the second-order coefficient is
$\frac N2(\sum_i\mu_i^2-1/N)$. Here $\mu$ is the auxiliary
spectrum of the passive Gibbs purification. Each complete group
of $s$ repeated levels contributes equally to $s$ coordinates,
and the last partial group adds its common Gibbs weight to the
corresponding number of coordinates.
[Proof, rank-three example and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1894)
