---
bibkey: vomende2022thermaloperations
authors: Frederik vom Ende
year: 2022
title: "Which bath Hamiltonians matter for thermal operations?"
doi: 10.1063/5.0117534
url: https://arxiv.org/abs/2207.11189v4
claim: "Proposition 4(iv) characterizes the closure of finite thermal operations using resonant bath spectra. Section V asks whether the thermal operation definition can restrict bath energy-level degeneracy to the dimension of the system."
strata_touched:
  - D5/S3/QuantumChannels/ThermalOperationDegeneracyRefutation
  - D5/S3/QuantumChannels/ThermalDegeneracyNoUniformCap
  - D5/S3/Quantum/Decoherence/FourLevelBathPhysical
  - D5/S3/Quantum/Decoherence/FourLevelBathCubic
license: citation-only
triage: anchor
---

# Bath Hamiltonians and energy-level degeneracy in thermal operations

## Verified locator

Equation (1) in Section II defines finite-bath thermal operations. Proposition 4(iv) gives the reduction to resonant bath spectra for the closure. The second question in Section V, printed page 20 of arXiv v4, asks for a bound on the bath energy-level degeneracy and proposes the system dimension. [arXiv v4](https://arxiv.org/abs/2207.11189v4) · [J. Math. Phys. 63, 112202](https://doi.org/10.1063/5.0117534)

## Scope and derivation

Equation (1) defines the operation by adjoining a finite Gibbs bath, applying a unitary commuting with total energy, and tracing out the bath. In the bath eigenbasis, energy multiplicities are the dimensions of the eigenspaces. Conjugating the joint unitary by the corresponding bath basis change preserves commutation, the Gibbs preparation and the partial trace. Proposition 4(iv) establishes resonant spectra as sufficient to generate the closure. Corollaries 5 and 6 describe related reductions for commensurate system energies. These results allow the dimensions of the bath energy eigenspaces to vary.

For a qutrit with zero Hamiltonian and four distinct fixed bath energies, Eq. (1) specializes to a Gibbs-weighted mixture of qutrit unitary conjugations, one for each bath energy. The fixed-bath pinching results use this model to derive the weighted phase condition and its cubic criterion.

The second open question in Section V reads “Can one specify an upper bound for how degenerate the energy levels of the bath need to be?” It then conjectures that “the definition of TO can be restricted to such (resonant) bath Hamiltonians which have degeneracy at most dimension of the system.” [Source, arXiv v4](https://arxiv.org/html/2207.11189v4#S5)

The qutrit with energies 0, 1 and 2 at inverse temperature log 2 gives a separation. A resonant bath with six levels and multiplicities (1, 1, 2, 3, 5, 8) admits an energy-conserving permutation for which the ground population on input (0, 2/3, 1/3) is 124/141. Any finite bath with energy-level degeneracy at most three and any exactly energy-conserving unitary give ground population at most 28/33 on that input. The upper bound includes arbitrary real bath spectra and arbitrary finite spectral width.

For the same fixed qutrit, temperature and input, each positive finite cap M admits a separating finite thermal operation. Fractional-part chains give a uniform bound on the ground population for arbitrary finite real bath spectra with cap M. The bound uses the first M + 1 weighted Fibonacci terms and a geometric tail bounded by M. The bath with levels 0 through M + 8 and multiplicity Fib(j + 1) at level j attains a strictly higher ground population by an energy-conserving permutation. The real ground entry at the fixed input is real-linear and continuous in the pointwise topology on matrix maps. Its sublevel set is convex and closed, so the witness lies outside the pointwise closure of the real convex hull of the capped class.

Ding, Ding and Hu give the decomposition by energy residues for equally spaced systems in Lemma 1 of their 2021 paper. Scharlau and Müller use finite energy ladders with energy-conserving permutations for qubits. The qutrit bound uses the two predecessor occupancies in each shell and a finite potential whose Gibbs-weighted sum cancels under an energy translation. [Ding–Ding–Hu](https://arxiv.org/html/2101.05690v2) · [Scharlau–Müller](https://doi.org/10.22331/q-2018-02-22-54)

Musat and Rørdam’s earlier quantitative factorization theorem also implies a higher-dimensional obstruction. For their size-11 Schur channel with parameter t = 31/65, Proposition 2.3 and Example 3.5 force five projections to sum to 31/13 times the identity in a factoring ancillary algebra with faithful trace. Taking the trace in a nonzero representation of finite dimension shows that its dimension is a multiple of 13. A faithful thermal implementation of that channel induces such a factorization over the bath eigenspaces because the channel fixes each system basis projection. The three-level result here separates population transfer on a single fixed diagonal input. [Musat–Rørdam](https://arxiv.org/html/1806.10242#S4)

For a scalar qutrit Hamiltonian, a bath with a single energy is a maximally mixed matrix ancilla. Musat’s Proposition 3.6 gives a rational obstruction in that setting. For the mixture of identity conjugation and conjugation by a diagonal unitary `D` with `I`, `D` and `D*` linearly independent, a reduced identity weight a/b requires b to divide the matrix ancilla dimension. Proposition 3.8 identifies the convex hull of the full-matrix class with the finite-dimensional factorization class. Musat and Rørdam’s Example 3.4 gives the related irrational obstruction using a weighted two-summand commutative ancilla. With arbitrary bath spectra, the rational mixture of identity weight 1/b for b ≥ 3 is realized at any fixed inverse temperature β > 0 by two distinct energies 0 and log(b − 1)/β. Apply D at the lower energy and the identity at the higher energy. Each eigenspace has dimension one, and each unitary channel in the mixture separately has a one-dimensional bath realization. [Musat, Proposition 3.6](https://arxiv.org/html/2512.00432v1#S3.SS6) · [Musat, Proposition 3.8](https://arxiv.org/html/2512.00432v1#S3.SS8) · [Musat–Rørdam, Example 3.4](https://arxiv.org/html/1806.10242v4#S3.Thmtheorem4)

## Exact qubit coherence at finite bath width

Section V also asks for a single family of unitaries that approaches
the qubit coherence frontier through the infinite-temperature limit.
For a qubit of gap $E>0$, put $q=\exp(-\beta E)\in(0,1]$ and fix
downward transfer $b$, with upward transfer $qb$. At bath width
at most $(n-1)E$, with $n\ge2$, let $Z_n=\sum_{k=0}^{n-1}q^k$
and $p_k=q^k/Z_n$. The exact feasible transfer interval is
$[0,1-p_{n-1}]$. At each interior transfer, the largest coherence
magnitude over all finite bath spectra and degeneracies is attained
on the nondegenerate ladder $0,E,\ldots,(n-1)E$.

To compute the optimum, take the real shell rotations with cosines
$$
a_k=(1-v)s^k+v(qs)^{-k},\quad
v=\frac{1-s^n}{(qs)^{-n}-s^n},\quad a_0=a_n=1.
$$
The unique $s\in(0,1)$ gives $b=1-\sum_k p_k a_{k+1}^2$.
The optimum is $\gamma_n=\sum_k p_k a_k a_{k+1}$.
The endpoint coherences are one and zero, respectively.

The paired no-transition blocks in an energy shell share their nonunit
singular values. Sorting them into consecutive scalar chains bounds
the coherence by a Gibbs-weighted mixture of scalar ladder products
with the same survival probabilities. For a chain of $m$ levels,
the minimum of $\sum_k(q^k/Z_m)(a_{k+1}-s a_k)^2$ at fixed
endpoints one is
$$
R_m(s)=\frac{q^{m-1}}{Z_m}
\frac{(1-s^m)^2(1-qs^2)}{1-(qs^2)^m}.
$$
Weighted Cauchy–Schwarz gives this formula and the equality profile.
The strict comparison across lengths follows from convexity of
$x\coth(mx/2)$. Thus every permissible bath satisfies
$(1-b)+s^2(1-qb)-2s|\gamma|\ge R_n(s)$, with equality on the
full ladder at the matching transfer.

The same formulas give continuous shell rotations as $q$ increases
to one. Convergence to $\gamma_*=\sqrt{(1-b)(1-qb)}$ is uniform
on compact subsets up to $q=1$, at transfers bounded away from zero
and one. At fixed $q<1$, the optimal deficit divided by $q^{n-1}$
converges to $(1-q)^2/(2\gamma_*)$. The uniform deficit over
$q\in(0,1]$ has order $n^{-2}$, attained in order at $q=1$. The
width-normalized gap also has a limit for $q=\exp(-Q/n)$.

In the rank-one gate reconstruction model with all observable words
restricted to the energy axis, the same observed process supports every
coherence magnitude between zero and $\gamma_n$. An extra degenerate
Gibbs qubit realizes the intervening dephasing with the same energy
width. For a coherent idle input of Gibbs populations, the attainable
losses of free energy follow by applying the qubit entropy formula at
the two ends. The ambiguity survives reading every incoming and outgoing
bath energy in the allowed circuits. The temperature fixes the work units.
[Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1699) · [Uniform bound and calorimetry](https://github.com/the-omega-institute/trureturing-requests/issues/1699#issuecomment-7452372189) · [Source question](https://arxiv.org/html/2207.11189v4#S5.p5.1)

### Near-optimal baths and channel query cost

At the exact finite-width supporting parameter $s$, the coherence
deficit $\delta$ splits into a trace-alignment error, the Gibbs-weighted
residual gap for shorter runs, and the weighted Dirichlet energy of
cosine errors about their run optima. If
$G=R_{n-1}(s)-R_n(s)$, the Gibbs mass of shorter runs is at
most $2s\delta/G$. Direct sums of long and short optimal ladders
with a transfer correction on the long part attain this coefficient
to first order.

On the full ladder a common bath polar gauge controls the no-transition
blocks. The shell unitarity equations then control the off-diagonal
blocks, and recursive changes of basis along the bath levels remove
their intermediate unitaries. In a general bath, retain the minimum
multiplicity across the full chain and polar-complete the kept
joint-energy compressions. Hilbert–Schmidt orthogonality controls the
coherence error of coordinate removal. The subsequent polar correction
on the retained space is bounded in trace norm by the discarded shell
dimension. These estimates yield a Gibbs-weighted squared distance
$O(\delta)$ to a canonical full ladder on the retained part and a
separate energy-preserving unitary elsewhere. A perturbation of one
output phase saturates the square-root distance order. An arbitrarily
rare flagged ladder can preserve a fixed operator-norm discrepancy
on the full bath.
[Stability, equality and sharpness](https://github.com/the-omega-institute/trureturing-requests/issues/1699#issuecomment-7452555451)

For channel-only access at fixed known transfer and coherence phase,
let $d_{n-1}=\gamma_*-\gamma_{n-1}$ and
$\Delta=\gamma_n-\gamma_{n-1}$. Discriminating these two adjacent
optima at fixed error costs $\Theta(d_{n-1}/\Delta^2)$ quantum
queries and $\Theta(\Delta^{-2})$ if each input is unentangled and
only classical history is retained. A one-bit measurement on a
normalized Choi probe tests the null vector of the positive boundary
channel. The adaptive lower bound uses the exact convex mixture of
the two opposite coherence endpoints. At fixed $q<1$, the costs are
$\Theta(q^{-n})$ and $\Theta(q^{-2n})$. At $q=1$ the adjacent gap has
order $n^{-3}$, which gives costs $\Theta(n^4)$ and $\Theta(n^6)$.
[Query bounds and gap calculation](https://github.com/the-omega-institute/trureturing-requests/issues/1699#issuecomment-7452555688)

### Entanglement budgets for finite-width channel tests

Fix the population transfer and the coherence phase. For two real
coherences $c_0<c_1\le C=\sqrt{(1-qb)(1-b)}$, put $d=C-c_0$ and
$\Delta=c_1-c_0$. Each query prepares a fresh pure system–reference
probe, reads its joint output, and retains the classical outcomes
between queries. If the smaller probe Schmidt probability has cap
$e$, the fixed-error query count is
$\Theta((\Delta^2(1+e/d))^{-1})$. Separable effects give
$\Theta(\Delta^{-2})$ at every probe cap.

Suppose each detector effect decomposes into positive rank-one
effects whose normalized vectors have smaller Schmidt probability
at most $f$. If the reference has ambient dimension at most $R\ge2$,
the count is
$\Theta((\Delta^2(1+\min\{e,(R-1)f\}/d))^{-1})$.
For a cap imposed on the two-dimensional probe support the effective
measurement budget is $f$. A Schur complement bounds the divergence
of one readout and its adjoint version controls the detector budget.
The upper test projects onto a null direction of the limiting
Choi block. Padding its projector in unused reference directions
dilutes its ambient Schmidt probabilities and preserves the observed
event. The resource constraint concerns the effect decomposition.
[Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1699#issuecomment-7452805186)

For an exact copy of a specified rank-one effect on a two-dimensional
probe support, let $\alpha\ge\beta$ be the effect vector's Schmidt
probabilities and let $r=R-2$. The minimum ambient cap is the smaller
root of $(r+1)f-(2r+1)f^2=\alpha\beta$. Splitting the padding between
the two system Schmidt directions attains the bound, with a separable
complementary effect. The optimum is $\beta$ at $R=2$ and is
$\alpha\beta/(R-1)+O(R^{-2})$ as $R$ grows.
[Exact detector budget](https://github.com/the-omega-institute/trureturing-requests/issues/1699#issuecomment-7452865251)
