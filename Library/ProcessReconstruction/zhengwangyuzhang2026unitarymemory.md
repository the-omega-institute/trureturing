---
bibkey: zhengwangyuzhang2026unitarymemory
authors: Congcong Zheng, Kun Wang, Xutao Yu, and Zaichen Zhang
year: 2026
title: "Quantum Memory Advantage for Nonadaptive Unitary Tomography"
doi: 10.48550/arXiv.2612.11096
url: https://arxiv.org/abs/2612.11096v1
claim: Query-optimal nonadaptive unitary tomography requires ancillary log dimension of order at least d at high precision. Sequential compression of a parallel protocol achieves the query optimum using log memory of order d squared times the logarithm of reciprocal precision.
strata_touched: []
license: citation-only
triage: anchor
---

# Coherent memory for nonadaptive unitary tomography

Definition 6 uses forward queries, known controls, and independently
initialized experiments with fixed settings and separate terminal POVMs.
Theorem 17 combines a Holevo bound on terminal records with the local
sensitivity of coherent queries. Theorem 21 realizes the query-optimal
parallel algorithm with one terminal measurement. The conclusion asks for
the least peak quantum memory at optimal query scaling.
[Model and bounds](https://arxiv.org/html/2612.11096v1)
· [Parallel protocol](https://arxiv.org/abs/2609.38145v1)

For a single terminal measurement, channel packing and the register
dimension determine the tight logarithmic memory order
$(d^2-1)\log(1/\varepsilon)+O(d^2)$. For several terminal measurements, a
converse using the ordered per-experiment dimensions shows that $o(d)$
readouts with $\exp(O(d))$ memory cannot restore query-optimal scaling
alongside polynomial-memory readouts at inverse-polynomial precision.
[One readout](https://github.com/the-omega-institute/trureturing-requests/issues/1803)
· [Several readouts](https://github.com/the-omega-institute/trureturing-requests/issues/1803#issuecomment-7523143140)

For an exact equivariant terminal state, the carrier can be any
finite-dimensional unitary representation and the state can be mixed.
The Weyl dimension formula bounds the deviation of a highest weight
from its median. This bounds the Casimir and hence the total information
at a physical query budget. At query-optimal scaling the carrier needs
$\log(dk)\ge(d-1)\log(1/\varepsilon)-O(d)$.
The bound also gives a quantitative obstruction to approximating each
readout law by a small equivariant orbit. At $O(d)$ memory qubits the
query-weighted Haar-average total variation error stays bounded away
from zero at optimal query scaling and high precision.
The unrestricted minimum remains open.
[Exact and approximate terminal equivariance](https://github.com/the-omega-institute/trureturing-requests/issues/1803#issuecomment-7544286809)

In an exact stream preserving all intermediate canonical pure states,
the ancillary rank at a prefix equals the sum of products of adjacent
irrep dimensions over the occupied Young branching edges. This rank
can be attained with compatible fixed isometries. At linear tensor
degree, repeated representations of one known-control composition
still exhibit a dimension-dependent query overhead at exponential
peak memory.
[Exact streaming](https://github.com/the-omega-institute/trureturing-requests/issues/1803#issuecomment-7543752671)
· [Repeated representations](https://github.com/the-omega-institute/trureturing-requests/issues/1803#issuecomment-7543764015)

For coherently superposed Haar paths, a joint POVM independent of the
sampled controls carries at most $\log 48$ nats about the local perturbation,
even with the controls supplied to the decoder. A fixed POVM chosen
using those controls is allowed by the tomography model.
[Coherent paths](https://github.com/the-omega-institute/trureturing-requests/issues/1803#issuecomment-7544603889)

At block depth of order $d/\varepsilon$, any measurement chosen with
the full Haar design has only $o(d)$ information per block for
$\varepsilon=o(1/d)$. The proof combines Gaussian frequency separation
with an averaged spectral-transport estimate. For a square-root frame
POVM with predetermined weights, the exact hook spectrum yields a memory-sensitive
query bound for arbitrary block depths.
[Arbitrary terminal measurement at high precision](https://github.com/the-omega-institute/trureturing-requests/issues/1803#issuecomment-7545124319)
· [Finite square-root frame](https://github.com/the-omega-institute/trureturing-requests/issues/1803#issuecomment-7545110402)

At sufficiently small precision depending on dimension, averaging
over the hidden center after fixing the controls bounds the information
at arbitrary block depths. The iid Haar repeated-path architecture
with arbitrary seed-dependent readouts and amplitudes then requires
$\Omega(d^{5/2}/\varepsilon)$ queries.
[Arbitrary-depth phase averaging](https://github.com/the-omega-institute/trureturing-requests/issues/1803#issuecomment-7545530019)

An exact-state fourth-moment proof extends the query lower bound to
all precisions and allows four-control joint marginals with density
bounded by $e^{Kd}$ relative to product Haar. An unmatched branch
block pairs a high-dimensional character with the dual component
of the product of the remaining autocorrelations. The resulting
inverse-square dimension estimate gives $O(1)$ accessible information
per sufficiently deep block, uniformly over amplitudes and POVMs
chosen using the controls. With $L\le e^{Bd}$ branches,
$Q=\Omega_{B,K}(d^2/(\varepsilon^2+\varepsilon/\sqrt d))$.
At the optimal query count, the branch register instead requires
$\log L_*\ge\tfrac{d-1}{2}\log(1/\varepsilon)
-O_{C,K}(d+\log(1+\log(1/\varepsilon)))$.
[Exact fourth moment and memory converse](https://github.com/the-omega-institute/trureturing-requests/issues/1803#issuecomment-7546362311)

When coherent paths instead sample a fresh control at each query, the
relative product of two inputs follows a conjugation recursion. Low-degree
characters control the centered fourth moment uniformly over all terminal
POVMs selected using the design. The same estimate holds for exact unitary
four-design reference laws and joint domination on at most four complete
control words. At optimal query scaling the logarithmic branch memory is
at least of order $(d/\varepsilon)\log(2+d\varepsilon)$ for
$d\varepsilon\ge1$, and $d^2\log(2+1/(d\varepsilon))$ for
$d\varepsilon\le1$, up to the control-density cost. At very large depth
the Haar measure near scalar unitaries determines the character-moment
exponent $(d^2-1)/2$.
[Fresh controls and exact four-designs](https://github.com/the-omega-institute/trureturing-requests/issues/1803#issuecomment-7546745047)

The same two memory regimes hold for fresh four-design controls on the
entire active register, including query and ancillary systems. The
relative character is evaluated at $T\otimes I_k$. Sparse mixed-tensor
weights express the character as a phase average with a uniform moment
estimate in the ancillary dimension $k$. A linear pullback of positive
effects gives the fourth-moment estimate for arbitrary design-dependent
input states and readouts on the actual output.
[Controls acting jointly on query and memory](https://github.com/the-omega-institute/trureturing-requests/issues/1803#issuecomment-7546923649)

The memory lower bound extends to approximate four-designs measured by
spectral moment defect $\delta$. Pairing two twirls yields the exact norm
of a rank-one line and its contracted orthogonal complement. Haar
translation centers the conditional fourth moment by an orthogonal
projection. The moderate-depth rate depends on
$\delta^2+1/(d\varepsilon)$ and agrees in order with exact designs for
$\delta\le d^{-1/2}$. Each fixed defect below one preserves the
ultra-high-precision memory rate.
[Approximate four-design controls](https://github.com/the-omega-institute/trureturing-requests/issues/1803#issuecomment-7547231792)

Temporally correlated controls can instead be emitted by a joint Markov
state. Absolute $L^2$ contraction between successive states and joint
balanced moments of total order four give a multiplicative bound on
relative characters, including for shared reuse events across paths.
At sufficiently high precision the logarithmic peak-memory lower bound
retains the exponent from the Haar volume near scalar unitaries. A
sliding-window chain with nilpotent mean-zero transition shows why
eigenvalue radii alone give no uniform decay of the centered moment.
[Markov controls and the spectral counterexample](https://github.com/the-omega-institute/trureturing-requests/issues/1803#issuecomment-7547706323)

Two conjugate block-Haar subgroups allow actual mixing across coherent
paths. In balanced degree two the invariant-space angle is bounded
through the squared moduli of the path mixer and the swap intertwiners.
For a Fourier path basis the cosine bound is at most $2/d$, uniformly
in the number of paths. Four-query groups then control relative
characters and give the same two memory regimes as in the full-register
Haar model. The proof also covers a bounded spectral moment defect
within each subgroup.
[Fourier-mixed controls](https://github.com/the-omega-institute/trureturing-requests/issues/1803#issuecomment-7548516805)

Several prescribed oracle words can be connected by a causal
quantum tester with retained memory. Independent Haar word outputs
supply a normalized reference distribution on actual histories, and
the doubled Choi carrier gives an operator bound for entangled effects.
The centered variance averages over a common Haar unknown and the
exogenous design. For a fixed number of comparable-depth slots per
batch the ultra-high-precision peak-memory order persists. A separate
finite inequality applies to one batch with no intermediate reset.
[Coherent word batches and causal testers](https://github.com/the-omega-institute/trureturing-requests/issues/1803#issuecomment-7549106903)

A schedule may set aside arbitrary forward-query words of total degree q.
A fixed Haar polynomial carrier of dimension R = binom(q + d² − 1, q)
absorbs their controls and contributes log R to the reference information
bound. The centered fourth moment of the other words is weighted by
the carrier's overlap. The operator estimate permits any tester chosen
from the full design, with domination only on the marginal control law
of the words subject to mixing. The resulting converse admits an
amortized short-query budget across independently reset batches and
a small constant times d² arbitrary forward queries in one batch.
[Heterogeneous word batches and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1803#issuecomment-7549868589)
· [Christoffel variational principle](../Estimation/simon2008christoffel.md)
· [Compact-group Nikolskii inequality](https://arxiv.org/abs/1403.3430)

An orthogonal projection for each subset of word slots gives a separate
centered fourth moment. Positive-effect testing contracts the Haar
complement, so each error term carries only its own active dimensions.
A repeated-control example retains a nonzero joint error even when
both singleton errors decay.
[Subset dimension bound and shared-control counterexample](https://github.com/the-omega-institute/trureturing-requests/issues/1803#issuecomment-7550180043)

Selected joint design twirls between ordinary controls contract the
centered subset moments. The information bound permits shared prefixes
whose joint control law is singular relative to the product of its slot
marginals. Single-query spans contribute the relative-character factors.
[Conditional twirls and the shared-prefix query bound](https://github.com/the-omega-institute/trureturing-requests/issues/1803#issuecomment-7550815313)

Using one shared Haar unitary per group of identical words gives a
reference law even for complete reuse of the control record. The
Schur–Weyl covariance on the symmetric carrier supplies a positive-
effect moment bound. For b repetitions, bounded-degree relative
characters give a peak-memory lower bound with precision coefficient
(d² − 1)/(16b) when dε tends to zero.
[Shared Haar reference and repeated-word memory bound](https://github.com/the-omega-institute/trureturing-requests/issues/1803#issuecomment-7551224666)

A common Haar reference also applies to different representation
encodings of one word. The coefficient-space covariance is flat after
orthogonalizing the distinct irreducible sectors. Heat hypercontractivity
controls the reference fourth moment by the effective highest weights.
For a defining slot paired with its conjugate, the forward implementation
costs d queries per base layer even on dimension dk.
[Mixed representation encodings and forward-query costs](https://github.com/the-omega-institute/trureturing-requests/issues/1803#issuecomment-7551500763)

A measurement selected from a fixed family by a control-dependent
index $J$ carries at most $\log 48+H(J)$ nats in the same repeated-path
model with predetermined amplitudes and depth at least $d$.
[Measurement selection and finite-center SDP](https://github.com/the-omega-institute/trureturing-requests/issues/1803#issuecomment-7545657249)

With hidden independent seeds, the expected product of terminal dimensions
bounds the peak density of an exactly reproduced covariant kernel.
The expected log product bounds its information radius. A qubit example
realized with forward queries exhibits unbounded translate rank after
marginalizing the seed.
[Seeded covariant kernels](https://github.com/the-omega-institute/trureturing-requests/issues/1803#issuecomment-7544679230)

The information bound concerns the accessible quantum register and the
classical transcript. A physical energy, clock, or erase-work budget
requires additional assumptions.
