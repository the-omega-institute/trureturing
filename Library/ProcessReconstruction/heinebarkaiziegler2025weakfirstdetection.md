---
bibkey: heinebarkaiziegler2025weakfirstdetection
authors: Tim Heine, Eli Barkai, Klaus Ziegler, and Sabine Tornow
year: 2025
title: "Quantum Walks: First Hitting Times with Weak Measurements"
doi: 10.48550/arXiv.2506.21168
url: https://arxiv.org/abs/2506.21168v1
claim: "A weakly monitored quantum walk uses the survival operator (I−P+√(1−p)P)U. Its first-detection probabilities are differences of successive survival probabilities."
strata_touched: []
license: citation-only
triage: anchor
---

# Initial-state tomography from first-click records

Heine et al. derive the weak survival operator and first-detection
probabilities. The censored record retains one symbol for survival
through round $N$ and one for each possible first click.
[Heine et al., Eqs. (7), (16)–(19)](https://arxiv.org/html/2506.21168v1)

For a fixed rank-one projection $P$ and strength $0<p<1$, apply a
stationary unitary $U$ after every no-click outcome. The no-click
operator is $K=U\sqrt{I-pP}$ and the one-step click effect is $pP$.
The outcome law across repeated preparations identifies the initial
state for Haar-almost-every $U$ at the sharp horizon $N=d^2-1$.
With $U=I$, only the initial population on $P$ is observed.

If $K$ has simple spectrum in the open unit disk, the rank of the
censored record is $\min(N+1,m)$, where $m$ counts distinct values
of $\overline{\lambda_i}\lambda_j$. In a right eigenbasis normalized
against the rank-one defect vector, the click effects evaluate
monomials at these products. The identity contributes the values
$(1-\overline{\lambda_i}\lambda_j)^{-1}$. Polynomial interpolation
gives the exact rank. A rank-one-defect contraction with prescribed
stable spectrum supplies a witness at each fixed $p$ because the
product of squared eigenvalue moduli is $1-p$. At $p=1$, the maximum
rank is $1+(d-1)^2$. The first projective observation suppresses the
coherences across the detector line and its complement.
[Rank-one-defect inverse spectra](https://arxiv.org/abs/math/0611439v1) · [Analytic proof and Lean goals](https://github.com/the-omega-institute/trureturing-requests/issues/1961)

### Stability as the detector approaches projective strength

Keep $U$ fixed and write $t=\sqrt{1-p}$. Assume the projective
no-click operator has simple stable eigenvalues $0,\lambda_1,\ldots,\lambda_{d-1}$.
Require distinct pair products among the nonzero eigenvalues.
With $\gamma=\det(U)/\prod_{j>0}\lambda_j$, also require that the
$2d-1$ values $0,\overline{\gamma}\lambda_j,\gamma\overline{\lambda_j}$
are distinct. Under these conditions, the smallest ratio of record
total variation to Hilbert–Schmidt state distance has order
$(1-p)^{d-1}$ for every horizon at least $d^2-1$, including the
infinite record. A cluster of $2d-1$ pair products yields the
smallest singular order $t^{2d-2}$. Uniform polynomial interpolation
bounds the full record using the finite prefix.

For fixed accuracy below $1/(2d)$ and fixed confidence above one
half, the minimax copy count has order $(1-p)^{-2d+2}$. Constrained
least squares attains the upper bound at the finite horizon, and a
two-state chi-squared bound applies even to the infinite record.
[Clustered Vandermonde estimates](https://arxiv.org/abs/1909.01927v2) · [Stability and copy-count proofs](https://github.com/the-omega-institute/trureturing-requests/issues/1961#issuecomment-7606996279)

The first-click effect space specializes the repository's finite
closure theorem. Zhuravlev and Filippov study tomography using full
outcome strings from a repeated device. Kech treats observations after
different numbers of steps of a known evolution.
[First-event effect space](../../Blueprint/D5/S3/Quantum/Measurement/GeneralInstrumentEffectClosure.md) · [Sequential measurement](https://arxiv.org/abs/2004.00966v2) · [Dynamical tomography](https://arxiv.org/abs/1605.06786v2)

Domingo, Tsurkan and Sagingalieva vary the post-click state using a
tilted reset. That reset leaves the stopped first-click law invariant.
Changing the no-click update instead changes the effect space while
the one-step POVM stays fixed. The round index specifies instrument
order.
[Tilting the click update, Eq. (6)](https://arxiv.org/html/2612.15267v1)
