---
bibkey: baumgratz2014coherence
authors: T. Baumgratz, M. Cramer, M. B. Plenio
year: 2014
title: Quantifying Coherence
doi: null
url: https://arxiv.org/abs/1311.0275v3
claim: Relative entropy of coherence is the entropy gain under diagonal pinching and vanishes exactly for diagonal states; coherent-copy correlation and unnormalized spectral-readout equality follow by the explicit reductions below.
strata_touched:
  - D5/S3/Quantum/Information/CoherentCopyCorrelationTax
  - D5/S3/Quantum/Divergence/SpectralReadoutEntropyEquality
  - D5/S3/Quantum/Decoherence/FourLevelBathEntropyBudget
license: citation-only
triage: anchor
---

# Coherence and equality under diagonal readout

## Verified locator

The exact upstream locator is:
https://arxiv.org/abs/1311.0275v3

The retrieved arXiv PDF identifies itself as arXiv:1311.0275v3 and gives the
title and authors above. Its printed and PDF page numbers agree. Page 2
defines incoherent states as the diagonal density matrices, equation (3),
and states condition (C1'): the measure is zero iff the state is incoherent.
Page 3, paragraph “Relative entropy of coherence,” explicitly says that the
relative entropy of coherence fulfils (C1'). Immediately before equation
(8) it displays, for diagonal delta,

    D(rho||delta) = S(rho_diag) - S(rho) + D(rho_diag||delta).

Equation (8) is C_rel.ent.(rho) = S(rho_diag) - S(rho). Thus setting
delta = rho_diag gives D(rho||rho_diag) = S(rho_diag) - S(rho).
These are interior readings of v3, not an attribution of equation (7).
Use one logarithm base consistently; conversion to nats scales both sides
by the same positive constant and preserves the equality criterion.

## Coherent-copy correlation

The standard construction R = V rho V*, V|i> = |i,i>, has both actual
marginals Delta(rho) and S(R) = S(rho). The entry, partial-trace and
isometric-invariance derivations are given in
`D5/L/Quantum/watrous2018entropicidentities`, using Watrous equations
(1.120)–(1.121), (2.34), (5.91) and Proposition 5.19. Consequently

    I(S:R) = 2 S(Delta(rho)) - S(rho)
           = S(Delta(rho)) + D(rho||Delta(rho)).

This proves the correspondence for `coherent_copy_correlation_tax` by direct
substitution. It is not a claim that the paper names a “correlation tax”
theorem. The joint state retains rho's coherences, so its entropy is S(rho).

For singular rho, positivity implies |rho_ij|^2 <= rho_ii rho_jj.
Thus a zero diagonal entry forces its row and column to vanish, and
supp(rho) is contained in supp(Delta(rho)). The finite relative-entropy
formula therefore agrees with the repository's zero-log convention on the
inputs used here; this does not identify that totalized definition with
infinite-valued relative entropy on arbitrary unsupported pairs.

## Spectral readout, including unnormalized inputs and repeated eigenvalues

Let x_j >= 0, A = U diag(x) U*, and Delta(A) its diagonal part. If
t = sum_j x_j = 0, every x_j is zero, so A = 0 and both entropies vanish.
If t > 0, rho = A/t is a density matrix. The verified (C1') and equation
(8) imply

    S(Delta(rho)) = S(rho) iff rho is diagonal.

Write p_i = A_ii. The spectral entropy formula and the scalar scaling
identity, valid also at zero, give

    S(A/t) = H(x)/t + ln t,
    S(Delta(A/t)) = H(p)/t + ln t.

Cancel ln t and multiply by t. Hence H(p) = H(x) iff A is diagonal,
which is `spectral_readout_entropy_eq_iff_isDiag` on its entire nonnegative,
unnormalized domain. The empty index type, also allowed by Lean, is the
zero-sum case. Neither positive definiteness nor distinct eigenvalues is used.

The Lean proof uses strict Jensen equality for f(s) = s ln s. With
M_ij = |U_ij|^2 it gives M_ij != 0 implies x_j = p_i. This means that a
row can mix equal eigenvalues. It does not force M to be a permutation
matrix. Instead U diag(x) = diag(p) U; multiplying by U* proves diagonality.
For example, x constant permits every unitary U, including a Hadamard
matrix. This is the precise equality condition used in the formal proof.

## What this note does and does not attest

Attested by this repository's own retrieval: the v3 PDF, pages 2–3,
condition (C1'), the paragraph explicitly applying it to relative entropy
of coherence, the decomposition before equation (8), and equation (8).
The coherent-copy substitution, support check and unnormalized scaling
argument above were checked here against the repository's actual domains.

Not attested here: the original references [22]–[29] cited by the paper,
their interior proofs, or a priority claim for these consequences. Those
underlying historical attributions remain `ASSUMED-UNVERIFIED` here.
The paper's explicit statement that its measure fulfils (C1') is a verified
reading of this paper, not a claim to have independently retrieved every
source used in its proof.

## Entropy gain and the purified Gibbs bath

Equation (8), arXiv v3 p. 3, identifies the relative entropy of coherence
with S(Δρ) − S(ρ) for the chosen coordinate basis. For a qutrit density
with Born weights aᵢ = ρᵢᵢ, the diagonal entropy is H(a). The support
argument above applies even at singular inputs and zero Born weights.

In the repository's four-level purified Gibbs preparation,
`gibbs_phase_budgets` identifies that entropy difference with both
I(S:B) and I(S:R) of the evolved state. The separate rectangular
record embedding carries the coherent copy into SBR and gives
I(S:BR) = 2H(a) − S(ρ). These identifications use the actual partial
traces of the Gibbs model.
[Quantifying Coherence, p. 3, Eq. (8)](https://arxiv.org/pdf/1311.0275v3#page=3)

## Determining a channel entropy gain from exact linear records

For a finite unital completely positive map preserving the chosen
faithful traces, the entropy gain is constant on every fibre of a
linear record exactly when the hidden traceless Hermitian directions
lie in the largest input ideal contained in the multiplicative domain.
The quadratic coefficient at the tracial identity detects directions
outside the multiplicative domain. For a direction H within that
domain, the mixed quartic coefficient on the state plane with
background X is at least one sixth of the Hilbert–Schmidt defect of
HX. Testing all backgrounds forces the central summands supporting H
to lie entirely in the multiplicative domain.

In a full matrix algebra with a nonhomomorphic channel this requires
informational completeness. For local postprocessing on a Choi
operator, the same obstruction holds within either the trace-preserving
slice or the slice with both marginals fixed. The worst separation
orders for the entropy gain at the tracial centre are four for the
trace-preserving slice and three with both marginals fixed. Both
orders are attained by qubit dephasing. On restricted state planes
the first activation order can be arbitrarily high. If k is the first
power for which HX^k leaves the multiplicative domain and k is at least
two, the leading quadratic-in-H coefficient is the defect of HX^k
divided by 2k+1, at background degree 2k.
[Proof, exact matrix checks and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1775)

The measurement-fibre geometry uses the operator-system annihilator.
Coherence validation measures the off-diagonal part and determines
coherence measures that depend on it alone. Equation (8) defines an
entropy gain that can also vary with the populations. In incomplete
tomography, the Tikhonov objective selects the state closest to a
chosen prior among likelihood maximizers in the vanishing-regularization
limit. Exact determination of entropy gain on a fibre asks whether all
compatible states have the same value before any such selection.
[Annihilator criterion](https://arxiv.org/abs/1109.5478)
[Coherence validation](https://arxiv.org/html/1708.05597)
[Regularized tomography](https://arxiv.org/abs/2612.06411)

For a unital qubit channel with Bloch matrix A, two copies
suffice to measure the input and output squared Bloch radii
through a three-outcome POVM. This alphabet is exact when
AᵀA is nonscalar. A binary statistic on any fixed finite
number of copies has polynomial probability. Along a generic
Bloch ray the ratio of the two entropy derivatives diverges
logarithmically at the pure-state endpoint. A polynomial
binary statistic that determined the gain would instead
force this ratio to be rational. For scalar AᵀA the exact
minimum is two outcomes for a strict contraction and one
for an isometry. A single copy requires four outcomes for
every nonzero gain.
[Proof and POVM construction](https://github.com/the-omega-institute/trureturing-requests/issues/1775#issuecomment-7488524130)
[Collective measurement of state polynomials](https://arxiv.org/abs/quant-ph/0401067)
