---
bibkey: maowangguli2026uniformcertification
authors: Liang Mao, Yifei Wang, Yingfei Gu, Chengshu Li
year: 2026
title: "Certifying Quantum States with Uniform Measurements"
doi: 10.1088/0256-307X/43/7/070601
url: https://arxiv.org/abs/2508.09259v2
claim: "Supplementary Conjecture 2 asserts that the purity condition in uniform certification can be removed."
strata_touched:
  - D5/S3/Quantum/Measurement/UniformCertification/Refutation
license: citation-only
triage: anchor
---

# Certifying Quantum States with Uniform Measurements

Liang Mao, Yifei Wang, Yingfei Gu, and Chengshu Li, *Certifying Quantum
States with Uniform Measurements*, arXiv:2508.09259v2 (25 May 2026),
Chinese Physics Letters 43, 070601 (2026).

## Verified locator

ArXiv v2, PDF p. 2, Definition 1 (uniform measurements), and PDF p. 4,
Theorem 1 (linked fidelity promises). Supplementary Materials, printed
p. 2 (PDF p. 10), Conjecture 2 (removal of the purity condition).
[DOI](https://doi.org/10.1088/0256-307X/43/7/070601) · [Source](https://arxiv.org/abs/2508.09259v2)

Definition 1, PDF p. 2, states:

> We call a quantum measurement a uniform measurement if it applies a global parallel single-qubit rotation $\bigotimes_{i=1}^n U$ before doing the computational basis measurement.

Supplementary Materials, printed p. 2 (PDF p. 10), states:

> Conjecture 2. If a state can be uniformly certified under the condition that the state is pure, the condition can be removed.

Theorem 1 uses the two fidelity promises $F>1-\epsilon$ and
$F<1-8N\sqrt\epsilon$ for $\epsilon<1/(64N^2)$, with success at least
$2/3$ in each regime. Its algorithm and sample complexity apply to the
odd open-chain graph state. Conjecture 2 states the general implication
without specifying a sample-complexity rate.

The refutation uses normalized complex pure targets, trace-one positive
semidefinite density matrices, and independent copies of a single fixed
state. For every labelled computational outcome $b$ and every common
single-qubit unitary $U$, its law is the diagonal entry of
$U^{\otimes N}\rho(U^{\otimes N})^*$. The finite protocol may select
the next $U$ using the entire preceding transcript and a classical
random seed. The general implication is false even for a fixed size
and a parameter satisfying the linked cutoffs of Theorem 1.

Antecedents include J. Chen et al., *Uniqueness of Quantum States
Compatible with Given Measurement Results*, arXiv:1212.3503v2, p. 6,
which separates pure and mixed uniqueness for a qutrit under three
embedded Pauli observables, and R. Connelly and W. Whiteley,
[Second-Order Rigidity and Prestress Stability for Tensegrity Frameworks](https://doi.org/10.1137/S0895480192229236),
which motivates the cross-distance configuration. The present
cross-distance argument uses explicit complex-plane identities.

The pinned source is [arXiv:2508.09259v2 PDF](https://arxiv.org/pdf/2508.09259v2)
with SHA-256 `04a36e3dc7e40e878443acf10fc5d4a99439c5a7870190da4c95a17b73ac2fbd`.
