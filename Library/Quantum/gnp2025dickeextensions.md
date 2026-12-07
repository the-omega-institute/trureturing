---
bibkey: gnp2025dickeextensions
authors: Aabhas Gulati, Ion Nechita and Sang-Jun Park
year: 2025
title: Positive maps and extendibility hierarchies from copositive matrices
doi: 10.48550/arXiv.2509.15201
claim: arXiv:2509.15201v4 Question 8.20 asks whether the fully PPT Bose symmetric complete graph and star extension cones agree for mixtures of Dicke states. Question 8.21 asks whether the inclusion from Parrilo SOS level r to level r+1 is strict in each dimension at least five and for every r at least one.
strata_touched:
  - D5/S3/Quantum/Entanglement/SymmetricExtensions/DickeExtension
  - D5/S3/QuadraticForms/HornOrbitLevels
license: citation-only
triage: anchor
---

# Positive maps and extendibility hierarchies from copositive matrices

## Verified locator

DOI: https://doi.org/10.48550/arXiv.2509.15201.

The versioned source is [arXiv:2509.15201v4, Question 8.20](https://arxiv.org/html/2509.15201v4#S8.Thmtheorem20).
Its literal question reads:

> For mixtures of Dicke states, are the following two sets equivalent?

$$
\mathsf{PPTBExt}_{n}^{(\mathcal K_r)}
=
\mathsf{PPTBExt}_{n}^{(r-1)},\qquad r\ge 2.
$$

The operator coordinates are the nonnegative coefficients of the orthonormal
two-particle Dicke vectors. The star uses one root and r-1 interchangeable
leaves; the complete graph uses all r registers symmetrically. Marginals are
unnormalized partial traces and PPT means positivity under every register cut.
The formal statement retains the whole nonnegative cone, including zero.

In [Question 8.21, p. 48 of arXiv:2509.15201v4](https://arxiv.org/pdf/2509.15201v4#page=48),
the authors ask whether each inclusion of the full real Parrilo SOS cones
is strict for every dimension at least five and every level at least one.

The current journal identifier is DOI 10.1007/s00023-026-01763-3. Its
subscription preview supplied no acquired question-body text. The journal
question wording remains unverified. The versioned arXiv question does not
establish current-source resolution, priority or absence of a published solution.

The defining source passages are Section 2's Dicke cone, Definition 8.1's
root-times-symmetric-leaves extension and Section 8.2's globally Bose symmetric
complete-graph extension. The sentence preceding Question 8.20 explicitly leaves
this equality unknown. The exact target excludes the broader comparison for
arbitrary Bose marginals and Question 8.7.

The supplied bounded source evidence for the [preregistered event](https://github.com/the-omega-institute/trureturing/issues/26251#issuecomment-6617097653)
comprises the original-PDF readings of arXiv:2309.16655v2, arXiv:2001.04440v1 and
arXiv:1706.09423v2, a nine-record INSPIRE citation screen, and HAL, author and
accepted-source checks. No full resolution of this exact event was found in
that checked scope. The inspected Section 6 passage of
[Britz-Laurent, arXiv:2512.06551v2](https://arxiv.org/html/2512.06551v2)
cites the Dicke question while discussing a broader Bose comparison; this is
not independent proof that the Dicke subcase remains open.
[arXiv:2602.15800v2, Section 5.2](https://arxiv.org/html/2602.15800v2#S5.SS2),
including Lemma 5.8 and Theorem 5.9, starts from full global Bose extensions.
Its full-projector premise does not supply the star-to-complete implication.
These are bounded negative findings, not an exhaustive novelty or priority
certificate. The journal question-body characters acquired from the subscription
preview are zero; no journal question or journal solution status is asserted.

The repository's application is described in the
[canonical Blueprint](../../Blueprint/D5/S3/Quantum/Entanglement/SymmetricExtensions/DickeExtension.md)
and the [versioned question dossier](../../Problems/gnp-2025-v4-question-8-20-dicke-extensions.md).
The marginal-to-global Bose support mechanism is prior work of Kiara Hansenne,
Zhen-Peng Xu, Tristan Kraft and Otfried Guehne, *Quantum Networks and
Symmetries*, [arXiv:2108.02732v1](https://arxiv.org/pdf/2108.02732v1),
main page 4 and Appendix D, Lemma 8 on page 12. Their main-text discussion also
states that a generating family of pair flips suffices. The formal implementation
reuses the repository's zero-weight support-face, tensor trace-duality and
permutation machinery to obtain the arbitrary-Bose pointwise extension comparison.
It does not claim a new discovery of support propagation or certify priority.

The supplied *Dicke/Bose extension applications v2* note has the byline
**Haobo Ma, Wenlin Zhang**, in that order, and is licensed CC BY 4.0. It supplies
fallible scientific arguments for the five-unit extension package, rather than
formal acceptance. GNP own the complete-graph SOS characterization (Theorem 8.16)
and occupation twirl (Corollary 8.18); Gulati-Nechita-Pellegrini Lemma 5.8 also
supplies a multipartite twirl. Li-Huang-Ruan-Zeng's qubit leaf existence result
may change the witness and is distinct from equality for each individual E.
The Dicke extension package covers neither GNP Question 8.7 nor Question 8.21.
The latter is the subject of the separate Horn orbit formalization in
`D5/S3/QuadraticForms/HornOrbitLevels`. The package also leaves the dual sum
and unrestricted exact witness lifting open. No normalized optimum-zero claim follows.
