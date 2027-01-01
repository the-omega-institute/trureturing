---
bibkey: grimaldi2026realcontraction
authors: Guglielmo Grimaldi, Matthew Headrick, Veronika E. Hubeny and Pavel Shteyner
year: 2026
title: Real contraction maps and holographic entropy inequalities
doi: 10.48550/arXiv.2612.19239
url: https://arxiv.org/abs/2612.19239v1
claim: "Real contraction maps are sound and complete certificates for holographic entropy inequalities; rational inequalities admit rational certificates."
strata_touched:
  - D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Complete
license: citation-only
triage: anchor
---

# Real contraction maps and holographic entropy inequalities

## Locator

[arXiv:2612.19239v1](https://arxiv.org/abs/2612.19239v1),
[DOI](https://doi.org/10.48550/arXiv.2612.19239).
Theorems 2 and 3 give soundness and completeness. Corollary 1 gives
rational certificates. Sections 5 and 8 discuss threshold cuts,
realizable domains and extension to the whole Boolean cube.
Section 3 and Appendix A give integral contraction counterexamples,
including a superbalanced example. These results belong to the authors.

## Formal scope

The corresponding modules use arbitrary linearly ordered fields and
finite graphs with nonnegative capacities. Universal validity quantifies
over injective terminal maps. Zero output coefficients require an explicit
boundary compatibility condition for completeness; strict positivity
implies that condition. Entropy is a minimum only on feasible boundary data.

The finite coarea argument uses the truncation identity
`RealContractionMaps/Coarea.layer`: when neither endpoint lies strictly
between two thresholds, the change in truncated absolute difference is
the threshold gap times the separation of their threshold bits.
`RealContractionMaps/Coarea.threshold_gap` selects the predecessor level
used by both finite coarea and the Boolean threshold distributions.

The balanced distinct coordinate example has twelve boundary colors,
including a purifier, twelve left terms and eight right terms. Its
twenty coordinates are nonempty, mutually distinct and distinct up to
complement; no left term cancels a right term. The certificate and Boolean
obstruction are repository results, formalized by
`RealContractionMaps/Unit.balanced_distinct_unit_refutation`.
They do not establish minimality,
facet status or literature priority.

The finite graph formalization makes no claim about time dependent bulk
geometries and provides no type equivalence with the older tree modules.
