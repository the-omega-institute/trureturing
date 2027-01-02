---
bibkey: juzhao2026hmec
authors: Xin-Xiang Ju and Yang Zhao
year: 2026
title: The Holographic Multi-Entropy Cone
doi: 10.1007/JHEP09(2026)253
url: https://arxiv.org/abs/2606.15173v2
claim: "The holographic multi-entropy cone has a finite graph model, and deterministic multicontraction maps give sufficient certificates for its inequalities."
strata_touched:
  - D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Complete
license: citation-only
triage: anchor
---

# The Holographic Multi-Entropy Cone

## Locator

JHEP 09 (2026) 253,
[DOI](https://doi.org/10.1007/JHEP09(2026)253),
[arXiv:2606.15173v2](https://arxiv.org/abs/2606.15173v2).
Sections 2.2–2.4 describe finite graph models and polyhedrality.
Definition 2.2 specifies deterministic multicontraction maps with
weighted discrete distances. Theorem 2.3 proves their soundness.
Section 3 classifies the three- and four-color cones; the color count
includes the purifier. These classifications are not reproduced here.

## Formal extensions and limits

The distributional certificate is a separate repository construction:
for each output coordinate it assigns a probability distribution to
whole boundary preserving colorings of the input cube. Expected
separation distances satisfy the weighted contraction bound. This is
stronger information than unrelated pointwise probability marginals.

The formal model allows arbitrary finite nonempty, coordinate dependent
input and output color types. It therefore includes all mixed arities at
least two. Soundness has no positive weight restriction. Completeness
requires boundary preserving colorings at zero weight coordinates;
strictly positive right coefficients suffice. The same condition occurs
in the equivalence between real validity and rational certificates.

For Boolean outputs, threshold distributions and their means give an
exact collapse to the module's box valued real contraction interface.
The threshold decomposition uses `RealContractionMaps/Coarea.layer` to
express each change in truncated absolute difference as a threshold
separation weighted by the gap between successive levels.
The simplex counterexample yields a nine vertex inequality
with left value at most 15 and right value 16, despite a simplex map
defined on the entire ternary cube. For every finite nonempty nontrivial
color type, the doubled specification with two inputs of weight one and
one output of weight two has a distributional projection certificate
and no deterministic certificate.

These are finite graph theorems. They do not prove a graph to geometry
dictionary, minimality of examples, a complete facet classification or
priority over all other literature. Novelty beyond the two cited papers
remains subject to a broader literature search.
