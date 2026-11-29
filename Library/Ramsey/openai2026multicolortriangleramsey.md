---
bibkey: openai2026multicolortriangleramsey
authors: OpenAI
year: 2026
title: "Ten Proofs, Chapter 9: Multicolor triangle Ramsey numbers"
doi: null
url: https://cdn.openai.com/pdf/ten-proofs-oai.pdf#page=234
claim: "Theorem 1.1 gives a lower bound of order (c r^(1/3) / log r)^r for the r-color triangle Ramsey number, for an absolute positive c."
strata_touched:
  - D5/S3/Combinatorics/Graph/DecayRamsey/Supplier/LogCoefficients
license: citation-only
triage: anchor
---

The lower bound in Chapter 9, Theorem 1.1 gives
$\log R_r(3)\ge (1/3-\varepsilon)r\log r$ for all sufficiently large
integers $r$, for every positive $\varepsilon$. The proof builds larger
triangle-free edge colorings by assigning palettes to blocks and using
coordinate coverings for the edges between them.

The [original Lean proof](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean)
also proves the eventual upper coefficient $1+\varepsilon$ in
`triangleRamseyNumber_log_sharp_coefficients`. The
[matching LeanPool source](https://github.com/LeanPool/lean-pool/blob/2c977d55c4bff8cde334058fee22200999d67a8b/LeanPool/MulticolorTriangleRamsey.lean)
retains this statement and its proof. The four local supplier modules retain
this proof and its preceding declarations. Remove the port when the pinned Lean
dependency closure supplies the equivalent Ramsey theorem and the APIs used by
the Decay-Ramsey consumer, and import those declarations directly.

## Verified locator

- Chapter 9, Theorem 1.1, https://cdn.openai.com/pdf/ten-proofs-oai.pdf#page=234
- Original Lean declaration at [94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean).
- Matching LeanPool source at [2c977d55c4bff8cde334058fee22200999d67a8b](https://github.com/LeanPool/lean-pool/blob/2c977d55c4bff8cde334058fee22200999d67a8b/LeanPool/MulticolorTriangleRamsey.lean#L2863-L2948).
