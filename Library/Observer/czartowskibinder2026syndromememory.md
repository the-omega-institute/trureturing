---
bibkey: czartowskibinder2026syndromememory
authors: Jakub Czartowski; Felix C. Binder
year: 2026
title: "Energetic Costs of Subspace Quantum Error Correction"
doi: 10.48550/arXiv.2609.03825
url: https://arxiv.org/abs/2609.03825v2
claim: "The work budget for repeated correction depends on how syndrome information is retained. The conclusion defers the distinction between full histories, compressed records, and decoder states."
strata_touched: []
license: citation-only
triage: anchor
---

# Retained decoder states and discarded syndrome records

Czartowski and Binder separate syndrome-memory costs from the physical realization of recovery. Section VII identifies the remaining question of which information future recovery requires and which information can be erased conditional on the retained decoder state. The paper cites general work on conditional erasure and pattern manipulation, and refers to a follow-up then in preparation. [Czartowski and Binder, §VII](https://arxiv.org/html/2609.03825v2#S7)

For perfect repeated stabilizer measurements with independent Pauli errors and a prescribed return to the codespace each round, the vector of products of logical character coefficients is an exact minimal state for reconstructing the residual channel conditional on each history. In the repetition code with stationary positive biases, the rational rank r of the log ratios gives order tʳ states and entropy (r/2) log₂ t + O(1). Heterogeneous independent flip rates give full syndrome-histogram rank for almost every rate vector. If a zero bias occurs, all histories that reach it share an absorbing state. [Proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1171)

At every homogeneous positive flip rate below one half, the three-bit code has exactly t+1 states and binomial retained entropy. An explicit calibrated time-varying profile gives exactly 2ᵗ states and linearly growing entropy for the same code. Under a uniform absolute half-diamond error tolerance, the homogeneous three-bit model has logarithmic state-count growth in inverse tolerance, and the constructed time-varying model needs at least a positive power. These conclusions use the clock index and noise law as external inputs and concern reconstruction of the full conditional logical channel. [Repetition-code bounds](https://github.com/the-omega-institute/trureturing-requests/issues/1171)

The entropy of discarded records conditional on the retained state is the raw history entropy minus the retained-state entropy. With the retained state physically accessible, this is the conditional erasure term for the specified lossless representation. The ideal degenerate-memory work interpretation requires the asymptotic reset assumptions of conditional erasure. The decoder quotient and the measured heat of any particular bath implementation use distinct data. [Conditional erasure](https://arxiv.org/abs/1009.1630v2) · [Prescient-state minimality](https://arxiv.org/abs/cond-mat/9907176)
