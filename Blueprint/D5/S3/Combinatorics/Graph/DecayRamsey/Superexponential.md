# Superexponential Decay-Ramsey sequences

## Abstract

A fixed positive summable superexponential sequence admits arbitrarily large triangle-free bounded edge colorings.

**Definition 1.1 (The question after Proposition 1.5).**

Lean statement: `D5/S3/Combinatorics/Graph/DecayRamsey/Superexponential.claim`

*Formalization.* `D5/S3/Combinatorics/Graph/DecayRamsey/Superexponential.claim` (`✓ std3`).

*Citation.* Francesco Di Braccio; Simon Griffiths; Pedram Noohi; Leo Versteegen (2026). *Decay-Ramsey Sequences*. DOI: [10.48550/arXiv.2610.20577](https://doi.org/10.48550/arXiv.2610.20577). URL: <https://arxiv.org/abs/2610.20577v1>.

*Commentary.*

Section 1, printed page 3, asks whether there exists a sequence with superexponential decay that fails to force a monochromatic triangle.

There exists one real sequence indexed by the naturals. Every term is strictly positive, the sequence is non-increasing, and its finite sum exceeds one. Some positive real δ and integer I at least two bound every term at source index i + 1 at least I by (i + 1) raised to the exponent −δ(i + 1).

For every natural N₀ there exists an order n at least the maximum of N₀ and two, and a complete-graph edge labeling on Fin n by the naturals. Every label graph is triangle-free and has at most the corresponding sequence term times n choose two edges. Lean index and label i both represent source index and label i + 1.

**Theorem 1.2 (A superexponential sequence with arbitrarily large counterexamples).**

Lean statement: `D5/S3/Combinatorics/Graph/DecayRamsey/Superexponential.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DecayRamsey/Superexponential.result` (`✓ std3`). ∎

*Resolves.* `Problems/di-braccio-et-al-2026-decay-ramsey-superexponential` (proved) by `D5/S3/Combinatorics/Graph/DecayRamsey/Superexponential.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"di-braccio-et-al-2026-decay-ramsey-superexponential","declaration_gid":"D5/S3/Combinatorics/Graph/DecayRamsey/Superexponential.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Francesco Di Braccio; Simon Griffiths; Pedram Noohi; Leo Versteegen (2026). *Decay-Ramsey Sequences*. DOI: [10.48550/arXiv.2610.20577](https://doi.org/10.48550/arXiv.2610.20577). URL: <https://arxiv.org/abs/2610.20577v1>.

*Commentary.*

Choose dyadically growing palette sizes above the threshold for the logarithmic Ramsey lower bound with ε equal to 1/24. A palette of size r supports a triangle-free coloring on r to the power r/4 vertices.

An edge uses the color of its first differing coordinate. A monochromatic triangle would project to a monochromatic triangle in that factor. If a palette has P prefixes, its edges lie in P complete fibres of equal size N/P, where N is the product order. Their combined fraction of the edges is (N − P) divided by P(N − 1), at most 1/P.

The sequence assigns 1/P throughout that palette. This value depends only on the palette in the infinite sequence. Edges in every finite product use only its own palettes. The first palette has mass at least four, and the decay bound with δ equal to 1/32 gives a summable tail.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/DecayRamsey/Superexponential.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/DecayRamsey/Superexponential.result`
- Dependency: [D5/S3/Combinatorics/Graph/DecayRamsey/FirstDifferenceColoring](FirstDifferenceColoring.md)
- Dependency: [D5/S3/Combinatorics/Graph/DecayRamsey/Supplier/LogCoefficients](Supplier/LogCoefficients.md)
