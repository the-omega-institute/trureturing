# The paper, section "Tensors, prices and duality": tensors

## Abstract

The paper, section "Tensors, prices and duality": tensors

The subsection "Tensors". One theorem for every numbered statement, in the order of the paper and named by its label, and one for every step of the running text that is used later. Tensors are arrays over a field K with one finite index set for each party (Ov.Ten); tensors that are restrictions of one another (Ov.Ten.Equi) are not identified, instead a spectral point has the same value on them (def_spectral_congr). The other subsections are in Paper/Gauges.lean, Paper/Extension.lean and Paper/Prices.lean.

**Theorem 1.1 (lem_exponents).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Paper/Tensors.lem_exponents`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Paper/Tensors.lem_exponents` (`✓ std3`). ∎

*Citation.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

**Paper: Lemma lem:exponents.** "Let φ be a spectral point on I. For every nonempty P ⊆ I there is g_φ(P) ≥ 0 with φ(⟨q⟩_P) = q ^ g_φ(P) for all q ≥ 1. The function d_φ(u,v) = g_φ({u,v}), d_φ(u,u) = 0, is a pseudometric with values in [0,1], and g_φ(P) ≤ ∑ d_φ(e) over the edges of any tree on P." The function d_φ is Ov.Spec.e.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Paper/Tensors.lem_exponents`
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/Rate/Defs](../Nc/Rate/Defs.md)
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Ov/Core/Unit](../Ov/Core/Unit.md)
