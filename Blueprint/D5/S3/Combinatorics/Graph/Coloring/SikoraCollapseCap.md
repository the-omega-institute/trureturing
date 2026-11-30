# Coefficient bounds for the collapsed polynomial

## Abstract

Endpoint counts give sufficient caps and individual pair factors give obstructions.

**Theorem 1.1 (A sufficient cap).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/SikoraCollapseCap.exists_collapsed_coeff_at_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/SikoraCollapseCap.exists_collapsed_coeff_at_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Witold Sikora (2026). *An Alon–Tarsi Analogue Of Ohba's Theorem*. URL: <https://arxiv.org/html/2611.37757v1#S9.Thmtheorem2>.

*Commentary.*

A nonzero collapsed coefficient exists if each coordinate cap dominates the number of parts minus one plus the sum of floor((mᵢ − 1)(mⱼ − 1)/2) over the other parts j.

**Theorem 1.2 (A pair-factor obstruction).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/SikoraCollapseCap.no_coeff_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/SikoraCollapseCap.no_coeff_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Witold Sikora (2026). *An Alon–Tarsi Analogue Of Ohba's Theorem*. URL: <https://arxiv.org/html/2611.37757v1#S9.Thmtheorem2>.

*Commentary.*

If the exponent of any pair factor is greater than twice a uniform cap, no collapsed coefficient under that cap is nonzero.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/SikoraCollapseCap.exists_collapsed_coeff_at_cap`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/SikoraCollapseCap.no_coeff_le`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/SikoraCollapseTransfer](SikoraCollapseTransfer.md)
