# All fields and exact algebraic complexity

## Abstract

All fields and exact algebraic complexity

Transfer the polynomial identities and circuit bounds to all fields of each characteristic.

**Theorem 1.1 (thm_allfields_fixed).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Paper/Fields.thm_allfields_fixed`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Paper/Fields.thm_allfields_fixed` (`✓ std3`). ∎

*Citation.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

The same coefficient 1/1600² works over every field. A characteristic-dependent threshold gives the Hamiltonian-cycle inequality, and also the permanent inequality outside characteristic two. When the index is neither zero nor prime, no field has that characteristic and threshold zero suffices.

**Theorem 1.2 (thm_allfields).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Paper/Fields.thm_allfields`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Paper/Fields.thm_allfields` (`✓ std3`). ∎

*Citation.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

The Hamiltonian cycle bound holds in all characteristics, and the permanent bound holds outside characteristic two.

**Theorem 1.3 (cor_allclasses).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Paper/Fields.cor_allclasses`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Paper/Fields.cor_allclasses` (`✓ std3`). ∎

*Citation.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

Field-by-field bounds separate the exact nonuniform classes.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Paper/Fields.cor_allclasses`
- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Paper/Fields.thm_allfields`
- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Paper/Fields.thm_allfields_fixed`
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/Hc/Vnp](../Nc/Hc/Vnp.md)
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Paper/HcGrid](HcGrid.md)
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Paper/Rate](Rate.md)
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Paper/Transfer](Transfer.md)
