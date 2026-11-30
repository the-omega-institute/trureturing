# Singleton parts in the collapsed polynomial

## Abstract

Successive singleton insertions preserve a bounded nonzero coefficient.

**Theorem 1.1 (Extending a coefficient).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/SikoraCollapseSingleton.coeff_extendSizes_at_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/SikoraCollapseSingleton.coeff_extendSizes_at_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Witold Sikora (2026). *An Alon–Tarsi Analogue Of Ohba's Theorem*. URL: <https://arxiv.org/html/2611.37757v1#S9.Thmtheorem2>.

*Commentary.*

If the cap is at least the final number of parts minus one, a nonzero coefficient under that cap extends to a nonzero coefficient under the same cap after adding the singleton parts. Each new exponent is the number of parts present just before that insertion.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/SikoraCollapseSingleton.coeff_extendSizes_at_cap`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/SikoraCollapseTransfer](SikoraCollapseTransfer.md)
