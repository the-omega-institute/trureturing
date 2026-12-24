# Unique parsing of hexagonal packing walks

## Abstract

Projection onto native Schröder words locates matching returns. The three tangency ports recover the original arc classes.

**Theorem 1.1 (arcTrace).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcGrammar.arcTrace`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/ArcGrammar.arcTrace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Theorem 1.2 (arcWord nonempty).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcGrammar.arcWord_nonempty`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/ArcGrammar.arcWord_nonempty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Theorem 1.3 (arcValid).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcGrammar.arcValid`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/ArcGrammar.arcValid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

This declaration is part of the checked canonical carrier and retains its exact Lean telescope.

**Definition 1.4 (ArcParseComplete).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcGrammar.ArcParseComplete`

*Formalization.* `D5/S3/Combinatorics/HexagonalCirclePacking/ArcGrammar.ArcParseComplete` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

Every valid nonempty arc word has exactly one first-return parse.

**Theorem 1.5 (arcParseComplete).**

Lean statement: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcGrammar.arcParseComplete`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/HexagonalCirclePacking/ArcGrammar.arcParseComplete` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Luc Baril, José L. Ramírez (2026). *Enumeration of paths in a hexagonal circle packing*. DOI: [10.1016/j.disc.2026.115194](https://doi.org/10.1016/j.disc.2026.115194). URL: <https://jl.baril.u-bourgogne.fr/hexagonal.pdf>.

*Commentary.*

Project the arc directions onto a native word, parse the matching returns and recover the letters from their ports.

## References

- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcGrammar.ArcParseComplete`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcGrammar.arcParseComplete`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcGrammar.arcTrace`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcGrammar.arcValid`
- Truth anchor: `D5/S3/Combinatorics/HexagonalCirclePacking/ArcGrammar.arcWord_nonempty`
- Dependency: [D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk](ArcWalk.md)
- Dependency: [D5/S3/Combinatorics/HexagonalCirclePacking/FirstReturnGrammar](FirstReturnGrammar.md)
