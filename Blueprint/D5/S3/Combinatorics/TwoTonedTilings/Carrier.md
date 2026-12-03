# Two-toned boards

## Abstract

Two-toned tilings with a prescribed terminal white suffix.

**Definition 1.1 (Two-toned tilings).**

Lean statement: `D5/S3/Combinatorics/TwoTonedTilings/Carrier.Tiling`

*Formalization.* `D5/S3/Combinatorics/TwoTonedTilings/Carrier.Tiling` (`✓ std3`).

*Citation.* Robert Davis and Gregory L. Simay (2020). *Further Combinatorics and Applications of Two-Toned Tilings (arXiv v1)*. URL: <https://arxiv.org/abs/2001.11089v1>.

*Commentary.*

For natural s, r and m, the board has m+r+s cells. Exactly r tiles are red squares and the last s tiles are white. A white tile is encoded by its length minus one. The terminal condition is on tiles, so a terminal white tile may occupy multiple cells.

**Definition 1.2 (Tiling count).**

Lean statement: `D5/S3/Combinatorics/TwoTonedTilings/Carrier.a`

*Formalization.* `D5/S3/Combinatorics/TwoTonedTilings/Carrier.a` (`✓ std3`).

*Citation.* Robert Davis and Gregory L. Simay (2020). *Further Combinatorics and Applications of Two-Toned Tilings (arXiv v1)*. URL: <https://arxiv.org/abs/2001.11089v1>.

*Commentary.*

The count a(s,r,m) is the cardinality of this finite type. A board of b cells has at most b tiles, and each white tile has excess length strictly below b. The tile count and the bounded ordered list therefore encode the board in a finite type.

## References

- Truth anchor: `D5/S3/Combinatorics/TwoTonedTilings/Carrier.Tiling`
- Truth anchor: `D5/S3/Combinatorics/TwoTonedTilings/Carrier.a`
