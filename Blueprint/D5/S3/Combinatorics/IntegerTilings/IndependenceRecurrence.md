# Finite independence number recurrence

## Abstract

Finite independence number recurrence.

**Theorem 1.1 (Indepon univ).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/IndependenceRecurrence.indepOn_univ`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/IndependenceRecurrence.indepOn_univ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the whole of a finite vertex type, the restricted independence number equals the graph's independence number.

**Theorem 1.2 (Indepon erase).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/IndependenceRecurrence.indepOn_erase`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/IndependenceRecurrence.indepOn_erase` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The independence number on U is the greater of the number after deleting a selected vertex and one plus the number on its nonneighbors in the remaining set. The two terms correspond to independent sets omitting and containing the vertex.

## References

- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/IndependenceRecurrence.indepOn_erase`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/IndependenceRecurrence.indepOn_univ`
- Dependency: [D5/S3/Combinatorics/IntegerTilings/SignatureCompression](SignatureCompression.md)
