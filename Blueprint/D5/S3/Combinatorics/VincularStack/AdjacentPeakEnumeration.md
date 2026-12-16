# The Schroeder Enumeration of the Adjacent Peak Stack

## Abstract

The sorting class of the stack avoiding 1-32 and 2-31 has large Schroeder cardinality.

**Theorem 1.1 (The sorting-class count).**

$$\forall n \in Nat,\; 0 < n \Rightarrow \operatorname{zhaoTableFourSortingCount}\left(n\right) = \operatorname{zhaoTableFourLargeSchroeder}\left(n - 1\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/VincularStack/AdjacentPeakEnumeration.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* William Zhao (2024). *Stack-sorting with Stacks Avoiding Vincular Patterns*. DOI: [10.1016/j.disc.2025.114834](https://doi.org/10.1016/j.disc.2025.114834). URL: <https://arxiv.org/abs/2410.17057v1>.

*Commentary.*

For every positive n, count the permutations of length n whose output from the right-greedy stack avoids classical 231. The stack avoids the two patterns 1-32 and 2-31, with the last two entries required to be adjacent. Zhao identifies the sequence in Table 4 by computation and leaves the enumeration as a conjecture. The proof below uses index n minus one with the size-one count equal to one.

The sortable inputs avoid 1324 and 2314. Inserting a new maximum can create either pattern exactly when the prefix before the insertion site contains a triple whose middle entry is the largest. The allowed insertion sites form an initial segment, and their counts give the labels of a generating tree.

Schroeder paths have the same generating tree. At a path of size n minus one, removing diagonal steps leaves a Dyck word. For a Dyck word of semilength k, choose which 2k positions in the full sequence of n minus one plus k steps belong to that word. Summing over k gives the stated count.

## References

- Truth anchor: `D5/S3/Combinatorics/VincularStack/AdjacentPeakEnumeration.result`
- Dependency: [D5/S3/Combinatorics/VincularStack/AdjacentPeakMachine](AdjacentPeakMachine.md)
- Dependency: [D5/S3/Combinatorics/VincularStack/SchroderPathEnumeration](SchroderPathEnumeration.md)
- Dependency: [D5/S3/Combinatorics/VincularStack/VincularStackCatalan](VincularStackCatalan.md)
