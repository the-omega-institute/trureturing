# Two-block obstruction for fixed-source spanning

## Abstract

The four possible two-block quotient types rule out fixed-source spanning from order ten.

**Theorem 1.1 (Fixed-source spanning is impossible from order ten).**

$$10 \le n \longrightarrow \neg \operatorname{HasSpanningFamily}\left(G\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/TwoBlockObstruction.not_hasSpanningFamily_of_ten_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shao Yuan Lin; Laura Pierson (2025). *Distinguishability and linear independence for H-chromatic symmetric functions*. DOI: [10.48550/arXiv.2511.08665](https://doi.org/10.48550/arXiv.2511.08665). URL: <https://arxiv.org/abs/2511.08665v1>.

*Commentary.*

An isolated vertex gives a common first power-sum factor. For a source without isolates, each two-block fiber quotient has no isolates.

Each quotient has an edge between the blocks and zero, one, or two loops, or it has a loop on each block and no edge between them. For each quotient type the number of injective homomorphisms into a target multiplies one fixed vector of source partition counts.

Project onto the five partitions with parts i and n minus i for i from one to five. They are distinct when n is at least ten. The projected target rows lie in the span of four vectors, whereas the full coordinate space projects onto all five coordinates.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/TwoBlockObstruction.not_hasSpanningFamily_of_ten_le`
- Dependency: [D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource](../LinPiersonFixedSource.md)
