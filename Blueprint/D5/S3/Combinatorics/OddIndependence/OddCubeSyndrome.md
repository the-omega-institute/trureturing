# The finite binary cube construction

## Abstract

Odd-independent sets from parity and syndrome in every compatible even cube.

**Theorem 1.1 (Adjacency in the binary cube).**

Lean statement: `D5/S3/Combinatorics/OddIndependence/OddCubeSyndrome.adj_iff_one_coordinate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/OddIndependence/OddCubeSyndrome.adj_iff_one_coordinate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro; Mirko Petruševski; Riste Škrekovski; Zsolt Tuza (2025). *The odd independence number of graphs, II: Finite and infinite grids and chessboard graphs*. URL: <https://arxiv.org/abs/2510.01897v1>.

*Commentary.*

Two words in (ℤ/2ℤ)ⁿ are adjacent if and only if there is a coordinate at which they differ and they agree at every other coordinate. The Hamming distance is the cardinality of the set of differing coordinates.

**Theorem 1.2 (An odd-independent set of prescribed density).**

Lean statement: `D5/S3/Combinatorics/OddIndependence/OddCubeSyndrome.exists_oddIndependent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/OddIndependence/OddCubeSyndrome.exists_oddIndependent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro; Mirko Petruševski; Riste Škrekovski; Zsolt Tuza (2025). *The odd independence number of graphs, II: Finite and infinite grids and chessboard graphs*. URL: <https://arxiv.org/abs/2510.01897v1>.

*Commentary.*

For every even natural number n and every positive natural number r with 2ʳ ≤ n, the binary n-cube has an odd-independent set B of size determined by 2^(r+1) |B| = (2ʳ − 1) 2ⁿ. Odd independence requires independence and a finite, zero or odd number of selected neighbors at every vertex outside B.

Label 2ʳ coordinates by the distinct binary r-words and give every remaining coordinate the zero label. The syndrome of a word is the sum of its coordinate labels at positions containing a one. Select the words of even parity and nonzero syndrome. Flipping a bit reverses parity and adds its label to the syndrome. An even word has no selected neighbors. For an odd word, the excluded flips are precisely the coordinates labeled by its syndrome. The selected neighbor count is 2ʳ − 1 at syndrome zero and n − 1 otherwise.

Unit words supply each pair consisting of parity one and any given syndrome. Adding the unit word with zero label supplies parity zero. The resulting surjective additive map has equally large fibers. Exactly 2ʳ − 1 of its 2^(r+1) outputs have parity zero and nonzero syndrome.

## References

- Truth anchor: `D5/S3/Combinatorics/OddIndependence/OddCubeSyndrome.adj_iff_one_coordinate`
- Truth anchor: `D5/S3/Combinatorics/OddIndependence/OddCubeSyndrome.exists_oddIndependent`
