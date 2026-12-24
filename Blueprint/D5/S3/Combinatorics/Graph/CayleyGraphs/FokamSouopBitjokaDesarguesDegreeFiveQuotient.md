# The order-fifteen quotient obstruction

## Abstract

The common-neighbor conditions of a contracted Desargues copy are impossible in the order-fifteen quotient.

**Theorem 1.1 (No contracted copy).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesarguesDegreeFiveQuotient.no_contracted_copy`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesarguesDegreeFiveQuotient.no_contracted_copy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Rigobert Fokam Souop and Laurent Bitjoka (2026). *Degree deficiency, rigidity and a spectral obstruction for induced embeddings into abelian Cayley graphs*. DOI: [10.48550/arXiv.2611.38617](https://doi.org/10.48550/arXiv.2611.38617). URL: <https://arxiv.org/abs/2611.38617v1>.

*Commentary.*

Let T consist of four distinct signed steps a, −a, b, −b generating the cyclic group of order fifteen. Map the vertices of the two Kneser sheets to that group with at most two vertices per fiber. Assign each full fiber a distinct cross-sheet edge whose endpoints are its occupants. Different assigned edges have no cross-adjacencies. The four quotient neighbors of each full fiber are single fibers, with occupants exactly the external neighbors of its assigned endpoints. Each single fiber has at most three full neighbors. These conditions imply a contradiction.

He, Theorem 2, Section 3.1 (DOI 10.5281/zenodo.24765786), uses the same quotient and difference multiplicities. For the five-edge case with even counts, He rules out a four-cycle among the mixed-step neighbors. The proof here uses a difference of two mixed steps with odd multiplicity. For six full fibers, He uses closure under mixed steps and the proof here uses parity modulo three.

The twenty vertices require at least five full fibers. Disjoint events of twenty among the 120 permutations of the five points bound a compatible matching by six edges. For five edges, the missing left pairs form a five-cycle or a triangle with two leaves at one vertex. Checking pairs of eligible edges in these two forms gives the sheet counts. A common quotient neighbor has one occupant, so its contribution can be counted on that occupant’s sheet. For five full fibers either every pair has one common neighbor or every pair has an even count and one full fiber has count two with all four others.

For distinct quotient vertices, an odd count occurs exactly at one of the steps ±2a or ±2b. In the first five-fiber case the full fibers are therefore closed under all doubled steps, which generate the entire quotient. In the even case the four neighbors of the distinguished full fiber in the common-neighbor count come from offsets ±(a+b) and ±(a−b). The two positive offsets differ by 2b, producing an odd count.

Six full fibers leave eight single fibers and one empty fiber. Each full fiber sends four incidences to singles, so all eight singles attain their bound of three. After translating the empty fiber to zero, the three residue balance equations modulo three force both step pairs to survive reduction and the full fibers to occupy the residue classes in counts 0, 3, 3. The four steps are exactly the non-full vertices in the two nonzero residue classes. The quotient vertices 0 and 3 then have exactly one common neighbor. The involution sending a common neighbor z to 3−z has no fixed point in those classes.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesarguesDegreeFiveQuotient.no_contracted_copy`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues](FokamSouopBitjokaDesargues.md)
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesarguesDegreeFiveMatching](FokamSouopBitjokaDesarguesDegreeFiveMatching.md)
