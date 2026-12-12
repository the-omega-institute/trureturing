# ChordRefinement

## Abstract

Boolean chord splitting on arbitrary finite labeled row and column carriers, in independent universes. Every table and cycle is the native SupportedBooleanCycles object.

**Theorem 1.1 (The initial chord bit determines the order).**

Lean statement: `D5/S3/Combinatorics/Graph/BinaryFiberSwitches/ChordRefinement.binary_safe_chord_split`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BinaryFiberSwitches/ChordRefinement.binary_safe_chord_split` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hisayuki Hara, Akimichi Takemura (2009). *Connecting tables with zero-one entries by a subset of a Markov basis*. DOI: [10.1090/conm/516/10176](https://doi.org/10.1090/conm/516/10176). URL: <https://arxiv.org/abs/0908.4461v2>.

*Acknowledgement.* Satoshi Aoki, Akimichi Takemura (2005). *Markov chain Monte Carlo exact tests for incomplete two-way contingency tables*. DOI: [10.1080/00949650410001690079](https://doi.org/10.1080/00949650410001690079). URL: <https://doi.org/10.1080/00949650410001690079>.

*Commentary.*

For native cycles w, L and R, a cell e, a Boolean table M and a Boolean polarity p, suppose ChordCut w L R e and Alternating w M p. Then either L is alternating on M and R is alternating after flipping L, with flip R (flip L M) equal to flip w M; or R is alternating on M and L is alternating after flipping R, with flip L (flip R M) equal to flip w M. Both orders use the same polarity p. The first order applies when the initial chord bit is p; the second applies when it is its Boolean complement.

**Theorem 1.2 (Refining every allowed alternating cycle).**

Lean statement: `D5/S3/Combinatorics/Graph/BinaryFiberSwitches/ChordRefinement.cycle_refines`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BinaryFiberSwitches/ChordRefinement.cycle_refines` (`✓ std3`). ∎

*Citation.* Hisayuki Hara, Akimichi Takemura (2009). *Connecting tables with zero-one entries by a subset of a Markov basis*. DOI: [10.1090/conm/516/10176](https://doi.org/10.1090/conm/516/10176). URL: <https://arxiv.org/abs/0908.4461v2>.

*Commentary.*

For arbitrary independently universed finite U and V, an allowed-cell relation E satisfying ChordalSupport E, a native Cycle w, a table M and a Boolean polarity p, CycleAllowed E w, Alternating w M p and Supported E M imply RectangleReach E M (flip w M). ChordalSupport excludes an InducedCycle of k at least three, where InducedCycle requires E (row i) (col j) exactly when j equals i or its cyclic successor. Each constituent rectangle is supported and preserves every labeled row and column margin.

ChordCut identifies the common cell as a red edge of L and a blue edge of R. Every remaining red or blue edge retains its color from w. The two smaller cell sets intersect exactly at the chord, and deleting that chord from both sets gives exactly the original cycle cells. Each subflip therefore changes the shared chord once; the second restores it. Every other cell outside w is fixed at the composed endpoint.

Cyclic reindexing places a chord at row zero and column d, with two at most d and d less than k. The first subcycle uses rows zero through d minus one and columns d, one, through d minus one. The second uses rows and columns zero, d, through k minus one. Their lengths are d and k minus d plus one, both strictly smaller than k. Strong induction on k applies the Boolean two-order split to these explicit native cycles; k equal to two is already a rectangle.

RectangleStep E M N is native LegalStep E N M N 2. Its local target is its own endpoint N. Thus it requires two distinct rows, two distinct columns, all four cells allowed, an alternating checkerboard and the actual Boolean flip, while allowing temporary disagreements with a later endpoint. RectangleReach is the finite reflexive transitive closure with support and all individual row and column margins recorded at every step.

The cited binary-table source, Definition 3.1 and Theorem 3.1, supplies the known cap-one connectivity setting. The cited unrestricted-table precursor, Lemma 2, equation (5), and Theorem 1, supplies the chord geometry and a nonnegative-table ordering argument. Nonnegativity alone does not enforce the cap of one. The explicit Boolean two-order identity is the formulation here, with both sources acknowledged; the cycle-refinement conclusion is a consequence of the binary theorem when every df1 loop is a rectangle. The native cycle extraction, correcting step and outer distance descent remain supplied by SupportedCycleSupplier and SupportedBooleanCycles. No novelty, path-length or mixing claim is made.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/BinaryFiberSwitches/ChordRefinement.binary_safe_chord_split`
- Truth anchor: `D5/S3/Combinatorics/Graph/BinaryFiberSwitches/ChordRefinement.cycle_refines`
- Dependency: [D5/S3/Combinatorics/Transportation/SupportedBooleanCycles](../../Transportation/SupportedBooleanCycles.md)
