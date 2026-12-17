# Classification

## Abstract

For arbitrary finite row and column types U and V in independent universes and arbitrary allowed cells E, every binary fiber with fixed individual labeled margins is connected by strict supported checkerboard rectangle switches if and only if the tagged bipartite support has no induced simple cycle of length at least six.

**Theorem 1.1 (All binary fibers and long induced cycles).**

Lean statement: `D5/S3/Combinatorics/Graph/BinaryFiberSwitches/Classification.binary_fibers_connected_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BinaryFiberSwitches/Classification.binary_fibers_connected_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hisayuki Hara, Akimichi Takemura (2009). *Connecting tables with zero-one entries by a subset of a Markov basis*. DOI: [10.1090/conm/516/10176](https://doi.org/10.1090/conm/516/10176). URL: <https://arxiv.org/abs/0908.4461v2>.

*Acknowledgement.* Satoshi Aoki, Akimichi Takemura (2005). *Markov chain Monte Carlo exact tests for incomplete two-way contingency tables*. DOI: [10.1080/00949650410001690079](https://doi.org/10.1080/00949650410001690079). URL: <https://doi.org/10.1080/00949650410001690079>.

*Commentary.*

For every E : U to V to Prop, with Fintype U and Fintype V and no further hypotheses, AllFibersConnected E is equivalent to NoInducedLongCycles E. AllFibersConnected universally quantifies native Boolean tables A and B; support of both and equality of every labeled row and column true-count imply RectangleReach E A B. A rectangle step is native LegalStep E N M N 2: its two rows and two columns are distinct, all four cells are allowed, the current pattern is alternating, and N is the actual four-cell Boolean flip. The reachability relation records support and the complete individual margins at every node.

The vertex type of supportGraph E is U sum V. An edge joins inl a and inr b exactly when E a b; there are no edges inside either tagged part. Thus using the same underlying row and column type never identifies the two tags, and a permitted diagonal cell is an ordinary bipartite edge. alternatingGraph k has tagged Fin k vertices, with row i adjacent to columns i and finRotate k i. NoInducedLongCycles excludes every separately injective row and column embedding of this simple 2k-cycle for k at least three, checking adjacency on all pairs of tagged vertices. The correspondence with InducedCycle is proved in the source.

For k at least three, a standard cyclic order of alternatingGraph k is row 0, column 1, row 1, column 2, through row (k minus one), column 0, and back to row 0. Consecutive incidences alternate between the successor edge and the equal-index edge. All 2k vertices before the return are distinct: each part has distinct indices, the row and column maps are separately injective, and the two sum tags are disjoint. Conversely every bipartite simple cycle alternates between the tagged parts, has even length 2k, and can be oriented and started at a row. Number the rows in that order and give each column the index of the row immediately following it, so column i precedes row i. The preceding cyclic order follows, and the cycle edges are exactly row i to columns i and its successor. Thus the all-pairs adjacency test excludes exactly the standard induced simple cycles of length at least six, without imposing an extra indexing restriction.

Pointwise, Bool.toNat sends false to 0 and true to 1 and is a bijection onto the natural numbers equal to 0 or 1: the inverse sends such a number n to the truth value of n equal to 1. The two cases give both inverse identities, so this correspondence applies to the entire table. Supported E M is exactly vanishing outside E under this map. SupportedCycleSupplier.rowSum and colSum are the cardinalities of the corresponding Finset.univ filters for cells equal to true. Finset.card_filter expresses each count as a sum of the indicators if the cell is true then 1 else 0, which is pointwise Bool.toNat. Hence SameMargins is precisely equality of every natural row and column sum. Every prescribed natural margin fiber corresponds in both directions, including infeasible fibers. Boolean complementation on an alternating rectangle exchanges 0 and 1, giving exactly the two strict natural checkerboard switches, and off-rectangle cells are unchanged.

Sufficiency applies the native bounded_conformal_chain theorem and replaces each of its arbitrary simple alternating cycle flips by cycle_refines. Internal chord cells can temporarily disagree with B; only the macrostep endpoints are target-conformal. Both possible initial chord bits are handled, all intermediate tables stay Boolean and supported with unchanged margins, and the composed endpoint equals the native cycle flip on every cell.

Necessity uses a long induced cycle. A is its red matching indicator and B is its cycle flip, the blue matching indicator. Both are supported and have degree-one margins on the selected vertices and zero margins elsewhere. Any first rectangle must remove two red matching cells. Its other two allowed cells would force the two distinct cycle indices to be mutual cyclic successors, impossible for k at least three. The zero-step alternative is excluded because A and B differ on every red cell.

Empty carriers, empty fibers, zero margins, small carriers and equal endpoints remain quantified. Empty fibers are vacuous; equal supported endpoints admit zero steps. There is no positivity, regularity, ordering, nesting, completeness, supplied chord or supplied path hypothesis, and no mixing or path-length conclusion. The Boolean table itself enforces the cap of one; unrestricted natural tables are not substituted for the binary problem.

This is a known-theorem formalization. The cited binary-table source, Definition 3.1 and Theorem 3.1, establishes connectivity by df1 loops under arbitrary structural zeros. A degree-r loop is df1 precisely when the selected subtable has exactly two allowed cells in each selected row and column, the induced-cycle condition here. The cited unrestricted-table precursor, Lemma 2 and Theorem 1, supplies the related chord decomposition and two-element fiber obstruction. The displayed graph-language equivalence is the source-backed reformulation obtained by combining binary sufficiency with this obstruction; it is not a verbatim theorem statement in either paper or a novelty claim. The cap-one intermediate invariant is proved by the native Boolean chord split. The existing SupportedCycleSupplier extraction retains its original MIT attribution in Library/Rewriting/wang2026ktv.md; no extraction is duplicated.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/BinaryFiberSwitches/Classification.binary_fibers_connected_iff`
- Dependency: [D5/S3/Combinatorics/Graph/BinaryFiberSwitches/ChordRefinement](ChordRefinement.md)
