# Earlier candidates in a ladder

## Abstract

A local rail test selects the earlier vertices whose deletion increases the column-start count.

**Definition 1.1 (Sole survivor of a column).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/EarlierCandidates.soleSurvivor`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/EarlierCandidates.soleSurvivor` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The given row survives and its complementary row belongs to the deletion set.

**Definition 1.2 (Local rail test).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/EarlierCandidates.earlierCandidate`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/EarlierCandidates.earlierCandidate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A singleton candidate passes when both of its incident boundaries are joined before deletion. A candidate in a full column passes when at least one neighboring column has a sole survivor on the rail matched to the candidate. The matching uses nextRail at the predecessor index for the incoming boundary and at the candidate's own index for the outgoing boundary. The Möbius seam flips the row on the seam boundary.

**Definition 1.3 (Filter of earlier vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/EarlierCandidates.earlierCandidates`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/EarlierCandidates.earlierCandidates` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Filter the earlier vertex set P by the local rail test. A vertex occurs once in the resulting finset even when both neighboring columns pass the test.

**Theorem 1.4 (Exact earlier-candidate criterion).**

$$\forall (n : \mathbb{N}), [\operatorname{NeZero}\left(n\right)], \forall (t : Bool), \forall (h : 3 \le n), \forall (d : \operatorname{Finset}\left(\operatorname{Vertex}\left(n\right)\right)), \forall (w : \operatorname{Vertex}\left(n\right)), \left(\neg (w \in d)\right) \Rightarrow (\operatorname{occupancyLoss}\left(d, w\right) < \operatorname{card}\left(\operatorname{lostBoundaries}\left(t, Nat.\operatorname{le_{trans}}\left(Nat.\operatorname{le_{succ}}\left(2\right), h\right), d, w\right)\right) \Leftrightarrow \operatorname{earlierCandidate}\left(t, h, d, w\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/EarlierCandidates.earlier_candidate_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The equivalence holds for either seam, every width at least three, every prior deletion set and every surviving vertex. The width bound makes the predecessor and successor distinct so that adjacency across a specified boundary determines the matched row. The interior support criterion also applies at width two.

Deleting a sole survivor empties its column and removes every joined incident boundary. The boundary loss exceeds the occupancy loss of one precisely when both boundaries were joined. Deleting a vertex in a full column preserves occupancy. An incident boundary is lost exactly when the neighboring column has a single survivor aligned with the deleted row. In that case the remaining rows across the boundary are unmatched.

When P consists of survivors, the existence of an earlier vertex whose boundary loss exceeds its occupancy loss is equivalent to the filter being nonempty. This substitutes for the existential test in the one-start branch of the interior support criterion, where the distinguished deletion must also lose its incoming boundary.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/EarlierCandidates.earlierCandidate`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/EarlierCandidates.earlierCandidates`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/EarlierCandidates.earlier_candidate_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/EarlierCandidates.soleSurvivor`
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/InteriorSupport](InteriorSupport.md)
