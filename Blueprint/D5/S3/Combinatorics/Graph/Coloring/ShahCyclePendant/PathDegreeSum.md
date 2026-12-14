# Degree sums under a path exclusion

## Abstract

Degree sums and complement embeddings under a short path exclusion.

**Theorem 1.1 (Degree sum bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/PathDegreeSum.sum_count_le_of_no_short_path`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/PathDegreeSum.sum_count_le_of_no_short_path` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the induced graph on a finite set S contains no ordinary path on m vertices, where m is five, six, or seven, the sum of degrees within S is at most (m − 2)|S|. A vertex of degree at most the floor of (m − 2)/2 can be deleted at that cost. If no such vertex exists, the ends of a longest path have a common index in their two neighbor index sets that close the path into a cycle. Any edge to a vertex outside the cycle would extend the longest path, so the cycle's vertex set can be removed as an isolated set.

**Theorem 1.2 (Remainder bound for seven-vertex paths).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/PathDegreeSum.sum_count_add_mod_six_le_of_no_pathSeven`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/PathDegreeSum.sum_count_add_mod_six_le_of_no_pathSeven` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Without an ordinary seven-vertex path, the degree sum plus the remainder of |S| modulo six is at most 5|S|. Deleting one vertex costs at most four from the degree sum. Removing an isolated set of six vertices preserves the remainder, and a smaller isolated set saves at least five. At |S| = 16 the bound on the degree sum is 76.

**Theorem 1.3 (Seven-vertex path in the complement).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/PathDegreeSum.blue_pathSeven_of_no_red_pathSeven`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/PathDegreeSum.blue_pathSeven_of_no_red_pathSeven` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On ten or more vertices, the absence of an ordinary seven-vertex path forces one in the complement. On ten vertices the degree-sum bounds force a six-vertex path if the complement also avoids a seven-vertex path. A chord from either end would supply a third possible endpoint on the same vertex set. The complement would then contain a seven-vertex path alternating with four outside vertices. Without such chords each end has only one neighbor in the original graph, which allows a path in the complement through both ends.

**Theorem 1.4 (Complement octagon through a specified vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/PathDegreeSum.blue_octagon_through_of_no_red_pathSeven`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/PathDegreeSum.blue_octagon_through_of_no_red_pathSeven` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose S has at least sixteen vertices, its induced graph contains no ordinary seven-vertex path, and a vertex x in S has at least eight neighbors in the complement within S. The complement then has an octagon in S beginning at x. If x has at most five original neighbors, its complement neighborhood contains a seven-vertex path. Otherwise the crossing bounds force a complement path with both ends in that neighborhood. Either path closes at x.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/PathDegreeSum.blue_octagon_through_of_no_red_pathSeven`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/PathDegreeSum.blue_pathSeven_of_no_red_pathSeven`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/PathDegreeSum.sum_count_add_mod_six_le_of_no_pathSeven`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/PathDegreeSum.sum_count_le_of_no_short_path`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant](../ShahCyclePendant.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/CrossingFive](CrossingFive.md)
