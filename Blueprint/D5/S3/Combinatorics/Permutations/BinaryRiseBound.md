# Rising Boolean Edges of a Permutation

## Abstract

The sharp number of rising Boolean edges of a permutation is a sum over complete cycles and maximal selected runs.

**Definition 1.1 (Rising edge).**

Lean statement: `D5/S3/Combinatorics/Permutations/BinaryRiseBound.Rising`

*Formalization.* `D5/S3/Combinatorics/Permutations/BinaryRiseBound.Rising` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The label at the origin is false and the label at its successor is true.

**Definition 1.2 (Successful origins).**

Lean statement: `D5/S3/Combinatorics/Permutations/BinaryRiseBound.successes`

*Formalization.* `D5/S3/Combinatorics/Permutations/BinaryRiseBound.successes` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Keep precisely the selected origins whose directed edges rise.

**Theorem 1.3 (Exact Boolean realization).**

Lean statement: `D5/S3/Combinatorics/Permutations/BinaryRiseBound.feasible_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/BinaryRiseBound.feasible_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A set is the exact set of successes for some Boolean labeling if and only if it lies in the selection and is disjoint from its image under the permutation.

A common element would require both labels at one point. For a disjoint set and image, give the prescribed origins label false and every other point label true.

**Definition 1.4 (First exit time).**

Lean statement: `D5/S3/Combinatorics/Permutations/BinaryRiseBound.firstExit`

*Formalization.* `D5/S3/Combinatorics/Permutations/BinaryRiseBound.firstExit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The first iterate outside the selection gives the exit time. The definition assigns zero if there is no exit.

**Definition 1.5 (Open run starts).**

Lean statement: `D5/S3/Combinatorics/Permutations/BinaryRiseBound.starts`

*Formalization.* `D5/S3/Combinatorics/Permutations/BinaryRiseBound.starts` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A run starts at a selected point whose predecessor is unselected. On a finite carrier the run exits, since continuing around its orbit reaches that unselected predecessor.

**Definition 1.6 (Open run).**

Lean statement: `D5/S3/Combinatorics/Permutations/BinaryRiseBound.run`

*Formalization.* `D5/S3/Combinatorics/Permutations/BinaryRiseBound.run` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The run consists of forward iterates of its start strictly before the first exit. Its length counts selected points.

**Definition 1.7 (Complete selected cycles).**

Lean statement: `D5/S3/Combinatorics/Permutations/BinaryRiseBound.fullCycles`

*Formalization.* `D5/S3/Combinatorics/Permutations/BinaryRiseBound.fullCycles` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The complete cycles are the nontrivial cycle factors whose entire supports lie in the selection.

**Definition 1.8 (Sum over cycles and runs).**

Lean statement: `D5/S3/Combinatorics/Permutations/BinaryRiseBound.capacity`

*Formalization.* `D5/S3/Combinatorics/Permutations/BinaryRiseBound.capacity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each complete cycle contributes the floor of half its length. Each open run contributes the ceiling of half its length.

**Theorem 1.9 (Sharp count).**

Lean statement: `D5/S3/Combinatorics/Permutations/BinaryRiseBound.sharp_successes`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutations/BinaryRiseBound.sharp_successes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a finite carrier the sum over cycles and runs bounds every Boolean labeling and is attained by some Boolean labeling. Fixed points contribute zero.

In an orbit that is only partially selected, follow predecessors from each selected point until the first missing point. Its successor is the unique run start. This partitions the moved points of the selection into disjoint complete cycles and open runs. Every successor that remains selected stays in its part.

The successful origins and their successors are disjoint and have equal size. On a cycle they lie in that cycle. On a run they lie in the run together with its first unselected successor. These inclusions give the local cardinality bounds. Even positions in the numbered cycle or run attain the bound. On a cycle choose only the first twice-floor-half-length positions before selecting even positions, so the closing edge also respects independence. The resulting selections combine over the parts.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutations/BinaryRiseBound.Rising`
- Truth anchor: `D5/S3/Combinatorics/Permutations/BinaryRiseBound.capacity`
- Truth anchor: `D5/S3/Combinatorics/Permutations/BinaryRiseBound.feasible_iff`
- Truth anchor: `D5/S3/Combinatorics/Permutations/BinaryRiseBound.firstExit`
- Truth anchor: `D5/S3/Combinatorics/Permutations/BinaryRiseBound.fullCycles`
- Truth anchor: `D5/S3/Combinatorics/Permutations/BinaryRiseBound.run`
- Truth anchor: `D5/S3/Combinatorics/Permutations/BinaryRiseBound.sharp_successes`
- Truth anchor: `D5/S3/Combinatorics/Permutations/BinaryRiseBound.starts`
- Truth anchor: `D5/S3/Combinatorics/Permutations/BinaryRiseBound.successes`
