# Complete transfer times in connected regular mixed graphs

## Abstract

Every Song-admissible set has a connected regular oriented realization of positive degree.

**Theorem 1.1 (Song’s oriented sufficiency implication).**

Lean statement: `D5/S3/Quantum/Dynamics/SongRealization/RegularMixedTransfer.orientedRealization`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/SongRealization/RegularMixedTransfer.orientedRealization` (`✓ std3`). ∎

*Citation.* Xingkun Song (2026). *Perfect state transfer on mixed graphs: complete classes and transfer times*. DOI: [10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333). URL: <https://arxiv.org/abs/2610.08333v1>.

*Commentary.*

Song’s Theorem 1.1 (iv) → (ii), phase +1 case, is the prior result proved here. Combine the rational orbit, integral coordinates and weighted selection. For each normalized class there is a unique marked destination, all transfers from the source have phase +1, and no other destinations transfer.

The source returns to its coordinate line precisely at normalized class zero. The positive such times are positive integer multiples of the chosen period, which is itself a return of phase +1. The complete normalized image is the input set.

**Theorem 1.2 (Unconditional regular mixed sufficiency).**

Lean statement: `D5/S3/Quantum/Dynamics/SongRealization/RegularMixedTransfer.songRegularOrientedTimeRealization`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/SongRealization/RegularMixedTransfer.songRegularOrientedTimeRealization` (`✓ std3`). ∎

*Resolves.* `Problems/song-2026-connected-regular-mixed-transfer` (proved) by `D5/S3/Quantum/Dynamics/SongRealization/RegularMixedTransfer.songRegularOrientedTimeRealization`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"song-2026-connected-regular-mixed-transfer","declaration_gid":"D5/S3/Quantum/Dynamics/SongRealization/RegularMixedTransfer.songRegularOrientedTimeRealization","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Xingkun Song (2026). *Perfect state transfer on mixed graphs: complete classes and transfer times*. DOI: [10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333). URL: <https://arxiv.org/abs/2610.08333v1>.

*Commentary.*

Apply the frozen song_regular_oriented_realization to orientedRealization. The witness has connected regular support of positive degree, least positive line return with phase +1, and the full prescribed set of normalized times. In Song’s convention the signed adjacency A gives Hermitian adjacency H = iA and propagator exp(tA), so the oriented witness is a mixed graph witness.

This covers every input of Question 4’s connected regular mixed branch. Theorem 1.1 (i) → (iv) supplies the necessity citation for general connected mixed graphs and hence their regular subclass.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/SongRealization/RegularMixedTransfer.orientedRealization`
- Truth anchor: `D5/S3/Quantum/Dynamics/SongRealization/RegularMixedTransfer.songRegularOrientedTimeRealization`
- Dependency: [D5/S3/Quantum/Dynamics/OrientedRegular/OrientedRegularTransfer](../OrientedRegular/OrientedRegularTransfer.md)
- Dependency: [D5/S3/Quantum/Dynamics/SongRealization/IntegralCoordinates](IntegralCoordinates.md)
- Dependency: [D5/S3/Quantum/Dynamics/SongRealization/WeightedSelection](WeightedSelection.md)
