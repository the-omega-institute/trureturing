# Protecting consecutive links and cap tips

## Abstract

Protecting consecutive links and cap tips

**Theorem 1.1 (Fold while retaining a protected pair or triple).**

Lean statement: `D5/S3/Topology/StableCategory/TwoCentreIntervalFolds.interval_folds`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/TwoCentreIntervalFolds.interval_folds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Choose a gap endpoint, fold it to an available centre, and repeat on the smaller support. After one deletion the unique-hole condition no longer applies.

**Theorem 1.2 (Fold while retaining both tips of a missing pivot).**

Lean statement: `D5/S3/Topology/StableCategory/TwoCentreIntervalFolds.tip_folds`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/TwoCentreIntervalFolds.tip_folds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Treat the missing pivot as selected when looking for a gap outside the three positions of the cap. If the pivot is the only hole, use the distance-two fold. Each deletion fixes both tips and the retained centres.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/TwoCentreIntervalFolds.interval_folds`
- Truth anchor: `D5/S3/Topology/StableCategory/TwoCentreIntervalFolds.tip_folds`
- Dependency: [D5/S3/Topology/StableCategory/CappedCycleTwoCentres](CappedCycleTwoCentres.md)
- Dependency: [D5/S3/Topology/StableCategory/SupportedVertexFold](SupportedVertexFold.md)
- Dependency: [D5/S3/Topology/StableCategory/TwoCentreProtectedInterval](TwoCentreProtectedInterval.md)
