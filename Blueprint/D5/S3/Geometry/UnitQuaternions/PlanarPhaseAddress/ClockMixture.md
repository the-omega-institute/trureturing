# Sharing a signed zero clock across two angular readings

## Abstract

Sharing a signed zero clock across two angular readings

**Theorem 1.1 (The clock law records each chosen branch).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.labelled_branch_laws`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.labelled_branch_laws` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, sharing signed zero clocks across two angular readings*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/680f13626150f9c751460cc1f34cd69f2a9c0d74/books/omega-unification/en/appendix-g-octant-path-clock-readouts.md>.

*Commentary.*

The direct and conjugate slices pair the common draw with itself and its negative. The redraw slice has the product law. The label stays recorded when the redraw happens to match either pair.

**Theorem 1.2 (Each branch uses the same first-draw law).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.labelled_first_draw`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.labelled_first_draw` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, sharing signed zero clocks across two angular readings*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/680f13626150f9c751460cc1f34cd69f2a9c0d74/books/omega-unification/en/appendix-g-octant-path-clock-readouts.md>.

*Commentary.*

The first ordinate in each labelled slice has the full signed law multiplied by the branch weight. Setting the ordinate event to the full space recovers the branch weights.

**Theorem 1.3 (The labelled clock law is normalized).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.labelled_law_normalized`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.labelled_law_normalized` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, sharing signed zero clocks across two angular readings*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/680f13626150f9c751460cc1f34cd69f2a9c0d74/books/omega-unification/en/appendix-g-octant-path-clock-readouts.md>.

*Commentary.*

When the branch weights sum to one, the joint law has total probability one.

**Theorem 1.4 (The three branches give the signed two-port contrast).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.actual_spatial_clock_contrast`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.actual_spatial_clock_contrast` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, sharing signed zero clocks across two angular readings*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/680f13626150f9c751460cc1f34cd69f2a9c0d74/books/omega-unification/en/appendix-g-octant-path-clock-readouts.md>.

*Commentary.*

A common angular reference cancels from the two-port phase product. The six-cell variation selects the real characteristic factors for direct sharing, sign reversal, and independent redraw.

**Theorem 1.5 (The detector averages rays inside the recorded cells).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.interior_reading`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.interior_reading` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, sharing signed zero clocks across two angular readings*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/680f13626150f9c751460cc1f34cd69f2a9c0d74/books/omega-unification/en/appendix-g-octant-path-clock-readouts.md>.

*Commentary.*

Each preparation gives full probability to the interiors of its recorded cells. Both ports share the trial reference and use the common clock assignment. Integrating over rays yields the finite cell reading.

**Theorem 1.6 (Prime-two jumps give the sharing ratios).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.actual_detector_jumps`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.actual_detector_jumps` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, sharing signed zero clocks across two angular readings*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/680f13626150f9c751460cc1f34cd69f2a9c0d74/books/omega-unification/en/appendix-g-octant-path-clock-readouts.md>.

*Commentary.*

The base, plus and minus traces have jumps in the ratio one to the sign-reversed weight to the direct weight. A differentiable gain multiplies each jump by its value at the shared dial setting. The base jump is nonzero under the gain and variation assumptions, so the ratios identify the weights.

**Theorem 1.7 (Six raw contrast settings).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.six_setting_contrasts`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.six_setting_contrasts` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, sharing signed zero clocks across two angular readings*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/680f13626150f9c751460cc1f34cd69f2a9c0d74/books/omega-unification/en/appendix-g-octant-path-clock-readouts.md>.

*Commentary.*

A single scale multiplies the six setting means. A preparation-independent additive offset cancels from each contrast.

**Theorem 1.8 (Six population means identify the weights).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.actual_finite_identification`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.actual_finite_identification` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, sharing signed zero clocks across two angular readings*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/680f13626150f9c751460cc1f34cd69f2a9c0d74/books/omega-unification/en/appendix-g-octant-path-clock-readouts.md>.

*Commentary.*

The movement preserves both original marginals. A nonzero gain and movement give a nonzero base contrast. Dividing by that reading gives three individual trace values, followed by two readings that isolate the sum and difference of the sharing probabilities.

**Theorem 1.9 (Errors from six estimated means stay within the stated bounds).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.actual_six_readings_robust`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.actual_six_readings_robust` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, sharing signed zero clocks across two angular readings*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/680f13626150f9c751460cc1f34cd69f2a9c0d74/books/omega-unification/en/appendix-g-octant-path-clock-readouts.md>.

*Commentary.*

If each raw mean has absolute error at most one ten-thousandth of the true baseline magnitude, the direct and sign-reversed errors are below 0.00267 and the redraw error is below 0.00175.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.actual_detector_jumps`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.actual_finite_identification`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.actual_six_readings_robust`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.actual_spatial_clock_contrast`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.interior_reading`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.labelled_branch_laws`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.labelled_first_draw`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.labelled_law_normalized`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.six_setting_contrasts`
- Dependency: [D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AreaReader](AreaReader.md)
- Dependency: [D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/CyclicViews](CyclicViews.md)
- Dependency: [D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/Harmonics](Harmonics.md)
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonClockPeriods](../../../Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonClockPeriods.md)
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/WidthOneCalibration](../../../Weil/Mertens/IntegratedExplicit/PoissonTrace/WidthOneCalibration.md)
