# Angular slices for the fixed-reference cutoff

## Abstract

Angular slices for the fixed-reference cutoff

**Theorem 1.1 (A threshold average for an actual angular slice).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/AngularSlice.actual_cutoff_slice_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/AngularSlice.actual_cutoff_slice_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At depth z, let E be the normalized angle-independent excess and let c and g be the normalized mixed coefficient and separation. Write U=√(g²+4t⁴d²c²), κ=2c²/(U+g), and W=4|c|/U.

The angular slice volume divided by td is W times the length of the set of u in [0,1] satisfying E−t²κ(1−u²)<b, up to an error bounded by W times 2d²t²(b−E)₊/(U+g). At c=0 the two angular gates coincide.

**Theorem 1.2 (Paired angular slice comparison).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/AngularSlice.actual_cutoff_slice_secant`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/AngularSlice.actual_cutoff_slice_secant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix one attaining reference and one feasible depth sample. The two real cutoffs use the same shifted angular thresholds. The positive-margin correction has the form W(√(1−α max(m,0))−1), where m is the margin relative to the shared energy and α=2d²t²/(U+g).

Under the margin and positivity bounds, the difference of normalized angular widths differs from the weighted sublevel increment by at most Wα|b₂−b₁|. The bound includes the zero-mixed slice and cutoffs on opposite sides of zero margin.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/AngularSlice.actual_cutoff_slice_secant`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/AngularSlice.actual_cutoff_slice_threshold`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchDisagreementCoefficient](../../ContactBranchDisagreementCoefficient.md)
