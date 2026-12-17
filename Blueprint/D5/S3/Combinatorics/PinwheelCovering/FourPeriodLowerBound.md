# A Lower Bound for Pinwheel Covering with Four Periods

## Abstract

Jalan's nonschedulable four-period family and its density limit of 139/120.

**Definition 1.1 (The Agent Family).**

Lean statement: `D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound.fourPeriod`

*Formalization.* `D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound.fourPeriod` (`✓ std3`).

*Citation.* Aarav Jalan (2026). *A Sharp Density Threshold for Pinwheel Covering with Three Distinct Periods*. DOI: [10.48550/arXiv.2612.00099](https://doi.org/10.48550/arXiv.2612.00099). URL: <https://arxiv.org/abs/2612.00099v1>.

*Commentary.*

Three labelled agents have periods 2, 3, and 5 respectively. For a natural number z, add z labelled agents of common period 8z + 1. Distinct labels let agents of the same period cover different slots.

**Theorem 1.2 (An Eight-Slot Window Needs Another Agent).**

Lean statement: `D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound.eight_slot_window`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound.eight_slot_window` (`✓ std3`). ∎

*Citation.* Aarav Jalan (2026). *A Sharp Density Threshold for Pinwheel Covering with Three Distinct Periods*. DOI: [10.48550/arXiv.2612.00099](https://doi.org/10.48550/arXiv.2612.00099). URL: <https://arxiv.org/abs/2612.00099v1>.

*Commentary.*

Assign each integer slot to one of the three short agents or to an agent in an arbitrary other type. Within any given eight consecutive slots, require the specified gap for each repeated short agent. Some slot of the window then belongs to an agent in the other type, whose gaps are unrestricted. To double a window size w, find a slot that earlier agents cannot cover in each of its two halves. If both slots use the next agent of period w + 1, at least w slots lie between them. Such a block immediately after the first occurrence contains a slot that the earlier agents cannot cover and that is too close for the next agent. Starting with w = 1 removes the periods 2, 3, and 5 in order.

**Theorem 1.3 (The Obstruction Uses Only Positive Slots).**

Lean statement: `D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound.four_period_no_positive_assignment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound.four_period_no_positive_assignment` (`✓ std3`). ∎

*Citation.* Aarav Jalan (2026). *A Sharp Density Threshold for Pinwheel Covering with Three Distinct Periods*. DOI: [10.48550/arXiv.2612.00099](https://doi.org/10.48550/arXiv.2612.00099). URL: <https://arxiv.org/abs/2612.00099v1>.

*Commentary.*

An assignment on the integers leads to a contradiction as soon as it satisfies the required separations for pairs of slots at or after 1. An assignment on the positive slots alone could be extended by assigning the first short agent everywhere else. This makes the obstruction applicable to the paper's calendar.

**Theorem 1.4 (The Four-Period Instance Has No Schedule).**

Lean statement: `D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound.four_period_nonschedulable`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound.four_period_nonschedulable` (`✓ std3`). ∎

*Citation.* Aarav Jalan (2026). *A Sharp Density Threshold for Pinwheel Covering with Three Distinct Periods*. DOI: [10.48550/arXiv.2612.00099](https://doi.org/10.48550/arXiv.2612.00099). URL: <https://arxiv.org/abs/2612.00099v1>.

*Commentary.*

For every natural z, the instance has no schedule in the integer-slot model. The proof only uses slots at or after 1, as in Jalan's positive-slot calendar. Choose a slot d assigned to a long agent in the first eight positive slots. Each of the z successive eight-slot blocks after d contributes another long-agent slot. The z + 1 selected slots lie in the 8z + 1 consecutive slots from d through d + 8z. Any two differ by at most 8z, so distinct selections require distinct long agents. There are only z such agents. At z = 0 the first eight slots already give a contradiction.

**Theorem 1.5 (The Four Distinct Period Values).**

Lean statement: `D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound.four_period_values`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound.four_period_values` (`✓ std3`). ∎

*Citation.* Aarav Jalan (2026). *A Sharp Density Threshold for Pinwheel Covering with Three Distinct Periods*. DOI: [10.48550/arXiv.2612.00099](https://doi.org/10.48550/arXiv.2612.00099). URL: <https://arxiv.org/abs/2612.00099v1>.

*Commentary.*

For z > 0, the image of the period function is exactly the set {2, 3, 5, 8z + 1}. The long period is at least 9, so the instance has four distinct positive period values.

**Definition 1.6 (Density of the Instance).**

Lean statement: `D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound.fourPeriodDensity`

*Formalization.* `D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound.fourPeriodDensity` (`✓ std3`).

*Citation.* Aarav Jalan (2026). *A Sharp Density Threshold for Pinwheel Covering with Three Distinct Periods*. DOI: [10.48550/arXiv.2612.00099](https://doi.org/10.48550/arXiv.2612.00099). URL: <https://arxiv.org/abs/2612.00099v1>.

*Commentary.*

For each natural z, the density is the rational sum of reciprocals over all labelled agents in the instance.

**Theorem 1.7 (Exact Density Deficit).**

Lean statement: `D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound.four_period_density_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound.four_period_density_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aarav Jalan (2026). *A Sharp Density Threshold for Pinwheel Covering with Three Distinct Periods*. DOI: [10.48550/arXiv.2612.00099](https://doi.org/10.48550/arXiv.2612.00099). URL: <https://arxiv.org/abs/2612.00099v1>.

*Commentary.*

Sum the reciprocal period of each labelled agent. For every natural z the density 1/2 + 1/3 + 1/5 + z/(8z + 1) equals 139/120 − 1/(8(8z + 1)).

**Theorem 1.8 (The Density Limit from Below).**

Lean statement: `D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound.four_period_density_from_below`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound.four_period_density_from_below` (`✓ std3`). ∎

*Citation.* Aarav Jalan (2026). *A Sharp Density Threshold for Pinwheel Covering with Three Distinct Periods*. DOI: [10.48550/arXiv.2612.00099](https://doi.org/10.48550/arXiv.2612.00099). URL: <https://arxiv.org/abs/2612.00099v1>.

*Commentary.*

The rational density is strictly less than 139/120 for every natural z and tends to 139/120 as z tends to infinity. The reciprocal deficit is positive and its denominator tends to infinity. Positive z alone therefore supplies nonschedulable instances with four distinct periods at densities arbitrarily close to 139/120.

## References

- Truth anchor: `D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound.eight_slot_window`
- Truth anchor: `D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound.fourPeriod`
- Truth anchor: `D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound.fourPeriodDensity`
- Truth anchor: `D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound.four_period_density_from_below`
- Truth anchor: `D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound.four_period_density_gap`
- Truth anchor: `D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound.four_period_no_positive_assignment`
- Truth anchor: `D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound.four_period_nonschedulable`
- Truth anchor: `D5/S3/Combinatorics/PinwheelCovering/FourPeriodLowerBound.four_period_values`
- Dependency: [D5/S3/Combinatorics/PinwheelCovering/Folding](Folding.md)
