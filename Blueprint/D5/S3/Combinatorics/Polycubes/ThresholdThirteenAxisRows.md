# The thirteen-axis two-gain case

## Abstract

A single common anchor axis rules out the thirteen-axis four-private-axis case.

**Theorem 1.1 (Two gains at thirteen axes with one common anchor axis).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdThirteenAxisRows.thirteen_axis_four_private_axes_excluded`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdThirteenAxisRows.thirteen_axis_four_private_axes_excluded` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use a complete nonempty order of minimal natural threshold winners with at most two changes per axis. At r=3 and k=13, two covering minimal winners share one axis. Two further minimal winners have total size ten and intersect in the core and two distinct other axes. One witness has row-size parity opposite to one anchor. Every pair has carrier cost at least sixteen, including pairs that repeat a row. The bound forces each witness to have at least four axes. The sums of the anchor sizes and the witness sizes are both even, so opposite parity extends to both pairs. A size-four witness contradicts the pair-cost bound against the anchors. The two size-five witnesses are excluded by exchanges for split and same-anchor placements.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdThirteenAxisRows.thirteen_axis_four_private_axes_excluded`
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalRowFiber](IntervalRowFiber.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdComplementRows](ThresholdComplementRows.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdCoveringExchanges](ThresholdCoveringExchanges.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers](ThresholdPairCarriers.md)
