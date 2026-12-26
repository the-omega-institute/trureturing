# One gained intersection axis

## Abstract

A covering pair excludes a tied pair with one gained axis.

**Theorem 1.1 (One gained axis excludes opposite-parity minima).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThresholdCoveringOneGain.covering_one_gain_excludes_opposite_optima`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThresholdCoveringOneGain.covering_one_gain_excludes_opposite_optima` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use one complete nonempty listing of all minimal winners of a natural-weight threshold with at most two changes per axis. Let two minimal winning anchors cover k axes with common core K. Two distinct minimal winners intersect in K and one axis outside it. They cannot have equal row-size parity opposite to both anchors and attain the global minimum k+r|K| for positive r. If both private parts are singletons, the singleton-carrier obstruction applies. If exactly one is a singleton, use the smaller-witness obstruction. Larger private parts use a crossed replacement, or a trade whose cost forces the replacement to retain the core.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThresholdCoveringOneGain.covering_one_gain_excludes_opposite_optima`
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdComplementRows](ThresholdComplementRows.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdCoveringExchanges](ThresholdCoveringExchanges.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers](ThresholdPairCarriers.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ThresholdSevenCommonAxes](ThresholdSevenCommonAxes.md)
