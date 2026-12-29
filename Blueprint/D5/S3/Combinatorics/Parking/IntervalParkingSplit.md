# The last-car recurrence

## Abstract

The last car gives a recurrence for successful parking under a displacement bound.

**Theorem 1.1 (Count by the last car's landing spot).**

Lean statement: `D5/S3/Combinatorics/Parking/IntervalParkingSplit.actual_last_car`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/IntervalParkingSplit.actual_last_car` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A successful word on n + 1 spaces splits at the last landing, a + 1. The two earlier runs use a and n minus a spaces. Choose which a of the n earlier arrivals come from the left run, and choose the last preference among the earlier positions within the displacement bound of the vacancy. Multiplying these choices and the two smaller counts gives the summand for a.

## References

- Truth anchor: `D5/S3/Combinatorics/Parking/IntervalParkingSplit.actual_last_car`
- Dependency: [D5/S3/Combinatorics/Parking/IntervalParkingRun](IntervalParkingRun.md)
