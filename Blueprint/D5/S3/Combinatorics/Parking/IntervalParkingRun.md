# Parking at a vacant boundary

## Abstract

A vacancy separates the two sides of the parking run.

**Theorem 1.1 (The two sides park independently).**

Lean statement: `D5/S3/Combinatorics/Parking/IntervalParkingRun.split_run`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/IntervalParkingRun.split_run` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If one space stays vacant during the run, earlier cars on either side park as if only their side were present. A car that starts to the left cannot pass the vacancy. A car that starts to the right never moves left. Filtering retains each side's original arrival order.

## References

- Truth anchor: `D5/S3/Combinatorics/Parking/IntervalParkingRun.split_run`
- Dependency: [D5/S0/Certificates/Combinatorics/UnitIntervalParkingFoata](../../../S0/Certificates/Combinatorics/UnitIntervalParkingFoata.md)
