# Stress-labelled Ramsey variation

## Abstract

Resolved stress labels recover Ramsey variation exactly up to the shared parity mass.

**Theorem 1.1 (The two parity masses determine the variation in each bin).**

Lean statement: `D5/S3/Quantum/Measurement/Interferometry/StressLabelledRamsey.stress_labelled_ramsey`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Interferometry/StressLabelledRamsey.stress_labelled_ramsey` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Give each of finitely many bins a nonnegative even and odd mass, with combined total one. The bare Ramsey pair uses their sum as weight and their difference as magnetization. Adding its two entries cancels the visibility and leaves the bin weight. The formulas for the pair are algebraic in the real visibility parameter. With absolute visibility at most one, the entries are probabilities.

Compare two visibilities. A binary pair contributes half the absolute visibility difference times the absolute magnetization. When bin labels are discarded the magnetizations sum inside the absolute value. With the labels retained the absolute magnetizations sum, which cannot reduce variation.

The sum of absolute magnetizations equals one minus twice the sum of the smaller parity mass from each bin. Replacing each magnetization by its total bin weight gives the variation of the readout that includes the pointer parity. At distinct visibilities the labelled variation reaches the corrected value exactly when every bin has a zero even or odd mass.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Interferometry/StressLabelledRamsey.stress_labelled_ramsey`
