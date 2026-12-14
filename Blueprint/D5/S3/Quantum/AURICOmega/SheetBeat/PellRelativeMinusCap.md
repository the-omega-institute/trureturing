# The relative-minus cap for one Pell pinch and square

## Abstract

The frozen comoving pinch and normalized square give an exact coefficient update with a row-dependent cap.

**Theorem 1.1 (The matrix update preserves the positive chart with a row-dependent cap).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/PellRelativeMinusCap.frameDephase_normalizedSquare_relativeMinusCap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/PellRelativeMinusCap.frameDephase_normalizedSquare_relativeMinusCap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For rational retention 0 < c ≤ 1 and input cap M < 1, the hypotheses give positive plus coordinates, 0 ≤ t ≤ M and |h| ≤ M, where t = (w − z)/(w + z) and h = (a − b)/(a + b). The theorem assumes w > 0 and z ≥ 0 to control the chart denominators through the pinch. The actual normalized square is represented by the updated coefficients, and the same coefficients satisfy the positive-chart cap. For e = (1 − c)/(1 + c), the cap is ((e + M)/(1 + eM))² on Book rows 1 and 2 and M² on Book row 3. Lean indexes the rows from zero. Appendix J.5 uses the frozen transport theorem to identify the comoving row before applying this update.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/PellRelativeMinusCap.frameDephase_normalizedSquare_relativeMinusCap`
- Dependency: [D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare](Klein64NineMatrixSquare.md)
