# Exact Cayley valuation and trace-square coordinates

## Abstract

Exact Cayley valuation and trace-square coordinates

**Theorem 1.1 (The normalized p-fold step adds exactly one p-power digit).**

Lean statement: `D5/S3/Arith/CyclotomicFields/CayleyGapSpectrum.normalized_p_step`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/CayleyGapSpectrum.normalized_p_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The odd binomial coordinate is p times the input, times a factor congruent to one modulo p. The even coordinate is also congruent to one modulo p. The theorem uses the normalized modular relation and cancels its unit denominator, with the stated restriction at p equal to three.

**Theorem 1.2 (The second normalized Cayley chart preserves divisibility of differences).**

Lean statement: `D5/S3/Arith/CyclotomicFields/CayleyGapSpectrum.secondCayley_normalized_dvd`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/CayleyGapSpectrum.secondCayley_normalized_dvd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The matched modular coordinates have the same difference divisibility at every p-power precision. The cross product factors as the original difference times a unit, so no square-root choice is used.

**Theorem 1.3 (The normalized doubled trace is an exact square readout).**

Lean statement: `D5/S3/Arith/CyclotomicFields/CayleyGapSpectrum.doubled_trace_square`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/CayleyGapSpectrum.doubled_trace_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The doubled trace is congruent to four times the Cayley coefficient times the square of the second normalized coordinate. The orbit permutation, gap multiplicities, and paired ideal-class construction are separate arithmetic steps.

**Theorem 1.4 (The square unit class still has the valuation step at p equal to three).**

Lean statement: `D5/S3/Arith/CyclotomicFields/CayleyGapSpectrum.three_square_side_step`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/CayleyGapSpectrum.three_square_side_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At valuation one, the square unit class makes the remaining odd factor coprime to three. The nonsquare example with coefficient negative three has zero odd part at input one, so the broader statement would be false.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/CayleyGapSpectrum.doubled_trace_square`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/CayleyGapSpectrum.normalized_p_step`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/CayleyGapSpectrum.secondCayley_normalized_dvd`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/CayleyGapSpectrum.three_square_side_step`
