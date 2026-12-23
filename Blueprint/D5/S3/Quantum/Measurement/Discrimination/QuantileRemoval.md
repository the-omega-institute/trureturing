# Constructive quantile windows for finite reliability comparison

## Abstract

Constructive quantile windows for finite reliability comparison

**Theorem 1.1 (Call domination supplies a sorted removal window).**

Lean statement: `D5/S3/Quantum/Measurement/Discrimination/QuantileRemoval.choose_sorted_window`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Discrimination/QuantileRemoval.choose_sorted_window` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The clipped cumulative source masses are the literal extracted weights. They are nonnegative, leave a nonnegative residual, and have the requested total. A crossing threshold at the top window makes its moment equal to the source call plus mass times threshold; the comparison against the requested atom then brackets the moment unless the bottom already overshoots. Continuity and the intermediate value theorem select the window. A separate interpolation result applies on an interval with no interior cutpoints and moments that bracket the target. This supplies the selection step rather than assuming a successful removal. Full iterative Lean composition and the Walsh readout consumer are separate.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Discrimination/QuantileRemoval.choose_sorted_window`
