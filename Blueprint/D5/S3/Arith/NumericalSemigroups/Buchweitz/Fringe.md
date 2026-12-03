# Square counts for a separated fringe

## Abstract

Truncated iterated sumsets of a separated fringe have a sum-of-squares cardinality.

**Definition 1.1 (The separated fringe).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Fringe.fringe`

*Formalization.* `D5/S3/Arith/NumericalSemigroups/Buchweitz/Fringe.fringe` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The four low points are 0, a, a+1 and a+2. For each h in Fin W, the high point is (R+1−cap(h))a+(h+1)b, where h in this expression denotes its natural-number value. All these parameters are natural numbers.

**Theorem 1.2 (The zero summand).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Fringe.zero_mem_fringe`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Buchweitz/Fringe.zero_mem_fringe` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Zero belongs to the fringe for every choice of the parameters. Padding with zeros allows sums using fewer nonzero terms to occur at a prescribed order.

**Theorem 1.3 (A missing point below the cutoff).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Fringe.fringe_point_lt_cutoff_sub_one`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Buchweitz/Fringe.fringe_point_lt_cutoff_sub_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If R ≥ 2, b > 2R, a ≥ (W+1)b, and every cap is at least two, each fringe point x satisfies x+1 < (R+1)a. In particular the last natural number below the cutoff is absent.

**Theorem 1.4 (Cardinality of the fringe).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Fringe.card_fringe`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Buchweitz/Fringe.card_fringe` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same separation and lower cap bounds, assume also that twice each cap is at most R+1. The low points and the W high points are then distinct and the fringe has size 4+W.

**Theorem 1.5 (Square cardinality at every order).**

Lean statement: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Fringe.card_truncated_fringe`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Buchweitz/Fringe.card_truncated_fringe` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Set b=2R+1 and assume a ≥ (W+1)b and 2 ≤ cap(h) with 2·cap(h) ≤ R+1 for each h. For every natural n, count sums of exactly n fringe points that are strictly below (R+1)a. The count is (min(n,R)+1)² plus the sum of min(n,cap(h))² over h in Fin W.

A sum below the cutoff uses at most one high point. Separation distinguishes the residue blocks for the different high points and the block for low points alone. Within a block the successive row sizes are consecutive odd numbers, whose sum gives the corresponding square.

## References

- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Fringe.card_fringe`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Fringe.card_truncated_fringe`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Fringe.fringe`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Fringe.fringe_point_lt_cutoff_sub_one`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Buchweitz/Fringe.zero_mem_fringe`
