# Exact branching scalar minimax certificate

## Abstract

Exact native scalar certificates for an S3-to-C2 branching counterexample. The written quantum assembly and the reduction of arbitrary quantum decoders to these scalar inequalities remain separate; this module does not assert a full matrix/channel minimax theorem.

**Theorem 1.1 (Exact algebraic error).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.err_root`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.err_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The proposed error (1+sqrt(7))/6 is a root of 6e squared minus 2e minus 1.

**Theorem 1.2 (Exact error interval).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.err_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.err_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The error is strictly between 3/5 and 61/100; no floating approximations enter the proof.

**Theorem 1.3 (Two exact pivot formulas).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.pivot_expr`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.pivot_expr` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the quadratic root condition the affine pivot (10+12e)/29 equals 4e squared divided by 1+4e squared.

**Theorem 1.4 (Pivot in the probability interval).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.pivot_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.pivot_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the stated error interval the pivot belongs to the closed unit interval.

**Theorem 1.5 (Nonnegative normalized decoder columns).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.decoder_columns`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.decoder_columns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The columns (e,0,1-e) and (d,1-d,0), where d=(e+2)/9, are nonnegative and each sums to one.

**Theorem 1.6 (Exact upper PSD residual factor).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.upper_factor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.upper_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two-denominator residual in p equals its positive-coefficient squared distance to the pivot, under the exact algebraic root condition.

**Theorem 1.7 (Positive upper residual coefficient).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.coeff_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.coeff_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficient of the squared pivot residual is positive throughout the stated error interval.

**Theorem 1.8 (Uniform scalar decoder upper).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.scalar_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.scalar_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sum of the two fractions with denominators first(e,p)+e and second(e,p)+e is at most one on the closed probability interval.

**Theorem 1.9 (Upper equality at the pivot).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.scalar_upper_attained`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.scalar_upper_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At the pivot the scalar upper sum is exactly one.

**Theorem 1.10 (Exact lower residual factor).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.lower_factor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.lower_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The squared lower-ratio residual equals ((e-1) squared+4) times the squared pivot deviation.

**Theorem 1.11 (Universal scalar ratio maximum).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.lowerRatio_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.lowerRatio_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ratio (p+2sqrt(p(1-p)))/(p+2) is at most e on the closed probability interval.

**Theorem 1.12 (Exact lower ratio witness).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.lowerRatio_attained`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.lowerRatio_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The lower ratio attains e at the pivot.

**Theorem 1.13 (Exact optimal scalar threshold).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.scalar_lower_optimal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.scalar_lower_optimal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A real constant bounds the lower ratio on the entire closed probability interval exactly when it is at least the proposed algebraic error.

**Theorem 1.14 (Strict canonical comparison).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.canonical_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.canonical_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sharp scalar error is strictly less than (sqrt(5)-1)/2.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.canonical_gap`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.coeff_pos`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.decoder_columns`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.err_interval`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.err_root`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.lowerRatio_attained`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.lowerRatio_le`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.lower_factor`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.pivot_expr`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.pivot_interval`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.scalar_lower_optimal`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.scalar_upper`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.scalar_upper_attained`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/BranchingTwirlSharpCounterexample.upper_factor`
