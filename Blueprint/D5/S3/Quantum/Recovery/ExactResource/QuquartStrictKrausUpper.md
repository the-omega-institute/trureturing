# Universal ququart strictly incoherent Kraus upper bound

## Abstract

QuquartStrictKrausUpper

The four-dimensional strictly incoherent case of Streltsov et al.'s general upper-bound tightness question is treated using actual PSD support-block rank reduction. Any finite strictly incoherent Kraus representation has an equivalent representation with at most forty-eight factors and identical Choi matrix. The matching exact lower witness is a separate source-level result; this module states the universal upper direction natively.

**Theorem 1.1 (Rank-three range contains a nonzero vector vanishing on two coordinates).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.range_zero_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.range_zero_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual complex matrix range has rank at least three; projecting onto two prescribed coordinates leaves a nonzero kernel by rank-nullity.

**Theorem 1.2 (Actual PSD rank-three block admits supported rank-one removal).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.psd_rank_three_pair_transfer`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.psd_rank_three_pair_transfer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Spectral Gram factorization and a normalized preimage yield a nonzero removable outer product vanishing at the two prescribed inputs.

**Theorem 1.3 (Compactness of feasible PSD support-block allocations).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.feasible_compact`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.feasible_compact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual feasible block set is the continuous Gram image of a compact factor fiber with bounded coordinates.

**Theorem 1.4 (An actual minimum of local diagonal cost exists).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.exists_minimizer`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.exists_minimizer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite family of PSD blocks with fixed Choi sum admits a global minimizer for every diagonal cost.

**Theorem 1.5 (Literal permutation cycle prices decrease on every shared coordinate).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.price_dropN`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.price_dropN` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The twenty-four reflected-insertion permutations and literal integer prices are checked on every cyclic edge and shared coordinate.

**Theorem 1.6 (Every feasible ququart SIO block family admits rank-two blocks).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.sio_low_rank_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.sio_low_rank_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a minimum block has rank at least three, the removable outer product on shared coordinates transfers to its successor and strictly decreases cost, a contradiction.

**Theorem 1.7 (Spectral repacking counts exactly the nonzero eigenvalue factors).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.bounded_support_repack`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.bounded_support_repack` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite dependent family of nonzero eigenvalues has cardinal equal to the summed block ranks and gives exactly the same embedded Choi sum.

**Theorem 1.8 (Universal ququart SIO Kraus bound forty-eight).**

Lean statement: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.sio_universal_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.sio_universal_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any arbitrary finite family of actual strictly incoherent factors can be replaced by at most forty-eight strictly incoherent factors with identical Choi matrix.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.bounded_support_repack`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.exists_minimizer`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.feasible_compact`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.price_dropN`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.psd_rank_three_pair_transfer`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.range_zero_pair`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.sio_low_rank_blocks`
- Truth anchor: `D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausUpper.sio_universal_upper`
