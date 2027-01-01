# Shifted binomial residue core

## Abstract

Actual finite signed digit recurrence and subgroup symmetry, proving the full strict interior reachability theorem under a negative-one power congruence.

**Definition 1.1 (Cong).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.Cong`

*Formalization.* `D5/S3/Arith/Binomial/ShiftedBinomialCore.Cong` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Exact integer congruence as a multiple witness.

**Definition 1.2 (Step).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.Step`

*Formalization.* `D5/S3/Arith/Binomial/ShiftedBinomialCore.Step` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The actual carry-free upper-slack digit transition.

**Definition 1.3 (Interior).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.Interior`

*Formalization.* `D5/S3/Arith/Binomial/ShiftedBinomialCore.Interior` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The strict integer core between zero and the upper slope.

**Definition 1.4 (Closed).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.Closed`

*Formalization.* `D5/S3/Arith/Binomial/ShiftedBinomialCore.Closed` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Closure of a candidate bad set under every retained digit.

**Theorem 1.5 (cong refl).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.cong_refl`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialCore.cong_refl` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Congruence reflexivity.

**Theorem 1.6 (cong symm).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.cong_symm`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialCore.cong_symm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Congruence symmetry.

**Theorem 1.7 (cong trans).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.cong_trans`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialCore.cong_trans` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Congruence transitivity.

**Theorem 1.8 (cong mul).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.cong_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialCore.cong_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplicative preservation of integer congruence.

**Theorem 1.9 (cong cancel).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.cong_cancel`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialCore.cong_cancel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact Bezout cancellation of a coprime multiplier.

**Theorem 1.10 (cong interior eq).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.cong_interior_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialCore.cong_interior_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two congruent interior representatives must coincide.

**Theorem 1.11 (no interior cong zero).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.no_interior_cong_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialCore.no_interior_cong_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An interior representative cannot be zero modulo the modulus.

**Theorem 1.12 (step interior).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.step_interior`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialCore.step_interior` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every retained transition preserves strict interior.

**Theorem 1.13 (signed digit step).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.signed_digit_step`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialCore.signed_digit_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The signed digit equation is exactly the upper-slack transition.

**Theorem 1.14 (core step exists).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.core_step_exists`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialCore.core_step_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An arbitrary slack finds a unique-residue digit via Bezout and Euclidean remainder.

**Theorem 1.15 (step full).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.step_full`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialCore.step_full` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The zero slack transition gives modular inverse multiplication.

**Theorem 1.16 (bad full iter).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.bad_full_iter`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialCore.bad_full_iter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Iteration of zero slack gives multiplication by inverse powers in the bad set.

**Theorem 1.17 (subgroup symmetry).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.subgroup_symmetry`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialCore.subgroup_symmetry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A negative-one power forces reflection symmetry of the actual closed bad set.

**Definition 1.18 (Marked).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.Marked`

*Formalization.* `D5/S3/Arith/Binomial/ShiftedBinomialCore.Marked` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Positive normalized residue witness for a bad interior state.

**Theorem 1.19 (marked exists).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.marked_exists`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialCore.marked_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every bad interior admits a normalized positive residue.

**Theorem 1.20 (marked smaller).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.marked_smaller`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialCore.marked_smaller` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A smaller positive witness contradicts minimality.

**Theorem 1.21 (paired digit sum).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.paired_digit_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialCore.paired_digit_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two complementary slack digits have exact complementary digit sum.

**Theorem 1.22 (no symmetric bad interior).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.no_symmetric_bad_interior`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialCore.no_symmetric_bad_interior` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The paired minimal-residue argument excludes every symmetric closed bad interior.

**Theorem 1.23 (subgroup no bad interior).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.subgroup_no_bad_interior`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialCore.subgroup_no_bad_interior` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The subgroup minus-one hypothesis excludes every closed bad interior avoiding the target.

**Definition 1.24 (Reach).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.Reach`

*Formalization.* `D5/S3/Arith/Binomial/ShiftedBinomialCore.Reach` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual inductive reachability to the target through finite digit transitions.

**Definition 1.25 (SignedRep).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.SignedRep`

*Formalization.* `D5/S3/Arith/Binomial/ShiftedBinomialCore.SignedRep` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual inductive finite signed base-p digit representation.

**Theorem 1.26 (reach bad closed).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.reach_bad_closed`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialCore.reach_bad_closed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complement of actual reachability is closed under digit transitions.

**Theorem 1.27 (signedRep reach).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.signedRep_reach`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialCore.signedRep_reach` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Signed base-p representations give actual target reachability.

**Theorem 1.28 (reach signedRep).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.reach_signedRep`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialCore.reach_signedRep` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every actual target path reconstructs signed base-p digits.

**Theorem 1.29 (signedRep iff reach).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.signedRep_iff_reach`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialCore.signedRep_iff_reach` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Unconditional exact equivalence between both finite representations.

**Theorem 1.30 (subgroup reach interior).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.subgroup_reach_interior`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialCore.subgroup_reach_interior` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every interior state reaches the target when minus one belongs to the subgroup.

**Theorem 1.31 (subgroup signedRep interior).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.subgroup_signedRep_interior`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialCore.subgroup_signedRep_interior` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every strict interior signed residue has a finite admissible representation.

**Theorem 1.32 (subgroup signedRep interior gcd).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialCore.subgroup_signedRep_interior_gcd`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialCore.subgroup_signedRep_interior_gcd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Final interior result using actual Mathlib integer gcd hypotheses and the negative-one power congruence.

## References

- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.Closed`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.Cong`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.Interior`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.Marked`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.Reach`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.SignedRep`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.Step`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.bad_full_iter`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.cong_cancel`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.cong_interior_eq`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.cong_mul`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.cong_refl`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.cong_symm`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.cong_trans`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.core_step_exists`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.marked_exists`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.marked_smaller`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.no_interior_cong_zero`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.no_symmetric_bad_interior`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.paired_digit_sum`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.reach_bad_closed`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.reach_signedRep`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.signedRep_iff_reach`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.signedRep_reach`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.signed_digit_step`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.step_full`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.step_interior`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.subgroup_no_bad_interior`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.subgroup_reach_interior`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.subgroup_signedRep_interior`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.subgroup_signedRep_interior_gcd`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialCore.subgroup_symmetry`
