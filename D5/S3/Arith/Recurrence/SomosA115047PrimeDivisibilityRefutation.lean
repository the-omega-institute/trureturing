/- GID: D5/S3/Arith/Recurrence/SomosA115047PrimeDivisibilityRefutation
   generality: I
   mirror-B: D5/B/S3/Arith/Recurrence/SomosA115047PrimeDivisibilityRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Group.Finset.Defs, mathlib/module/Mathlib.Data.Nat.Choose.Basic, mathlib/module/Mathlib.Data.Nat.Prime.Defs, mathlib/module/Mathlib.Data.Rat.Cast.CharZero, mathlib/module/Mathlib.Order.Interval.Finset.Nat]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Arith/Recurrence/SomosA115047PrimeDivisibilityRefutation.claim; result=D5/S3/Arith/Recurrence/SomosA115047PrimeDivisibilityRefutation.result; claim=D5/S3/Arith/Recurrence/SomosA115047PrimeDivisibilityRefutation.claim
   digest: The initial term of OEIS A115047 refutes Somos's prime divisibility conjecture. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Arith.Recurrence.SomosA115047PrimeDivisibilityRefutation

/-- The OEIS A115047 recurrence over the rationals, extended by zero below its offset. -/
def a (n : ℕ) : ℚ :=
  if h : 3 < n then
    ∑ i ∈ (Finset.Icc 1 (n - 3)).attach,
      (n - 4).choose (i.val - 1) * (n.choose (i.val + 1) : ℚ) *
        a (i.val + 2) * a (n - i.val) * (i.val : ℚ) *
        ((n - i.val - 2 : ℕ) : ℚ) / (2 * ((n - 1 : ℕ) : ℚ))
  else if n = 3 then 1 else 0
termination_by n
decreasing_by
  all_goals
    have hi := Finset.mem_Icc.mp i.property
    omega

/-- Somos's conjecture that every prime index in A115047 divides its term. -/
def claim : Prop :=
  ∀ n : ℕ, 3 ≤ n → n.Prime → ∃ k : ℤ, a n = ((n : ℤ) * k : ℤ)

/-- The term at the prime index `3` equals `1`, which is not an integer multiple of `3`. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨k, hk⟩ := h 3 (by decide) Nat.prime_three
  have hbase : a 3 = 1 := by
    rw [a.eq_def]
    rfl
  rw [hbase] at hk
  have hz : (1 : ℤ) = 3 * k := by exact_mod_cast hk
  omega

end D5.S3.Arith.Recurrence.SomosA115047PrimeDivisibilityRefutation
