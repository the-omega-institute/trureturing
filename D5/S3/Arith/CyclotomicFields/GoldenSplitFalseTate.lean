/- GID: D5/S3/Arith/CyclotomicFields/GoldenSplitFalseTate
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/GoldenSplitFalseTate
   mirror-E: none(waiver:projected-ramification-arithmetic)
   anchors: []
   utility: none
   digest: Exact projection of the mixed conductor lattice and split-versus-inert Herbrand jumps. -/

import D5.S3.Arith.CyclotomicFields.GoldenFalseTateProduct
import Mathlib.Tactic

namespace D5.S3.Arith.CyclotomicFields.GoldenSplitFalseTate

open D5.S3.Arith.CyclotomicFields.GoldenFalseTateProduct
open scoped BigOperators

/-- Literal projection of the intermediate mixed conductor grade:
an admissible valuation coordinate exists exactly for the stated
golden digit divisibility. -/
theorem mixed_grade_projection (d m r e : ℤ) (hd : d ∣ m) :
    (∃ a : ℤ, d ∣ a ∧ m ∣ a-r*e) ↔ d ∣ r*e := by
  constructor
  · rintro ⟨a,ha,hm⟩
    have hs := dvd_trans hd hm
    convert dvd_sub ha hs using 1
    ring
  · intro h
    exact ⟨r*e,h,by simp⟩

/-- The split-relative upper break after the first, in the integer-interval
sum chart. Index j here is one less than the number of intervening
nontrivial uniformizer jumps. -/
def splitBreak (p : ℚ) (j : ℕ) : ℚ :=
  (1+∑ i ∈ Finset.range j,2*(p-1)*p^(2*i))+(p-1)*p^(2*j)

/-- Closed form of the actual split-relative jump, reusing the protected
inert Herbrand geometric prefix supplier. -/
theorem split_break_closed (p : ℚ) (j : ℕ) :
    (p+1)*splitBreak p j = p-1+(p^2+1)*p^(2*j) := by
  unfold splitBreak
  rw [mul_add, mixed_herbrand_closed]
  ring

/-- The inert jump differs from its split counterpart by exactly one
scaled interval: strict for p>1. -/
theorem inert_split_jump_gap (p : ℚ) (j : ℕ) :
    (1+∑ i ∈ Finset.range (j+1),2*(p-1)*p^(2*i))-
      splitBreak p j = (p-1)*p^(2*j) := by
  rw [Finset.sum_range_succ]
  unfold splitBreak
  ring

/-- In particular the first higher split jump is exactly p. -/
theorem first_higher_split_jump (p : ℚ) : splitBreak p 0=p := by
  simp [splitBreak]

/-- Closed numerator sum for the split-relative discriminant after its
initial conductor-two character layer. -/
theorem split_discriminant_sum (p : ℚ) (r : ℕ) :
    (p^2+p+1)*(∑ i ∈ Finset.range r,(p-1)*p^(i+1)*((p^2+1)*p^(2*i)+2*p)) =
      p*(p^2+1)*(p^(3*r)-1)+(p^2+p+1)*2*p^2*(p^r-1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ,mul_add,ih]
    rw [show 3*(r+1)=3*r+3 by omega, pow_add p (3*r) 3, pow_succ p r]
    have h : p^(2*r)*p^r=p^(3*r) := by rw [← pow_add]; congr 1; omega
    linear_combination p*(p^2+1)*(p^3-1)*h

end D5.S3.Arith.CyclotomicFields.GoldenSplitFalseTate
