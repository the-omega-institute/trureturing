/- GID: D5/S3/Arith/CyclotomicFields/GoldenTwistedPrimeRelativeBreak
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/GoldenTwistedPrimeRelativeBreak
   mirror-E: none(waiver:finite-ramification-grade-and-break-arithmetic)
   anchors: []
   utility: none
   digest: Constant-block grade isolation and the forced first-contact absolute break in the twisted prime-relative branch. -/

import D5.S3.Arith.CyclotomicFields.GoldenEisensteinTower
import D5.S3.Arith.CyclotomicFields.PrimaryGoldenRamification

set_option autoImplicit false
open scoped BigOperators
namespace D5.S3.Arith.CyclotomicFields.GoldenTwistedPrimeRelativeBreak

/-- In a supplied coefficient-block grade comparison, the constant
difference uniquely attains its grade if the other coefficient differences
have at least the same coefficient valuation. -/
theorem block_constant_grade (e c : ℕ) (g : ℕ → ℕ)
    (he : 0 < e) (hzero : g 0 = c)
    (hbound : ∀ i, i < e → c ≤ g i) (i : ℕ) (hi : i < e) :
    e*c ≤ e*g i+i ∧ (e*g i+i = e*c ↔ i=0) := by
  constructor
  · have hm := Nat.mul_le_mul_left e (hbound i hi)
    omega
  · constructor
    · intro h
      have h' : e*g i+i = e*c+0 := by simpa using h
      exact GoldenEisensteinTower.grade_separation e i 0 (g i) c hi he h'
    · intro h
      subst i
      simp [hzero]

/-- The exact inverse-Herbrand increment at the exceptional first
prime-degree break, reusing the protected cyclotomic sum formula. -/
theorem exceptional_first_increment (p : ℚ) (hp : 1 < p) :
    (p-1)+(p-1)*p*(1/(p-1)) = 2*p-1 := by
  simpa using PrimaryGoldenRamification.relative_radical_jump p hp 1

/-- The two possible inverse-Herbrand pieces through the first wild
cyclotomic interval. The field identification of these pieces is written. -/
def firstBaseChangeBreak (p j : ℕ) : ℕ :=
  if j ≤ p-1 then j else (p-1)+p*(j-(p-1))

private theorem nat_pow_mono_exponent (p n r : ℕ) (hp : 0 < p) (hn : n ≤ r) :
    p^n ≤ p^r := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  rw [hk, pow_add]
  have hpos : 0 < p^k := pow_pos hp _
  have hmul := Nat.mul_le_mul_left (p^n) (show 1 ≤ p^k by omega)
  simpa using hmul

/-- The supplied prime-relative break bound, nontrivial tame-action
exclusion and contact lower bound force the only admissible first-break
profile. This is the arithmetic endpoint, not an absolute field normality
or golden-prime existence statement. -/
theorem absolute_break_forces_first_contact (p r j : ℕ)
    (hp : 3 ≤ p) (hr : 1 ≤ r) (hj : j ≤ p) (hne : j ≠ p-1)
    (hcontact : p^r ≤ firstBaseChangeBreak p j) :
    r=1 ∧ j=p ∧ firstBaseChangeBreak p j+1=2*p := by
  have pp : p ≤ p^r := by
    simpa using nat_pow_mono_exponent p 1 r (by omega) hr
  have hjp : j=p := by
    by_contra h
    have hh : j ≤ p-1 := by omega
    simp [firstBaseChangeBreak, hh] at hcontact
    omega
  subst j
  have hn : ¬ p ≤ p-1 := by omega
  have hb : firstBaseChangeBreak p p+1=2*p := by
    have hsub : p-(p-1)=1 := by omega
    simp [firstBaseChangeBreak, hn, hsub] <;> omega
  have hr1 : r=1 := by
    by_contra h
    have h2 : 2 ≤ r := by omega
    have hpow := nat_pow_mono_exponent p 2 r (by omega) h2
    have hmul := Nat.mul_le_mul_left p hp
    rw [pow_two] at hpow
    omega
  exact ⟨hr1,rfl,hb⟩

end D5.S3.Arith.CyclotomicFields.GoldenTwistedPrimeRelativeBreak
