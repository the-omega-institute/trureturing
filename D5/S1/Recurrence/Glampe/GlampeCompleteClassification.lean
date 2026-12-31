/- GID: D5/S1/Recurrence/Glampe/GlampeCompleteClassification
   generality: I
   mirror-B: D5/B/S1/Recurrence/Glampe/GlampeCompleteClassification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.LinearRecurrence]
   utility: none
   digest: Complete actual Glampe gibonacci equation 9/10 classification over every characteristic-zero field with exact integer tests and no auxiliary hypotheses. -/

import D5.S1.Recurrence.Glampe.GlampePeriodicUnitMultipliers
import D5.S1.Recurrence.Glampe.GlampeUnitRootMultipliers
import D5.S1.Recurrence.Glampe.GlampeReciprocalRootRecognition
import D5.S1.Recurrence.Glampe.GlampeIrreducibleRecognition
import D5.S1.Recurrence.Glampe.GlampeRationalRootRecognition

namespace D5.S1.Recurrence.Glampe.GlampeCompleteClassification
open D5.S1.Recurrence.Glampe.GlampeGeneralMultipliers
open D5.S1.Recurrence.Glampe.GlampePeriodicUnitMultipliers
open D5.S1.Recurrence.Glampe.GlampeRepeatedRootMultipliers
open D5.S1.Recurrence.Glampe.GlampeUnitRootMultipliers
open D5.S1.Recurrence.Glampe.GlampeReciprocalRootRecognition
open D5.S1.Recurrence.Glampe.GlampeIrreducibleRecognition
open D5.S1.Recurrence.Glampe.GlampeRationalRootRecognition

/-- The finite, explicit, integer-only classifier of actual Eq10.
The ordered cases preempt trivial, geometric and unit-root identities. -/
def Classified (a b r s : ℤ) (k : ℕ) : Prop :=
  if k=1 then True
  else if a≠0 ∧ b^2=r*a*b+s*a^2 then True
  else if r^2+4*s=0 then r=2 ∨ r=-2
  else if 1-r-s=0 ∨ 1+r-s=0 then True
  else if 0<r^2+4*s ∧ (s=1 ∨ s=-1) then 2*b=r*a ∨ a=0 ∧ Odd k
  else if s=-1 ∧ r^2=1 then k%3≠2 ∨ (b≠2*r*a ∧ b≠ -r*a)
  else if s≤-2 ∧ r^2= -s then (a=0 ∧ (Odd k ∨ 3∣k)) ∨ (a≠0 ∧ (b=0 ∨ b=r*a) ∧ k%6=1)
  else if s≤-2 ∧ r^2= -2*s then a=0 ∧ 4∣k
  else if s≤-2 ∧ r^2= -3*s then a=0 ∧ 6∣k
  else False

theorem remaining_nonunit_product (r s : ℤ) (hr : r≠0) (hs : s≠0)
    (hD : r^2+4*s≠0) (hrec : ¬(0<r^2+4*s ∧ (s=1 ∨ s=-1)))
    (hperiod : ¬(s=-1 ∧ r^2=1)) : 2≤s.natAbs := by
  by_contra h
  have hs' : s=1 ∨ s=-1 := by omega
  have hDneg : r^2+4*s<0 := by
    by_contra hh
    exact hrec ⟨by omega,hs'⟩
  rcases hs' with h|h
  · rw [h] at hDneg; nlinarith [sq_nonneg r]
  · apply hperiod
    refine ⟨h,?_⟩
    rw [h] at hDneg
    have hcases : r≤-2 ∨ r=-1 ∨ r=1 ∨ 2≤r := by omega
    rcases hcases with h'|h'|h'|h' <;> nlinarith

theorem remaining_nontorsion (r s : ℤ) (hs : 2≤s.natAbs)
    (h3 : ¬(s≤-2 ∧ r^2= -s)) (h4 : ¬(s≤-2 ∧ r^2= -2*s))
    (h6 : ¬(s≤-2 ∧ r^2= -3*s)) :
    ¬(r^2= -s ∨ r^2= -2*s ∨ r^2= -3*s) := by
  intro h
  have hneg : s≤-2 := by
    have hcases : 2≤s ∨ s≤-2 := by omega
    rcases hcases with h'|h'
    · rcases h with h''|h''|h'' <;> nlinarith [sq_nonneg r]
    · exact h'
  rcases h with h|h|h
  · exact h3 ⟨hneg,h⟩
  · exact h4 ⟨hneg,h⟩
  · exact h6 ⟨hneg,h⟩

/-- Complete published Eq9/10 classification over every characteristic-zero field,
for all nonzero integer seeds, rs nonzero, and all positive multipliers. -/
theorem actual_eq10_complete_classification {K : Type*} [Field K] [CharZero K]
    (a b r s : ℤ) (k : ℕ) (hab : a≠0 ∨ b≠0) (hr : r≠0)
    (hs : s≠0) (hk : 0<k) :
    Admits K a b r s k ↔ Classified a b r s k := by
  unfold Classified
  split_ifs with h1 hg hd hu hrec hp h3 h4 h6
  · subst k
    exact iff_true_intro (admits_one a b r s)
  · exact iff_true_intro (geometric_all_multipliers a b r s hg.1 hg.2 k)
  · exact repeated_discriminant_all_fields_iff a b r s hr hd hab hg k (by omega)
  · exact iff_true_intro (actual_unit_root_all_multipliers a b r s hab k hk hu)
  · exact reciprocal_all_fields_iff a b r s hrec.1 hrec.2 hu hab hg k (by omega)
  · rw [hp.1]
    exact admits_unit_periodic_symbolic a b r k hp.2 hab hk
  · let C := -s
    have hc : 2≤C := by dsimp [C]; omega
    have he : r^2=C := h3.2
    have H := admits_torsion_three_symbolic (K:=K) a b r C k hc he hab hk
    dsimp [C] at H
    rw [neg_neg] at H
    simpa [h1] using H
  · let C := -s
    have hc : 2≤C := by dsimp [C]; omega
    have he : r^2=2*C := by dsimp [C]; linarith [h4.2]
    have H := admits_torsion_four_symbolic (K:=K) a b r C k hc he hab hk
    dsimp [C] at H
    rw [neg_neg] at H
    simpa [h1] using H
  · let C := -s
    have hc : 2≤C := by dsimp [C]; omega
    have he : r^2=3*C := by dsimp [C]; linarith [h6.2]
    have H := admits_torsion_six_symbolic (K:=K) a b r C k hc he hab hk
    dsimp [C] at H
    rw [neg_neg] at H
    simpa [h1] using H
  · apply iff_false_intro
    by_cases hsq : IsSquare ((r:ℚ)^2+4*(s:ℚ))
    · exact rational_square_nonunit_no_multiplier a b r s hr hs hd hsq hu hab hg k (by omega)
    · have hs2 := remaining_nonunit_product r s hr hs hd hrec hp
      have ht := remaining_nontorsion r s hs2 h3 h4 h6
      exact irreducible_nonunit_nontorsion_no_multiplier a b r s hr hs2 hsq ht hab hg k (by omega)

end D5.S1.Recurrence.Glampe.GlampeCompleteClassification
