/- GID: D5/S0/FiniteGeometry/JohnsonRaviNineShiftMaximum
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviNineShiftMaximum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp ternary additive-triple maximum for nine shifts. -/

import D5.S0.FiniteGeometry.JohnsonRaviEightShiftMaximum

/-! # The mixed ternary additive-triple maximum for nine shifts

Deleting one representative of each opposite pair reduces the upper bound to
the sharp eight-shift result. Full plane cosets and one partial coset attain it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open Finset

private def eightResidueDeficit (r : ZMod 9) : ℕ :=
  8 * r.val - (r.val ^ 2 - sixShiftOmittedMin r.val)

private theorem eight_score_add_deficit (t : ℕ) :
    8 * (t - t % 9) + (t % 9) ^ 2 - sixShiftOmittedMin (t % 9) +
      eightResidueDeficit (t : ZMod 9) = 8 * t := by
  have h := (by decide +kernel : ∀ r : ZMod 9,
    sixShiftOmittedMin r.val ≤ r.val ^ 2 ∧ r.val ^ 2 - sixShiftOmittedMin r.val ≤
      8 * r.val) (t : ZMod 9)
  rw [eightResidueDeficit, ZMod.val_natCast]
  rw [ZMod.val_natCast] at h
  omega

private def deficitNine (r : ZMod 9) : ℕ := r.val * (9 - r.val)

private theorem nine_residue_occupancy (r : ZMod 9) :
    r.val ^ 2 + deficitNine r = 9 * r.val :=
  (by decide +kernel : ∀ r : ZMod 9, r.val ^ 2 + deficitNine r = 9 * r.val) r

private theorem nine_score_add_deficit (t : ℕ) :
    9 * (t - t % 9) + (t % 9) ^ 2 + deficitNine (t : ZMod 9) = 9 * t := by
  have h := nine_residue_occupancy (t : ZMod 9)
  rw [ZMod.val_natCast] at h
  omega

/-- Rounding the deletion average up to an integer gives the exact nine-shift deficit. -/
private theorem nine_deletion_rounding (r : ZMod 9) (E : ℕ)
    (h : 4 * eightResidueDeficit r ≤ 7 * E) : deficitNine r ≤ 2 * E := by
  have hceiling := (by decide +kernel : ∀ r : ZMod 9,
    2 * ((4 * eightResidueDeficit r + 6) / 7) = deficitNine r) r
  omega

private theorem nine_orderedTriples_add_deficit_le {n t : ℕ}
    (hn : 2 ≤ n) (ht : t < 3 ^ n) (A B : Finset (Ambient n))
    (hA : A.card = 9) (hB : B.card = t) :
    shiftTripleCount A B + deficitNine (t : ZMod 9) ≤ 9 * t := by
  classical
  obtain ⟨S, u, v, w, x, hS, hu, hv, hw, hx, hcompare, hSscore⟩ :=
    select_nine_symmetric_shifts A B hA
  let e := fun a => t - shiftCount B a
  let E := e u + e v + e w + e x
  have hscore (a : Ambient n) : shiftCount B a + e a = t := by
    have h := shiftCount_le_zero B a
    rw [shiftCount_zero, hB] at h
    exact Nat.add_sub_of_le h
  have htotal : shiftTripleCount S B + 2 * E = 9 * t := by
    rw [hSscore, hB]
    have := hscore u
    have := hscore v
    have := hscore w
    have := hscore x
    dsimp only [E]
    omega
  have hdelete (a : Ambient n) (ha : a ∈ S) :
      eightResidueDeficit (t : ZMod 9) + e a ≤ 2 * E := by
    have hcard : (S.erase a).card = 8 := by rw [Finset.card_erase_of_mem ha, hS]
    have h₈ := (result_eight hn ht).2
      ⟨S.erase a, B, hcard, hB, (rfl : shiftTripleCount (S.erase a) B = _)⟩
    have hformula := eight_score_add_deficit t
    rw [zero_max, ← sixShiftOmittedMin] at h₈
    have hsum : shiftTripleCount (S.erase a) B + shiftCount B a = shiftTripleCount S B := by
      simpa only [shiftTripleCount_eq_sum_shiftCount] using Finset.sum_erase_add S (shiftCount B) ha
    have haScore := hscore a
    omega
  have havg : 4 * eightResidueDeficit (t : ZMod 9) ≤ 7 * E := by
    have h₁ := hdelete u hu
    have h₂ := hdelete v hv
    have h₃ := hdelete w hw
    have h₄ := hdelete x hx
    dsimp only [E] at h₁ h₂ h₃ h₄ ⊢
    omega
  have hround := nine_deletion_rounding (t : ZMod 9) E havg
  omega

private theorem exists_nine_orderedTriples_add_deficit_eq {n t : ℕ}
    (hn : 2 ≤ n) (ht : t < 3 ^ n) :
    ∃ A B : Finset (Ambient n), A.card = 9 ∧ B.card = t ∧
      shiftTripleCount A B + deficitNine (t : ZMod 9) = 9 * t := by
  have hplane : (univ : Finset Plane).card = 9 := by decide
  obtain ⟨R, _, hRcard⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset Plane)) (n := t % 9) (by rw [hplane]; omega)
  have hRscore : shiftTripleCount univ R = R.card ^ 2 := by
    simpa using shiftTripleCount_add_omitted univ R
  have hR : shiftTripleCount univ R + deficitNine ((t % 9 : ℕ) : ZMod 9) =
      (univ : Finset Plane).card * (t % 9) := by
    rw [hRscore, hRcard, hplane]
    simpa only [ZMod.val_natCast, Nat.mod_mod] using
      nine_residue_occupancy ((t % 9 : ℕ) : ZMod 9)
  simpa only [hplane] using
    exists_lifted_plane_attainment hn ht univ R deficitNine hRcard hR

/-- The exact nine-shift ordered-triple maximum in Johnson–Ravi Problem 7.1. -/
theorem result_nine {n t : ℕ} (hn : 2 ≤ n) (ht : t < 3 ^ n) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 9 ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (9 * (t - t % 9) + (t % 9) ^ 2) := by
  have hformula := nine_score_add_deficit t
  constructor
  · obtain ⟨A, B, hA, hB, h⟩ := exists_nine_orderedTriples_add_deficit_eq hn ht
    refine ⟨A, B, hA, hB, ?_⟩
    change shiftTripleCount A B = _
    omega
  · rintro k ⟨A, B, hA, hB, rfl⟩
    change shiftTripleCount A B ≤ _
    have h := nine_orderedTriples_add_deficit_le hn ht A B hA hB
    omega

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
