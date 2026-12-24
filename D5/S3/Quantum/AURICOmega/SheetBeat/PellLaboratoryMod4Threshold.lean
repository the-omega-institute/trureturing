/- GID: D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryMod4Threshold
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryMod4Threshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryMod4Threshold.has_hit_at_mod4_root; result=D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryMod4Threshold.no_hit_at_mod4_root; claim=D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryMod4Threshold.has_hit_at_mod4_root
   digest: A residue root two modulo four excludes exact finite Pell threshold equality. -/

import D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold

/-! Exact finite Pell threshold refutation at residue two modulo four. -/

set_option autoImplicit false
set_option warningAsError true
set_option linter.style.longLine false

namespace D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryMod4Threshold

open Polynomial
open PellLaboratoryDyadicBlockTransport
open PellLaboratoryDyadicThreshold
open PellLaboratoryBellGap (score)

open PellLaboratoryThresholdPolynomial (dvd_of_real_eval_zero)
open PellLaboratoryDyadicThreshold.Mod8Residue2 (eval_comparisonPolynomial_eq_four)

private def scaledSeed (k : ℤ) : BlockCoordinates ℤ :=
  ⟨4 * k, k, 2 * k, 0, 0⟩

private theorem step_zero_scaledSeed (k : ℤ) (row : Fin 3) :
    BlockCoordinates.step 0 (scaledSeed k) row = scaledSeed (5 * k ^ 2) := by
  fin_cases row <;>
    norm_num [BlockCoordinates.step, BlockCoordinates.pinch,
      BlockCoordinates.square, scaledSeed, Fin.ext_iff] <;>
    (repeat' apply And.intro) <;> ring

private theorem fold_zero_scaledSeed (rows : List (Fin 3)) (k : ℤ) :
    ∃ j : ℤ, rows.foldl (BlockCoordinates.step 0) (scaledSeed k) = scaledSeed j := by
  induction rows generalizing k with
  | nil => exact ⟨k, rfl⟩
  | cons row rows ih =>
    rw [List.foldl_cons, step_zero_scaledSeed]
    exact ih _

private theorem comparison_x_dvd (rows : List (Fin 3)) (side : Fin 3) :
    (X : Polynomial ℤ) ∣ Mod8Residue2.comparisonPolynomial rows side := by
  have hseed : (BlockCoordinates.seed : BlockCoordinates ℤ) = scaledSeed 1 := by
    norm_num [BlockCoordinates.seed, scaledSeed]
  obtain ⟨k, hk⟩ := fold_zero_scaledSeed rows 1
  have hz : eval₂RingHom (Int.castRingHom ℤ) 0
      (Mod8Residue2.comparisonPolynomial rows side) = 0 := by
    rw [eval_comparisonPolynomial_at, hseed, hk, step_zero_scaledSeed]
    simp [BlockCoordinates.read, scaledSeed]
    ring
  apply X_dvd_iff.mpr
  change (Mod8Residue2.comparisonPolynomial rows side).eval₂ (Int.castRingHom ℤ) 0 = 0 at hz
  simpa [eval₂_at_zero] using hz

private def reduceEight : ZMod 8 →+* ZMod 4 :=
  ZMod.castHom (show 4 ∣ 8 by decide) (ZMod 4)

private theorem quotient_eval_four (rows : List (Fin 3)) (side : Fin 3)
    (hside : side = 0 ∨ side = 1) {G : Polynomial ℤ}
    (hG : Mod8Residue2.comparisonPolynomial rows side = X * G) :
    G.eval₂ (Int.castRingHom (ZMod 4)) 2 = 2 := by
  have h8 := eval_comparisonPolynomial_eq_four rows side hside
  rw [hG, map_mul] at h8
  have hmul : (2 : ZMod 8) * G.eval₂ (Int.castRingHom (ZMod 8)) 2 = 4 := by
    change (X : Polynomial ℤ).eval₂ (Int.castRingHom (ZMod 8)) 2 *
      G.eval₂ (Int.castRingHom (ZMod 8)) 2 = 4 at h8
    simpa only [eval₂_X] using h8
  have hcancel : ∀ a : ZMod 8, 2 * a = 4 → reduceEight a = 2 := by
    decide +kernel
  have hreduced := hcancel _ hmul
  rw [ringHom_eval₂_intCastRingHom] at hreduced
  have htwo : reduceEight (2 : ZMod 8) = 2 := by decide +kernel
  simpa only [htwo] using hreduced

private theorem eval_four_zero_of_dvd {Q F : Polynomial ℤ} (h : Q ∣ F)
    (hmod : Q.eval₂ (Int.castRingHom (ZMod 4)) 2 = 0) :
    F.eval₂ (Int.castRingHom (ZMod 4)) 2 = 0 := by
  obtain ⟨G, rfl⟩ := h
  rw [eval₂_mul, hmod, zero_mul]

/-- The Mod4 residue root is incompatible with an exact native hit. -/
private theorem score_sq_ne_threshold_at_mod4_root {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (gs : List (Fin 64)) (hne : gs ≠ [])
    {Q : Polynomial ℤ} (hprim : Q.IsPrimitive)
    (hirr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hroot : Q.eval₂ (Int.castRingHom ℝ) ((1 - c) / 2) = 0)
    (hmod : Q.eval₂ (Int.castRingHom (ZMod 4)) 2 = 0) :
    score c gs ^ 2 ≠ 196 / 25 := by
  intro hit
  by_cases ht : (1 - c) / 2 = 0
  · have hX : (X : Polynomial ℤ).eval₂ (Int.castRingHom ℝ) ((1 - c) / 2) = 0 := by
      simpa only [eval₂_X] using ht
    have habsurd := eval_four_zero_of_dvd (dvd_of_real_eval_zero hprim hirr hroot hX) hmod
    rw [eval₂_X] at habsurd
    exact (by decide +kernel : (2 : ZMod 4) ≠ 0) habsurd
  · obtain ⟨rows, side, _, hside, hcomparison⟩ := side_comparison_of_hit hc hc₁ gs hne hit
    obtain ⟨G, hG⟩ := comparison_x_dvd rows side
    rw [hG, eval₂_mul, eval₂_X] at hcomparison
    have hGreal := (mul_eq_zero.mp hcomparison).resolve_left ht
    have hfour := eval_four_zero_of_dvd (dvd_of_real_eval_zero hprim hirr hroot hGreal) hmod
    rw [quotient_eval_four rows side hside hG] at hfour
    exact (by decide +kernel : (2 : ZMod 4) ≠ 0) hfour

/-- The existential threshold claim for the residue root two modulo four. -/
def has_hit_at_mod4_root : Prop :=
  ∃ (c : ℝ) (gs : List (Fin 64)) (Q : Polynomial ℤ),
    0 ≤ c ∧ c ≤ 1 ∧ gs ≠ [] ∧ Q.IsPrimitive ∧
      Irreducible (Q.map (Int.castRingHom ℚ)) ∧
      Q.eval₂ (Int.castRingHom ℝ) ((1 - c) / 2) = 0 ∧
      Q.eval₂ (Int.castRingHom (ZMod 4)) 2 = 0 ∧
      score c gs ^ 2 = 196 / 25

theorem no_hit_at_mod4_root : ¬ has_hit_at_mod4_root := by
  rintro ⟨c, gs, Q, hc, hc₁, hne, hprim, hirr, hroot, hmod, hit⟩
  exact score_sq_ne_threshold_at_mod4_root hc hc₁ gs hne hprim hirr hroot hmod hit

end D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryMod4Threshold

