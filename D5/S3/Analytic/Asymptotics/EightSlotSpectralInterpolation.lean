/- GID: D5/S3/Analytic/Asymptotics/EightSlotSpectralInterpolation
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/EightSlotSpectralInterpolation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Symmetric amplitude data characterize feasible eight-slot probability spectra. -/

import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Linarith

/-!
# Eight-slot closed survival interpolation

An even amplitude table has a real inverse transform on the cyclic frequency grid.
Its entries are the only prospective weights. An absolute-sum bound guarantees
their nonnegativity, and hence certifies a common finite spectrum for all holds.
-/

open scoped BigOperators ZMod

namespace EightSlotSpectralInterpolation

/-- The eight cyclic Fourier weights of an even real amplitude table are normalized.
They are physically admissible exactly when their real inverse coefficients are
nonnegative. An absolute-sum bound gives a simple sufficient criterion. -/
theorem eight_slot_spectral_interpolation (a : ZMod 8 → ℝ)
    (ha : a 0 = 1) (heven : ∀ j, a (-j) = a j) :
    let realPart := fun z : ℂ => z.re
    let w := fun k : ZMod 8 => realPart (𝓕⁻ (fun j => (a j : ℂ)) k)
    let fits := fun v : ZMod 8 → ℝ =>
      ∀ j : ZMod 8, (∑ k : ZMod 8, ZMod.stdAddChar (j*k) * (v k : ℂ)) = a j
    (∑ k, w k = 1) ∧ fits w ∧
    (∀ v, fits v → v = w) ∧
    ((∀ k, 0 ≤ w k) ↔ ∃ v, (∀ k, 0 ≤ v k) ∧ (∑ k, v k = 1) ∧ fits v) ∧
    ∀ k, (1 - ∑ j ∈ Finset.univ.erase (0 : ZMod 8), |a j|) / 8 ≤ w k := by
  classical
  let A : ZMod 8 → ℂ := fun j => a j
  let inv := 𝓕⁻ A
  let w : ZMod 8 → ℝ := fun k => (inv k).re
  let fits := fun v : ZMod 8 → ℝ =>
    ∀ j : ZMod 8, (∑ k : ZMod 8, ZMod.stdAddChar (j*k) * (v k : ℂ)) = a j
  change (∑ k, w k = 1) ∧ fits w ∧ (∀ v, fits v → v = w) ∧
    ((∀ k, 0 ≤ w k) ↔ ∃ v, (∀ k, 0 ≤ v k) ∧ (∑ k, v k = 1) ∧ fits v) ∧
    ∀ k, (1 - ∑ j ∈ Finset.univ.erase (0 : ZMod 8), |a j|) / 8 ≤ w k
  have hchar_im (j : ZMod 8) :
      (ZMod.stdAddChar (-j)).im = -(ZMod.stdAddChar j).im := by
    rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, ← Circle.coe_inv,
      Circle.coe_inv_eq_conj]
    rfl
  have hinv_re (k : ZMod 8) :
      w k = (∑ j : ZMod 8, (ZMod.stdAddChar (j*k)).re * a j) / 8 := by
    simp [w, inv, A, ZMod.invDFT_apply, smul_eq_mul, Complex.mul_re, div_eq_mul_inv, mul_comm]
  have hinv_im (k : ZMod 8) : (inv k).im = 0 := by
    have hS : (∑ j : ZMod 8, (ZMod.stdAddChar (j*k)).im * a j) = 0 := by
      let f (j : ZMod 8) := (ZMod.stdAddChar (j*k)).im * a j
      have hneg (j : ZMod 8) : f (-j) = -f j := by
        dsimp only [f]
        rw [neg_mul, hchar_im, heven, neg_mul]
      have hs : (∑ j, f j) = -(∑ j, f j) := by
        calc
          _ = ∑ j, f (-j) :=
            Fintype.sum_equiv (Equiv.neg (ZMod 8)) f (fun j => f (-j))
              (fun j => by simp only [Equiv.neg_apply, neg_neg])
          _ = ∑ j, -f j := Finset.sum_congr rfl fun j _ => hneg j
          _ = _ := Finset.sum_neg_distrib f
      change (∑ j, f j) = 0
      linarith
    simp [inv, A, ZMod.invDFT_apply, smul_eq_mul, Complex.mul_im, hS]
  have hreal : (fun k => (w k : ℂ)) = inv := by
    funext k
    exact Complex.ext rfl (by simpa only [Complex.ofReal_im] using (hinv_im k).symm)
  have hforward : 𝓕 inv = A := LinearEquiv.apply_symm_apply _ _
  have hw : fits w := by
    intro j
    have hj := congrFun hforward (-j)
    simpa only [ZMod.dft_apply, mul_neg, neg_neg, mul_comm _ j, smul_eq_mul, ← hreal,
      A, heven] using hj
  have hnorm : ∑ k, w k = 1 := by
    have hz := hw 0
    simp only [zero_mul, AddChar.map_zero_eq_one, one_mul, ha] at hz
    exact_mod_cast hz
  have huniq (v : ZMod 8 → ℝ) (hv : fits v) : v = w := by
    have hF : 𝓕 (fun k => (v k : ℂ)) = A := by
      funext j
      have hj := hv (-j)
      simpa only [A, ZMod.dft_apply, neg_mul, mul_comm _ j, smul_eq_mul, heven] using hj
    have hvw := (ZMod.dft (N := 8) (E := ℂ)).injective (hF.trans hforward.symm)
    funext k
    have h := congrFun hvw k
    rw [← hreal] at h
    exact Complex.ofReal_injective h
  refine ⟨hnorm, hw, huniq, ⟨fun h => ⟨w,h,hnorm,hw⟩, ?_⟩, ?_⟩
  · rintro ⟨v,hv,_,hf⟩
    simpa only [huniq v hf] using hv
  · intro k
    rw [hinv_re]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have hsplit := Finset.sum_erase_add Finset.univ
      (fun j : ZMod 8 => (ZMod.stdAddChar (j*k)).re * a j) (Finset.mem_univ (0 : ZMod 8))
    simp only [zero_mul, AddChar.map_zero_eq_one, Complex.one_re, ha, mul_one] at hsplit
    rw [← hsplit, sub_eq_add_neg, add_comm 1, ← Finset.sum_neg_distrib]
    apply add_le_add_left
    refine Finset.sum_le_sum fun j _ => ?_
    have hchar : |(ZMod.stdAddChar (j*k)).re| ≤ 1 := by
      calc
        _ ≤ ‖ZMod.stdAddChar (j*k)‖ := Complex.abs_re_le_norm _
        _ = 1 := by simp [ZMod.stdAddChar_apply]
    calc
      -|a j| ≤ -|(ZMod.stdAddChar (j*k)).re * a j| := by
        rw [abs_mul]
        nlinarith only [mul_le_mul_of_nonneg_right hchar (abs_nonneg (a j))]
      _ ≤ _ := neg_abs_le _

end EightSlotSpectralInterpolation
