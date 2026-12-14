/- GID: D5/S3/Analytic/Fourier/CauchyPostCrossoverSchur
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyPostCrossoverSchur
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Topology.Order.IntermediateValue, mathlib/module/Mathlib.LinearAlgebra.Matrix.Determinant.Basic]
   utility: none
   digest: The signed Cauchy hook Schur coefficient factors and vanishes at a unique cut ratio. -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The finite Cauchy hook Schur coefficient

The inputs are the four closed-form functional values preceding equation (17)
of the Cauchy cut calculation. The signs in the two off-diagonal entries are
those of the hook coefficients in equation (14).
-/

noncomputable section

open Set

namespace D5.S3.Analytic.Fourier.CauchyPostCrossoverSchur

/-- The centered variance in the four hook values. -/
def variance (k : ℕ) : ℝ := (k : ℝ) ^ 2 / (4 * (k : ℝ) ^ 2 - 1)

/-- The centered second-moment trace in the four hook values. -/
def secondMoment (k : ℕ) : ℝ := (k : ℝ) * (2 * (k : ℝ) ^ 2 - 1) / (4 * (k : ℝ) ^ 2 - 1)

/-- The difference between the second-moment trace and rank times the variance. -/
def momentGap (k : ℕ) : ℝ := (k : ℝ) * ((k : ℝ) ^ 2 - 1) / (4 * (k : ℝ) ^ 2 - 1)

/-- The functional value on the first power sum, the Schur pivot. -/
def pivot (k : ℕ) (c h : ℝ) : ℝ :=
  2 * k * (c ^ 2 + h ^ 2) - (k / 2 : ℝ) * variance k * h ^ 2

/-- The signed hook entries, with partition order `(1), (2), (1,1), (2,1)`
along the first row and then the second row. -/
def hookMatrix (k : ℕ) (c h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![pivot k c h, -((k + 1 : ℝ) * c * pivot k c h + 4 * c * h ^ 2 * (variance k + secondMoment k));
    -((k - 1 : ℝ) * c * pivot k c h + 4 * c * h ^ 2 * (variance k - secondMoment k)),
    ((k : ℝ) ^ 2 - 1) * c ^ 2 * pivot k c h -
      2 * momentGap k * h ^ 2 * (c ^ 2 + h ^ 2 + 4 * c ^ 2)]

/-- The real polynomial in the squared half-width to center ratio. -/
def bracket (k : ℕ) (z : ℝ) : ℝ := -4 * (1 - z) ^ 2 + variance k * z * (1 + z)

/-- The right-hand side of the determinant factorization in equation (17). -/
def factoredDet (k : ℕ) (c z : ℝ) : ℝ := k * momentGap k * c ^ 6 * z * bracket k z

/-- The signed scalar Schur complement scaled by the leading-coefficient ratio. -/
def coefficient (k : ℕ) (c h ratio : ℝ) : ℝ :=
  let q := hookMatrix k c h
  (-ratio) * (q 1 1 - q 0 1 * q 1 0 / q 0 0)

/-- The physical reciprocal interval has endpoints `1 / (d + m)` and `1 / d`. -/
def center (d m : ℝ) : ℝ := (1 / (d + m) + 1 / d) / 2

/-- The half-width of the physical reciprocal interval. -/
def halfWidth (d m : ℝ) : ℝ := (1 / d - 1 / (d + m)) / 2

private theorem denominator_pos {k : ℕ} (hk : 2 ≤ k) : 0 < 4 * (k : ℝ) ^ 2 - 1 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

/-- Equation (17) for the four explicit real hook values. The parameter `ratio`
is the leading-coefficient ratio, and `c, h` are the center and half-width. -/
theorem hook_schur_factorization (k : ℕ) (hk : 2 ≤ k) (c h ratio : ℝ)
    (hh : 0 < h) (hhc : h < c) :
    0 < variance k ∧ 0 < momentGap k ∧ 0 < pivot k c h ∧
      (hookMatrix k c h).det = factoredDet k c (h ^ 2 / c ^ 2) ∧
      coefficient k c h ratio = -ratio * factoredDet k c (h ^ 2 / c ^ 2) / pivot k c h := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : 0 < (k : ℝ) := by linarith
  have hc : 0 < c := hh.trans hhc
  have hd := denominator_pos hk
  have hv : 0 < variance k := by
    unfold variance
    positivity
  have hvlt : variance k < 1 := by
    rw [variance, div_lt_one hd]
    nlinarith
  have hj : 0 < momentGap k := by
    unfold momentGap
    exact div_pos (mul_pos hkpos (by nlinarith)) hd
  have hp : 0 < pivot k c h := by
    have hweight : 0 < 4 - variance k := by linarith
    have hform : pivot k c h = 2 * k * c ^ 2 + (k / 2 : ℝ) * (4 - variance k) * h ^ 2 := by
      unfold pivot
      ring
    rw [hform]
    positivity
  have hgap : secondMoment k - k * variance k = momentGap k := by
    unfold secondMoment variance momentGap
    field_simp [hd.ne']
    ring
  have hmoment : secondMoment k ^ 2 - variance k ^ 2 = k * momentGap k := by
    unfold secondMoment variance momentGap
    rw [div_pow, div_pow, ← sub_div, ← mul_div_assoc,
      div_eq_div_iff (pow_ne_zero 2 hd.ne') hd.ne']
    ring
  have hdet : (hookMatrix k c h).det = factoredDet k c (h ^ 2 / c ^ 2) := by
    rw [Matrix.det_fin_two]
    calc
      _ = -2 * momentGap k * (c ^ 2 + h ^ 2) * h ^ 2 * pivot k c h +
            16 * c ^ 2 * h ^ 4 * (secondMoment k ^ 2 - variance k ^ 2) := by
          simp [hookMatrix]
          linear_combination (8 * c ^ 2 * h ^ 2 * pivot k c h) * hgap
      _ = _ := by
        rw [hmoment]
        unfold pivot factoredDet bracket
        field_simp [hc.ne']
        ring
  refine ⟨hv, hj, hp, hdet, ?_⟩
  rw [← hdet, Matrix.det_fin_two]
  simp only [coefficient]
  have hpivot : hookMatrix k c h 0 0 = pivot k c h := rfl
  rw [hpivot]
  field_simp [hp.ne']

private theorem bracket_root (k : ℕ) (hv : 0 < variance k) :
    ∃ z ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
      (bracket k x = 0 ↔ x = z) ∧ (bracket k x < 0 ↔ x < z) ∧ (0 < bracket k x ↔ z < x) := by
  have hmono : StrictMonoOn (bracket k) (Icc (0 : ℝ) 1) := by
    intro a ha b hb hab
    have hweight : 0 < 4 * (2 - a - b) + variance k * (1 + a + b) := by
      have hsum : 0 ≤ 2 - a - b := by linarith [ha.2, hb.2]
      have hpos : 0 < 1 + a + b := by linarith [ha.1, hb.1]
      positivity
    have hdiff : bracket k b - bracket k a =
        (b - a) * (4 * (2 - a - b) + variance k * (1 + a + b)) := by
      unfold bracket
      ring
    exact sub_pos.mp (hdiff ▸ mul_pos (sub_pos.mpr hab) hweight)
  have hcont : Continuous (bracket k) := by unfold bracket; fun_prop
  have hzero : bracket k 0 < 0 := by norm_num [bracket]
  have hone : 0 < bracket k 1 := by simpa [bracket] using add_pos hv hv
  obtain ⟨z, hz, hroot⟩ :=
    intermediate_value_Icc zero_le_one hcont.continuousOn ⟨hzero.le, hone.le⟩
  have hz' : z ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hz.1 (fun he => hzero.ne (he ▸ hroot)),
      lt_of_le_of_ne hz.2 (fun he => hone.ne' (he ▸ hroot))⟩
  exact ⟨z, hz', fun x hx => by
    simp only [← hroot, hmono.injOn.eq_iff hx hz, hmono.lt_iff_lt hx hz,
      hmono.lt_iff_lt hz hx, iff_self, and_true]⟩

/-- The unique exceptional squared ratio, including the exact sign on each side
for the polynomial and the signed coefficient on the physical reciprocal interval. -/
theorem exceptional_geometry (k : ℕ) (hk : 2 ≤ k) :
    ∃ z ∈ Ioo (0 : ℝ) 1,
      (∀ x ∈ Icc (0 : ℝ) 1,
        (bracket k x = 0 ↔ x = z) ∧ (bracket k x < 0 ↔ x < z) ∧
        (0 < bracket k x ↔ z < x)) ∧
      ∀ d m ratio : ℝ, 0 < d → 0 < m → 0 < ratio →
        let c := center d m
        let h := halfWidth d m
        let x := (m / (2 * d + m)) ^ 2
        h ^ 2 / c ^ 2 = x ∧
          (coefficient k c h ratio = 0 ↔ x = z) ∧
          (0 < coefficient k c h ratio ↔ x < z) ∧
          (coefficient k c h ratio < 0 ↔ z < x) := by
  have hv : 0 < variance k := by
    unfold variance
    exact div_pos (pow_pos (by exact_mod_cast (show 0 < k by omega)) _) (denominator_pos hk)
  obtain ⟨z, hz, hs⟩ := bracket_root k hv
  refine ⟨z, hz, hs, ?_⟩
  intro d m ratio hd hm hr
  dsimp only
  have hdm : 0 < d + m := add_pos hd hm
  have hsum : 0 < 2 * d + m := by positivity
  have hh : 0 < halfWidth d m := by
    unfold halfWidth
    exact div_pos (sub_pos.mpr (one_div_lt_one_div_of_lt hd (lt_add_of_pos_right d hm))) (by norm_num)
  have hhc : halfWidth d m < center d m := by
    unfold halfWidth center
    linarith [one_div_pos.mpr hdm]
  have hchart : halfWidth d m ^ 2 / center d m ^ 2 = (m / (2 * d + m)) ^ 2 := by
    have hc : 0 < center d m := hh.trans hhc
    unfold center at hc
    unfold halfWidth center
    field_simp [hd.ne', hdm.ne', hsum.ne', hc.ne']
    ring
  have hx : 0 < m / (2 * d + m) ∧ m / (2 * d + m) < 1 :=
    ⟨div_pos hm hsum, (div_lt_one hsum).mpr (by linarith)⟩
  have hxs : (m / (2 * d + m)) ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, le_of_lt (by nlinarith [mul_pos hx.1 (sub_pos.mpr hx.2)])⟩
  obtain ⟨_, hj, hp, _, hcoeff⟩ :=
    hook_schur_factorization k hk (center d m) (halfWidth d m) ratio hh hhc
  rw [hchart] at hcoeff
  have hfactor : 0 < ratio * k * momentGap k * center d m ^ 6 * (m / (2 * d + m)) ^ 2 /
      pivot k (center d m) (halfWidth d m) := by
    have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hc := hh.trans hhc
    positivity
  have hsign : coefficient k (center d m) (halfWidth d m) ratio =
      -(ratio * k * momentGap k * center d m ^ 6 * (m / (2 * d + m)) ^ 2 /
        pivot k (center d m) (halfWidth d m)) * bracket k ((m / (2 * d + m)) ^ 2) := by
    rw [hcoeff]
    unfold factoredDet
    ring
  obtain ⟨heq, hneg, hpos⟩ := hs _ hxs
  refine ⟨hchart, ?_, ?_, ?_⟩
  · rw [hsign, mul_eq_zero, or_iff_right (neg_ne_zero.mpr hfactor.ne'), heq]
  · simpa [hsign, neg_mul, mul_neg_iff, hfactor, not_lt_of_gt hfactor] using hneg
  · rw [hsign, neg_mul, neg_lt_zero, mul_pos_iff_of_pos_left hfactor, hpos]

end D5.S3.Analytic.Fourier.CauchyPostCrossoverSchur
