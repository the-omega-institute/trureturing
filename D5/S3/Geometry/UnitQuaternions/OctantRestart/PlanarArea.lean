/- GID: D5/S3/Geometry/UnitQuaternions/OctantRestart/PlanarArea
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Coordinate area scales quadratically on caps and has the cubic projective Jacobian under a corner return. -/

import D5.S3.Geometry.UnitQuaternions.OctantRestart.Coordinates
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Basis.Fin

/-!
Coordinate area scales quadratically on caps and has the cubic projective Jacobian under a corner return.

The author derives the area and restart laws in the research comment associated with
formalization request #1598.
-/

open Set MeasureTheory
open scoped Pointwise

namespace D5.S3.Geometry.UnitQuaternions.OctantRestart

private abbrev sumFstSnd : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ

private def denominator (n : ℕ) (z : ℝ × ℝ) : ℝ :=
  1 + (n : ℝ) * (z.1 + z.2)

private noncomputable def cornerDifferential (n : ℕ) (z : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let d := denominator n z
  let row₁ := d⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ
    - ((n : ℝ) * z.1 / d^2) • sumFstSnd
  let row₂ := d⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ
    - ((n : ℝ) * z.2 / d^2) • sumFstSnd
  row₁.prod row₂

private theorem hasFDerivAt_cornerCoordinates (n : ℕ) (z : ℝ × ℝ)
    (hd : denominator n z ≠ 0) :
    HasFDerivAt (cornerCoordinates n) (cornerDifferential n z) z := by
  have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := z)
  have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := z)
  have hdenom : HasFDerivAt (denominator n) ((n : ℝ) • sumFstSnd) z := by
    exact ((h₁.add h₂).const_smul (n : ℝ)).const_add 1
  have hInv := (hasFDerivAt_inv hd).comp z hdenom
  have h := (h₁.mul hInv).prodMk (h₂.mul hInv)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
  · ext <;>
      simp [cornerDifferential, sumFstSnd, ContinuousLinearMap.toSpanSingleton_apply] <;>
      field_simp <;> ring
  · intro x
    ext <;> simp [cornerCoordinates, denominator, div_eq_mul_inv]

private theorem cornerDifferential_det (n : ℕ) (z : ℝ × ℝ)
    (hd : denominator n z ≠ 0) :
    (cornerDifferential n z).det = (denominator n z)⁻¹ ^ 3 := by
  change LinearMap.det (cornerDifferential n z).toLinearMap = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd_repr, cornerDifferential,
    sumFstSnd]
  field_simp
  unfold denominator
  ring

private theorem denominator_pos (n : ℕ) {z : ℝ × ℝ} (hu : 0 ≤ z.1) (hv : 0 ≤ z.2) :
    0 < denominator n z := by
  unfold denominator
  positivity

private theorem cornerCoordinates_injOn (n : ℕ) :
    InjOn (cornerCoordinates n) {z | 0 ≤ z.1 ∧ 0 ≤ z.2} := by
  intro z hz w hw he
  have hd := (denominator_pos n hz.1 hz.2).ne'
  have hd' := (denominator_pos n hw.1 hw.2).ne'
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  change z.1 / denominator n z = w.1 / denominator n w at h₁
  change z.2 / denominator n z = w.2 / denominator n w at h₂
  have hsum := congrArg₂ (· + ·) h₁ h₂
  rw [← add_div, ← add_div] at hsum
  have hm := (div_eq_div_iff hd hd').mp hsum
  have hcoords : z.1 + z.2 = w.1 + w.2 := by
    unfold denominator at hm
    linarith only [show
      ((z.1 + z.2) * (1 + (n : ℝ) * (w.1 + w.2)) -
        (w.1 + w.2) * (1 + (n : ℝ) * (z.1 + z.2))) =
        (z.1 + z.2) - (w.1 + w.2) by ring, hm]
  have hdeq : denominator n z = denominator n w := by simp [denominator, hcoords]
  rw [← hdeq] at h₁ h₂
  rw [div_eq_div_iff hd hd] at h₁ h₂
  exact Prod.ext (mul_right_cancel₀ hd h₁) (mul_right_cancel₀ hd h₂)

noncomputable def planarArea : Measure (ℝ × ℝ) :=
  (Module.Basis.finTwoProd ℝ).addHaar

instance : planarArea.IsAddHaarMeasure := by
  unfold planarArea
  infer_instance

theorem integral_corner_image_density (n : ℕ) {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) (hsub : s ⊆ {z | 0 ≤ z.1 ∧ 0 ≤ z.2}) :
    (planarArea (cornerCoordinates n '' s)).toReal =
      ∫ z in s, (1 + (n : ℝ) * (z.1 + z.2))⁻¹ ^ 3 ∂planarArea := by
  have hD (z : ℝ × ℝ) (hz : z ∈ s) :
      HasFDerivWithinAt (cornerCoordinates n) (cornerDifferential n z) s z :=
    (hasFDerivAt_cornerCoordinates n z
      (denominator_pos n (hsub hz).1 (hsub hz).2).ne').hasFDerivWithinAt
  have h :=
    integral_image_eq_integral_abs_det_fderiv_smul planarArea hs hD
      ((cornerCoordinates_injOn n).mono hsub) (fun _ => (1 : ℝ))
  simpa only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul,
    mul_one, denominator] using h.trans (setIntegral_congr_fun hs fun z hz => by
      rw [smul_eq_mul, mul_one,
        cornerDifferential_det n z (denominator_pos n (hsub hz).1 (hsub hz).2).ne',
        abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (denominator_pos n (hsub hz).1 (hsub hz).2).le) 3)]
      rfl)

theorem isClosed_planarCap (a : ℝ) : IsClosed (planarCap a) :=
  ((isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const)))

private theorem planarCap_eq_smul (a : ℝ) (ha : 0 ≤ a) :
    planarCap a = a • planarCap 1 := by
  apply Subset.antisymm
  · intro z hz
    rcases eq_or_lt_of_le ha with rfl | hpos
    · have h₁ : z.1 = 0 := by linarith only [hz.1, hz.2.1, hz.2.2]
      have h₂ : z.2 = 0 := by linarith only [hz.1, hz.2.1, hz.2.2]
      exact ⟨(0, 0), ⟨le_rfl, le_rfl, by norm_num⟩,
        Prod.ext (by simpa using h₁.symm) (by simpa using h₂.symm)⟩
    · refine ⟨(z.1 / a, z.2 / a), ⟨div_nonneg hz.1 ha, div_nonneg hz.2.1 ha, ?_⟩, ?_⟩
      · change z.1 / a + z.2 / a ≤ 1
        rw [← add_div, div_le_iff₀ hpos, one_mul]
        exact hz.2.2
      · apply Prod.ext
        · change a * (z.1 / a) = z.1
          field_simp
        · change a * (z.2 / a) = z.2
          field_simp
  · rintro z ⟨q, hq, rfl⟩
    refine ⟨mul_nonneg ha hq.1, mul_nonneg ha hq.2.1, ?_⟩
    change a*q.1 + a*q.2 ≤ a
    simpa [mul_add] using mul_le_mul_of_nonneg_left hq.2.2 ha

theorem volume_planarCap (a : ℝ) (ha : 0 ≤ a) :
    planarArea (planarCap a) = ENNReal.ofReal (a^2) * planarArea (planarCap 1) := by
  rw [planarCap_eq_smul a ha, Measure.addHaar_smul_of_nonneg planarArea ha]
  simp [Module.finrank_prod]

theorem volume_planarCap_unit_pos : 0 < planarArea (planarCap 1) := by
  have hine : (Ioo (0 : ℝ) (1/2) ×ˢ Ioo (0 : ℝ) (1/2)) ⊆ planarCap 1 := by
    intro z hz
    refine ⟨hz.1.1.le, hz.2.1.le, ?_⟩
    linarith only [hz.1.2, hz.2.2]
  have hopen : IsOpen (Ioo (0 : ℝ) (1/2) ×ˢ Ioo (0 : ℝ) (1/2)) :=
    isOpen_Ioo.prod isOpen_Ioo
  have hne : (Ioo (0 : ℝ) (1/2) ×ˢ Ioo (0 : ℝ) (1/2)).Nonempty :=
    ⟨(1/4, 1/4), by norm_num⟩
  exact (hopen.measure_pos planarArea hne).trans_le (measure_mono hine)

theorem isCompact_planarCap_unit : IsCompact (planarCap 1) := by
  have hins : planarCap 1 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    intro z hz
    exact ⟨⟨hz.1, by linarith only [hz.2.1, hz.2.2]⟩,
      ⟨hz.2.1, by linarith only [hz.1, hz.2.2]⟩⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_planarCap 1) hins

theorem volume_planarCap_unit_lt_top : planarArea (planarCap 1) < ⊤ :=
  isCompact_planarCap_unit.measure_lt_top

end D5.S3.Geometry.UnitQuaternions.OctantRestart
