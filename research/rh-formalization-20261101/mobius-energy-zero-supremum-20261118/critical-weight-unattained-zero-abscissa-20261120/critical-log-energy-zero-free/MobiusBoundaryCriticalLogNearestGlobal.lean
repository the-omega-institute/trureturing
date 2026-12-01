import D5.S3.Weil.ZetaPntBounds.MobiusBoundaryCriticalLogNearestIntegral
import D5.S3.Weil.ZetaPntBounds.MobiusDyadicLogEnergyNonvanishing
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Critical logarithmic Möbius energy controls the weighted inverse distance
to the `m`th actual zeta zero on the entire boundary line, with cap `1`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex MeasureTheory Set
open scoped ENNReal

namespace D5.S3.Weil.ZetaPntBounds.MobiusBoundaryCriticalLogNearestGlobal

open D5.S3.Weil.Mertens.MobiusDyadicEnergy (mobiusDyadicDifference)
open D5.S3.Weil.ZetaPntBounds.MobiusBoundaryClusterExclusion (boundaryPoint)
open D5.S3.Weil.ZetaPntBounds.MobiusBoundaryNearestZetaDivisor
  (nearestZeroDistance cappedDistance_nonneg cappedDistance_le_cap cappedDistance_mono_cap
    lipschitzWith_nearestZeroDistance le_analyticOrderAt_of_nearestZeroDistance_eq_zero)
open D5.S3.Weil.ZetaPntBounds.MobiusBoundaryCriticalLogNearestIntegral
  (lintegral_inverse_nearestZeroDistance_le_of_criticalLogEnergy)
open D5.S3.Weil.ZetaPntBounds.MobiusDyadicBoundary
  (not_integrableOn_mobiusDyadicLogEnergy_of_zetaOrder)
open D5.S3.Weil.ZetaPntBounds.MobiusDyadicLogEnergyNonvanishing
  (riemannZeta_ne_zero_on_openHalfPlane_of_mobiusDyadicLogEnergy)
open D5.S3.Weil.ZetaPntBounds.MobiusDyadicUnitWeightParseval (measurable_unitWeight_difference)
open Zeta23 (analyticOrderAt_riemannZeta_ne_top)

/-- Finite critical energy excludes vanishing `m`th distance at every boundary height. -/
theorem nearestZeroDistance_pos_of_criticalLogEnergy
    {m : ℕ} {R θ T : ℝ} (hR : 0 < R) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hm : 1 ≤ m)
    (hEnergy : (∫⁻ x : ℝ in Ioi 1, ENNReal.ofReal
      (mobiusDyadicDifference x ^ 2 * x ^ (1 - 2 * θ) *
        (1 + Real.log x) ^ (-(2 * (m : ℝ) - 1)))) < ∞) :
    0 < nearestZeroDistance m R θ T := by
  let ρ := boundaryPoint θ T
  have hre : ρ.re = θ := by simp [ρ, boundaryPoint, Complex.mul_re]
  have hρ₀ : 0 < ρ.re := hre.symm ▸ hθ₀
  have hρ₁ : ρ.re < 1 := hre.symm ▸ hθ₁
  have hρne : ρ ≠ 1 := by
    intro h
    have heq : θ = 1 := by simpa only [h, Complex.one_re] using hre.symm
    exact hθ₁.ne heq
  refine lt_of_le_of_ne (cappedDistance_nonneg m hR.le ρ) ?_
  intro hzero
  have horder := le_analyticOrderAt_of_nearestZeroDistance_eq_zero hR hρne hzero.symm
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (analyticOrderAt_riemannZeta_ne_top hρne)
  have hmn : m ≤ n := ENat.natCast_le_natCast.mp (horder.trans_eq hn.symm)
  let k := n - 1
  have hkn : k + 1 = n := by dsimp only [k]; omega
  have horder' : analyticOrderAt riemannZeta ρ = ((k + 1 : ℕ) : ℕ∞) := by rw [hkn, hn]
  let p := 2 * (m : ℝ) - 1
  have hp : p ≤ 2 * (k : ℝ) + 1 := by
    have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    have hkn' : (k : ℝ) + 1 = (n : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun j : ℕ ↦ (j : ℝ)) hkn
    dsimp only [p]
    linarith only [hmn', hkn']
  let E (x : ℝ) := mobiusDyadicDifference x ^ 2 * x ^ (1 - 2 * θ) *
    (1 + Real.log x) ^ (-p)
  have hEm : Measurable E :=
    ((measurable_unitWeight_difference.pow_const (2 : ℕ)).mul
      (measurable_id.pow_const (1 - 2 * θ))).mul
        ((measurable_const.add Real.measurable_log).pow_const (-p))
  have hEnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi 1)] E := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1 : ℝ)))] with x hx
    have hx' : 1 < x := hx
    have hx₀ : 0 < x := zero_lt_one.trans hx'
    have hb : 0 ≤ 1 + Real.log x := by linarith only [Real.log_pos hx']
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx₀.le _))
      (Real.rpow_nonneg hb _)
  have hInt : IntegrableOn E (Ioi 1) :=
    ⟨hEm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hEnn).mpr hEnergy⟩
  apply not_integrableOn_mobiusDyadicLogEnergy_of_zetaOrder hρ₀ hρ₁ horder' hp
  simpa only [hre, E] using hInt

/-- At the critical logarithmic power `2 * m - 1`, the weighted extended inverse
of the cap-`1` nearest-zero distance has finite mass on the whole real height axis. -/
theorem lintegral_inverse_nearestZeroDistance_one_lt_top_of_criticalLogEnergy
    {θ ε : ℝ} {m : ℕ} (hθhalf : 1 / 2 < θ) (hθone : θ < 1)
    (hm : 1 ≤ m) (hε : 0 < ε)
    (hEnergy : (∫⁻ x : ℝ in Ioi 1, ENNReal.ofReal
      (mobiusDyadicDifference x ^ 2 * x ^ (1 - 2 * θ) *
        (1 + Real.log x) ^ (-(2 * (m : ℝ) - 1)))) < ∞) :
    (∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ (-(2 + 2 * ε))) *
      (ENNReal.ofReal (nearestZeroDistance m 1 θ t))⁻¹) < ∞ := by
  have hRight := riemannZeta_ne_zero_on_openHalfPlane_of_mobiusDyadicLogEnergy hθone hEnergy
  obtain ⟨R, H, _, hR, hstrip, hH, _, hmass⟩ :=
    lintegral_inverse_nearestZeroDistance_le_of_criticalLogEnergy
      hθhalf hθone hm hε hRight hEnergy
  have hRone : R < 1 := by linarith only [hstrip, hθhalf]
  have hθ₀ : 0 < θ := by linarith only [hθhalf]
  let r := nearestZeroDistance m 1 θ
  let w (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((1 + |t|) ^ (-(2 + 2 * ε)))
  let F (t : ℝ) : ℝ≥0∞ := w t * (ENNReal.ofReal (r t))⁻¹
  let C : ℝ≥0∞ := (ENNReal.ofReal R)⁻¹
  let A (t : ℝ) : ℝ≥0∞ := w t *
    ((ENNReal.ofReal (nearestZeroDistance m R θ t))⁻¹ - C)
  let S : Set ℝ := {t | H ≤ |t|}
  let J : Set ℝ := Icc (-H) H
  have hw : Measurable w :=
    ((measurable_const.add measurable_id.abs).pow_const (-(2 + 2 * ε))).ennreal_ofReal
  have hweight : (∫⁻ t : ℝ, w t) < ∞ := by
    have hdim : (Module.finrank ℝ ℝ : ℝ) < 2 + 2 * ε := by
      rw [Module.finrank_self, Nat.cast_one]
      linarith only [hε]
    simpa only [w, Real.norm_eq_abs] using
      (finite_integral_one_add_norm (μ := (volume : Measure ℝ)) hdim)
  have hscaled (B : ℝ≥0∞) (hB : B < ∞) (s : Set ℝ) :
      (∫⁻ t in s, w t * B) < ∞ := by
    refine (setLIntegral_le_lintegral s (fun t ↦ w t * B)).trans_lt ?_
    rw [lintegral_mul_const B hw]
    exact ENNReal.mul_lt_top hweight hB
  have hpos (t : ℝ) : 0 < r t :=
    nearestZeroDistance_pos_of_criticalLogEnergy zero_lt_one hθ₀ hθone hm hEnergy
  have hJne : J.Nonempty := nonempty_Icc.mpr (by linarith only [hH])
  obtain ⟨t₀, _, hmin⟩ := (isCompact_Icc (a := -H) (b := H)).exists_isMinOn hJne
    (lipschitzWith_nearestZeroDistance m 1 θ).continuous.continuousOn
  have hminInv : (ENNReal.ofReal (r t₀))⁻¹ < ∞ :=
    ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (hpos t₀))
  have hcompact : (∫⁻ t in J, F t) < ∞ := by
    calc
      (∫⁻ t in J, F t) ≤ ∫⁻ t in J, w t * (ENNReal.ofReal (r t₀))⁻¹ := by
        apply setLIntegral_mono' measurableSet_Icc
        intro t ht
        change w t * (ENNReal.ofReal (r t))⁻¹ ≤ w t * (ENNReal.ofReal (r t₀))⁻¹
        have hInv : (ENNReal.ofReal (r t))⁻¹ ≤ (ENNReal.ofReal (r t₀))⁻¹ :=
          ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (isMinOn_iff.mp hmin t ht))
        gcongr
      _ < ∞ := hscaled _ hminInv J
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_id.abs
  have hC : C < ∞ := ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hR)
  have hA : (∫⁻ t in S, A t) < ∞ := (hmass H le_rfl).2
  have htail : (∫⁻ t in S, F t) < ∞ := by
    calc
      (∫⁻ t in S, F t) ≤ ∫⁻ t in S, (A t + w t * C) := by
        apply setLIntegral_mono' hS
        intro t _
        let rR := nearestZeroDistance m R θ t
        have hcap : rR ≤ R := cappedDistance_le_cap m R (boundaryPoint θ t)
        have hcomp : rR ≤ r t := cappedDistance_mono_cap m (boundaryPoint θ t) hRone.le
        have hsub : (ENNReal.ofReal rR)⁻¹ - C + C = (ENNReal.ofReal rR)⁻¹ :=
          tsub_add_cancel_of_le (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hcap))
        change w t * (ENNReal.ofReal (r t))⁻¹ ≤
          w t * ((ENNReal.ofReal rR)⁻¹ - C) + w t * C
        rw [← mul_add, hsub]
        have hInv : (ENNReal.ofReal (r t))⁻¹ ≤ (ENNReal.ofReal rR)⁻¹ :=
          ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hcomp)
        gcongr
      _ = (∫⁻ t in S, A t) + ∫⁻ t in S, w t * C :=
        lintegral_add_right A (hw.mul measurable_const)
      _ < ∞ := ENNReal.add_lt_top.mpr ⟨hA, hscaled C hC S⟩
  have hcover : J ∪ S = univ := by
    apply eq_univ_of_forall
    intro t
    by_cases ht : H ≤ |t|
    · exact Or.inr ht
    · exact Or.inl (abs_le.mp (le_of_lt (lt_of_not_ge ht)))
  change (∫⁻ t : ℝ, F t) < ∞
  calc
    (∫⁻ t : ℝ, F t) = ∫⁻ t in J ∪ S, F t := by rw [hcover, Measure.restrict_univ]
    _ ≤ (∫⁻ t in J, F t) + ∫⁻ t in S, F t := lintegral_union_le F J S
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨hcompact, htail⟩

end D5.S3.Weil.ZetaPntBounds.MobiusBoundaryCriticalLogNearestGlobal
