/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Operator/Regularity
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Regularity. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Theorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Interval
namespace Pineda42339

/-- An absolutely continuous representative with a continuous almost-everywhere
derivative has that derivative on the entire closed interval, including traces. -/
theorem closed_interval_derivative_of_ac {L : ℝ} (hL : 0 ≤ L) {u d : ℝ → ℝ}
    (hu : AbsolutelyContinuousOnInterval u 0 L)
    (hd : ContinuousOn d (Icc 0 L))
    (he : deriv u =ᵐ[volume.restrict (Icc 0 L)] d) :
    ∀ t ∈ Icc 0 L, HasDerivWithinAt u (d t) (Icc 0 L) t := by
  let D (t : ℝ) := d (projIcc 0 L hL t)
  have hD : Continuous D := hd.domRestrict.comp (continuous_projIcc (h := hL))
  have hDeq (t : ℝ) (ht : t ∈ Icc 0 L) : D t = d t := by
    change d ((projIcc 0 L hL t : Icc 0 L) : ℝ) = d t
    rw [coe_projIcc, min_eq_right ht.2, max_eq_right ht.1]
  have hFund (t : ℝ) (ht : t ∈ Icc 0 L) : u t = u 0 + ∫ x in (0:ℝ)..t, D x := by
    have hsub : uIcc 0 t ⊆ uIcc 0 L := by
      rw [uIcc_of_le ht.1, uIcc_of_le hL]
      exact Icc_subset_Icc_right ht.2
    have hft := (hu.mono hsub).integral_deriv_eq_sub
    have hh : (∫ x in (0:ℝ)..t, deriv u x) = ∫ x in (0:ℝ)..t, D x := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [ae_imp_of_ae_restrict he] with x hx hx'
      have hx'' : x ∈ Icc 0 L := by
        rw [← uIcc_of_le hL]
        exact hsub (uIoc_subset_uIcc hx')
      exact (hx hx'').trans (hDeq x hx'').symm
    rw [← hh,hft]
    ring
  intro t ht
  have hh := intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable 0 t)
    hD.stronglyMeasurable.stronglyMeasurableAtFilter hD.continuousAt
  have hh' := (hh.const_add (u 0)).hasDerivWithinAt.congr_of_mem hFund ht
  rwa [hDeq t ht] at hh'

/-- The one-dimensional regularity step for an a.e. second-order eigen-equation. -/
theorem closed_interval_eigen_derivatives {L ev : ℝ} (hL : 0 ≤ L) {u d : ℝ → ℝ}
    (hu : AbsolutelyContinuousOnInterval u 0 L) (hd : AbsolutelyContinuousOnInterval d 0 L)
    (h₁ : deriv u =ᵐ[volume.restrict (Icc 0 L)] d)
    (h₂ : deriv d =ᵐ[volume.restrict (Icc 0 L)] fun t => -ev * u t) :
    (∀ t ∈ Icc 0 L, HasDerivWithinAt u (d t) (Icc 0 L) t) ∧
    (∀ t ∈ Icc 0 L, HasDerivWithinAt d (-ev * u t) (Icc 0 L) t) := by
  rw [← uIcc_of_le hL] at h₁ h₂ ⊢
  rw [uIcc_of_le hL] at h₁ h₂ ⊢
  have hu' : ContinuousOn u (Icc 0 L) := by simpa only [uIcc_of_le hL] using hu.continuousOn
  have hd' : ContinuousOn d (Icc 0 L) := by simpa only [uIcc_of_le hL] using hd.continuousOn
  exact ⟨closed_interval_derivative_of_ac hL hu hd' h₁,
    closed_interval_derivative_of_ac hL hd (continuousOn_const.mul hu') h₂⟩

end Pineda42339
