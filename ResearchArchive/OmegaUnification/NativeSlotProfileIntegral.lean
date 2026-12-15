import NativeSlotProfileODE
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
namespace NativeSlotProfileIntegral
open Real Filter NativeSlotTail NativeSlotProfile NativeSlotProfileLimit NativeSlotProfileODE
open MeasureTheory Set
open scoped Topology
noncomputable section

theorem bounded (x : ℝ) : |profile x| ≤ C := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := (NativeSlotWave.far 1 one_pos).comp t
  rw [div_one] at h
  apply le_of_tendsto_of_tendsto (moving _ (fun _ => x) x t tendsto_const_nhds).abs h
  filter_upwards [t.eventually (eventually_gt_atTop 1)] with n p
  exact tailBound _ _ _ p

theorem vanish : Tendsto Q atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ ((tendsto_const_nhds (x := C)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with x p
  rw [Q,norm_eq_abs,abs_div,abs_of_pos p]
  exact div_le_div_of_nonneg_right (bounded x) p.le

theorem integrable (x : ℝ) (p : 0 < x) :
    IntegrableOn (fun t : ℝ => cos t / t^2) (Ioi x) := by
  apply Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) p)
  · exact (by fun_prop : Measurable (fun t : ℝ => cos t / t^2)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h : 0 < t := p.trans ht
  rw [norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < t^2),Real.rpow_neg h.le,
    Real.rpow_two,← one_div]
  exact div_le_div_of_nonneg_right (abs_cos_le_one _) (by positivity)

theorem formula (x : ℝ) (p : 0 < x) :
    profile x = x*C*(∫ t in Ioi x, cos t / t^2) := by
  have h (t : ℝ) (ht : t ∈ Ici x) :
      HasDerivAt Q (-C * (cos t / t^2)) t := by
    rw [show -C * (cos t / t^2) = cos t * (-C/t^2) by ring]
    exact NativeSlotProfileODE.derivative t (p.trans_le ht)
  have g := integral_Ioi_of_hasDerivAt_of_tendsto' h ((integrable x p).const_mul (-C)) vanish
  rw [integral_const_mul,zero_sub,Q] at g
  field_simp at g
  linarith

#print axioms bounded
#print axioms vanish
#print axioms formula
end
end NativeSlotProfileIntegral
