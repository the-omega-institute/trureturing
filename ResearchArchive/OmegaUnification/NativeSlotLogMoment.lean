import NativeSlotMoment
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
namespace NativeSlotLogMoment
open Real MeasureTheory Set NativeSlotMoment
noncomputable section

theorem logMoment : IntegrableOn (fun t => kernel t * log t) (Ioi (0:ℝ)) := by
  have meas : Measurable (fun t => kernel t * log t) := by
    unfold kernel
    fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  apply IntegrableOn.union
  · have h : IntegrableOn (fun t : ℝ => t ^ (-(1/2):ℝ)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -(1/2))).1
    apply Integrable.mono' h meas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have p : 0 < t := ht.1
    have a : |kernel t| ≤ 1/2 := by
      rw [half,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2),abs_pow]
      apply mul_le_of_le_one_right (by norm_num)
      apply pow_le_one₀ (abs_nonneg _)
      rw [abs_div]
      exact div_le_one_of_le₀ abs_sin_le_abs (abs_nonneg _)
    have b := Real.log_le_rpow_div (inv_nonneg.mpr p.le) (by norm_num : (0:ℝ)<1/2)
    rw [log_inv,Real.inv_rpow p.le,← Real.rpow_neg p.le] at b
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonpos (log_nonpos p.le ht.2)]
    exact (mul_le_mul_of_nonneg_right a (neg_nonneg.mpr (log_nonpos p.le ht.2))).trans
      (by linarith)
  · have h := integrableOn_Ioi_rpow_of_lt (by norm_num : (1/2:ℝ)-2 < -1) zero_lt_one
    apply Integrable.mono' (h.const_mul (4:ℝ)) meas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have p := zero_lt_one.trans (show 1 < t from ht)
    have a : |kernel t| ≤ 2/t^2 := by
      unfold kernel
      rw [abs_div,abs_of_nonneg (sq_nonneg t),abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
      exact div_le_div_of_nonneg_right (by linarith [neg_one_le_cos t]) (sq_nonneg _)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (log_nonneg (le_of_lt ht))]
    refine (mul_le_mul a (Real.log_le_rpow_div p.le (by norm_num : (0:ℝ)<1/2))
      (log_nonneg (le_of_lt ht)) (by positivity)).trans ?_
    rw [Real.rpow_sub p,Real.rpow_two]
    exact le_of_eq (by ring)

theorem exactShift (x : ℝ) (hx : 0 < x) :
    (∫ t in Ioi (0:ℝ), kernel t * (log (t/x) - log (2*π))/(2*π)) =
    (∫ t in Ioi (0:ℝ), kernel t * log t)/(2*π) +
    (log (1/x)-log (2*π))/4 :=
  NativeSlotMoment.shift x hx logMoment

#print axioms exactShift
#print axioms logMoment
end
end NativeSlotLogMoment
