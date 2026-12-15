import NativeSlotLogMoment
import NativeSlotDensity
namespace NativeSlotHeight
open Real MeasureTheory Set Filter NativeSlotMoment NativeSlotLogMoment NativeSlotDensity
open scoped Topology
noncomputable section

def constantTerm := log (2*π)/4 - (∫ t in Ioi (0:ℝ), kernel t * log t)/(2*π)

def profile (x t : ℝ) := density t * ((1-cos (x*t))/t^2)

theorem height (x : ℝ) (hx : 0 < x) :
    (∫ t in Ioi (0:ℝ), profile x t) = x*(log (1/x)/4-constantTerm) := by
  let g := fun t => kernel t * (log (t/x)-log (2*π))/(2*π)
  have h : profile x = fun t => x^2 * g (x*t) := by
    funext t
    unfold profile density g kernel
    rw [mul_div_cancel_left₀ _ hx.ne']
    by_cases ht : t = 0
    · simp [ht]
    field_simp
  rw [h,integral_const_mul,integral_comp_mul_left_Ioi g 0 hx,mul_zero,smul_eq_mul]
  unfold g constantTerm
  rw [exactShift x hx]
  field_simp
  ring

theorem transfer (S : ℝ → ℝ) (Z : ℝ)
    (h : Tendsto (fun x => (Z-S x-(∫ t in Ioi (0:ℝ), profile x t))/x)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun x => (S x-Z)/x + log (1/x)/4) (𝓝[>] 0) (𝓝 constantTerm) := by
  have r := h.const_sub constantTerm
  rw [sub_zero] at r
  apply r.congr'
  filter_upwards [self_mem_nhdsWithin] with x p
  have a : 0 < x := p
  rw [height x a]
  field_simp
  ring

theorem correction (x t : ℝ) (ht : 0 < t) :
    |(1-cos (x*t))/t^2 - (1-cos (x*t))/(t^2+1/4)| ≤ x^2/8/(t^2+1/4) := by
  have h : 1-cos (x*t) ≤ (x*t)^2/2 := by
    have r := Real.cos_two_mul_eq_one_sub (x*t/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at r
    have a := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := x*t/2)) 2
    rw [sq_abs,sq_abs] at a
    nlinarith
  rw [abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_left
    (sub_nonneg.mpr (cos_le_one _)) (by positivity) (by linarith)))]
  field_simp
  nlinarith

theorem finiteCorrection (x T : ℝ) :
    |∑ ρ ∈ (Zeta23.zerosIn_finite 0 T).toFinset, (Zeta23.zeroMult ρ : ℝ) *
      ((1-cos (x*ρ.im))/ρ.im^2 - (1-cos (x*ρ.im))/(ρ.im^2+1/4))| ≤
    x^2/8 * ∑ ρ ∈ (Zeta23.zerosIn_finite 0 T).toFinset,
      (Zeta23.zeroMult ρ : ℝ)/(ρ.im^2+1/4) := by
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro ρ hr
  simp only [Set.Finite.mem_toFinset,Zeta23.zerosIn,Set.mem_ofPred_eq] at hr
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (correction x ρ.im hr.2.1) (Nat.cast_nonneg _)).trans ?_
  exact le_of_eq (by ring)

#print axioms correction
#print axioms finiteCorrection
#print axioms height
#print axioms transfer
end
end NativeSlotHeight
