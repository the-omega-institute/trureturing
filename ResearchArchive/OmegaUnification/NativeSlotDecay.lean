import NativeSlotHalfPeriods
namespace NativeSlotDecay
open Real Filter NativeSlotTail NativeSlotProfileLimit NativeSlotProfileIntegral NativeSlotProfileODE
open scoped Topology
noncomputable section

def barrier (s x : ℝ) := s*Q x + C*(1+s*sin x)/x^2

theorem derivB (s x : ℝ) (p : 0 < x) :
    HasDerivAt (barrier s) (-2*C*(1+s*sin x)/x^3) x := by
  have h := ((NativeSlotProfileODE.derivative x p).const_mul s).add
    (((((hasDerivAt_sin x).const_mul s).const_add 1).const_mul C).div
      ((hasDerivAt_id' x).pow 2) (by change x^2 ≠ 0; positivity))
  convert h using 1
  · rfl
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem signBound (s x : ℝ) (hs : |s| ≤ 1) :
    0 ≤ 1+s*sin x ∧ 1+s*sin x ≤ 2 := by
  have h : |s*sin x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (abs_sin_le_one _)
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]

theorem endB (s : ℝ) (hs : |s| ≤ 1) : Tendsto (barrier s) atTop (𝓝 0) := by
  have cp : 0 < C := by unfold C; positivity
  have t : Tendsto (fun x : ℝ => C*(1+s*sin x)/x^2) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ ((tendsto_const_nhds (x := C*2)).div_atTop
      (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)))
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact div_nonneg (mul_nonneg cp.le (signBound s x hs).1) (sq_nonneg x)
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (signBound s x hs).2 cp.le)
      (sq_nonneg x)
  have k := (vanish.const_mul s).add t
  rw [mul_zero, zero_add] at k
  exact k

theorem positiveB (s x : ℝ) (p : 0 < x) (hs : |s| ≤ 1) : 0 ≤ barrier s x := by
  apply le_of_tendsto (endB s hs)
  filter_upwards [eventually_gt_atTop x] with y hy
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope (barrier s)
    (fun t => -2*C*(1+s*sin t)/t^3) hy
    (fun t ht => (derivB s t (p.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => derivB s t (p.trans ht.1))
  have cp : 0 < C := by unfold C; positivity
  have h := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (show -2*C ≤ 0 by linarith) (signBound s u hs).1)
    (pow_nonneg (p.trans hu.1).le 3)
  rw [e,div_le_iff₀ (sub_pos.mpr hy)] at h
  linarith

theorem phaseBound (x : ℝ) (p : 0 < x) : |x*profile x+C*sin x| ≤ C := by
  have h := positiveB 1 x p (by norm_num)
  have k := positiveB (-1) x p (by norm_num)
  unfold barrier Q at h k
  field_simp at h k
  rw [abs_le]
  constructor <;> linarith

theorem decay (x : ℝ) (p : 0 < x) : |profile x| ≤ 2*C/x := by
  have cp : 0 < C := by unfold C; positivity
  obtain ⟨h,k⟩ := abs_le.mp (phaseBound x p)
  have a := mul_le_mul_of_nonneg_left (sin_le_one x) cp.le
  have b := mul_le_mul_of_nonneg_left (neg_one_le_sin x) cp.le
  rw [le_div_iff₀ p, mul_comm, ← abs_of_pos p, ← abs_mul, abs_of_pos p, abs_le]
  constructor <;> linarith

theorem limit : Tendsto profile atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ ((tendsto_const_nhds (x := 2*C)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact decay x hx

#print axioms phaseBound
#print axioms decay
#print axioms limit

end
end NativeSlotDecay
