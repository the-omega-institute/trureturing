import D5.S3.Weil.ZeroData.CumulativeRiemannVonMangoldt
namespace NativeSlotShell
open Real Filter D5.S3.Weil.ZeroData.CumulativeRiemannVonMangoldt
noncomputable section

theorem count (b : ℝ) (hb : 1 ≤ b) :
    Tendsto (fun T : ℝ => (Zeta23.Ncount T (b*T) : ℝ)/(T*log T))
      atTop (nhds ((b-1)/(2*π))) := by
  have p := zero_lt_one.trans_le hb
  have h := cumulative_count_asymptotic
  simp only [Zeta23.zetaZeroConfig_N] at h
  have r := h.comp (tendsto_id.const_mul_atTop p)
  have u := ((tendsto_const_nhds (x := log b)).div_atTop Real.tendsto_log_atTop).add_const 1
  have t := ((r.mul u).const_mul b).sub h
  rw [show b * (1/(2*π)*(0+1)) - 1/(2*π) = (b-1)/(2*π) by ring] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 1] with T ht
  have d := zero_lt_one.trans ht
  have e := le_mul_of_one_le_left d.le hb
  have l := log_pos ht
  have m := log_pos (ht.trans_le e)
  simp only [Function.comp_apply,id_eq,Zeta23.Ncount_add d.le e,Nat.cast_add]
  field_simp
  rw [log_mul p.ne' d.ne']
  ring

def mass (T U : ℝ) :=
  ∑ ρ ∈ (Zeta23.zerosIn_finite T U).toFinset,
    (Zeta23.zeroMult ρ : ℝ)/(ρ.im^2+1/4)

theorem bounds (T U : ℝ) (h : 0 ≤ T) :
    (Zeta23.Ncount T U : ℝ)/(U^2+1/4) ≤ mass T U ∧
    mass T U ≤ (Zeta23.Ncount T U : ℝ)/(T^2+1/4) := by
  classical
  rw [Zeta23.Ncount, finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T U),
    Nat.cast_sum,Finset.sum_div,Finset.sum_div]
  constructor <;> apply Finset.sum_le_sum <;> intro ρ hr <;>
    simp only [Set.Finite.mem_toFinset,Zeta23.zerosIn,Set.mem_ofPred_eq] at hr
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add_left (pow_le_pow_left₀ (h.trans hr.2.1.le) hr.2.2 2) _)
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add_left (pow_le_pow_left₀ h hr.2.1.le 2) _)

def edge (b a T : ℝ) :=
  (Zeta23.Ncount T (b*T) : ℝ)/((a*T)^2+1/4)*T/log T

theorem edgeLimit (b a : ℝ) (hb : 1 ≤ b) (ha : 0 < a) :
    Tendsto (edge b a) atTop (nhds ((b-1)/(2*π)/a^2)) := by
  have h := ((tendsto_const_nhds (x := (1:ℝ)/4)).div_atTop
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0) (α := ℝ))).const_add (a^2)
  rw [add_zero] at h
  apply ((count b hb).div h (by positivity)).congr'
  filter_upwards [eventually_gt_atTop 1] with T t
  have p := zero_lt_one.trans t
  have l := log_pos t
  simp only [Pi.div_apply,edge]
  field_simp

theorem sandwich (b T : ℝ) (ht : 1 < T) :
    edge b b T ≤ mass T (b*T)*T/log T ∧ mass T (b*T)*T/log T ≤ edge b 1 T := by
  have h := zero_lt_one.trans ht
  have r := bounds T (b*T) h.le
  unfold edge
  rw [one_mul]
  exact ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right r.1 h.le) (log_pos ht).le,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right r.2 h.le) (log_pos ht).le⟩

#print axioms edgeLimit
#print axioms sandwich
#print axioms count
#print axioms bounds
end
end NativeSlotShell
