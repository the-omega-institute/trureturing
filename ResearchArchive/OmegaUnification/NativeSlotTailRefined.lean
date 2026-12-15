import NativeSlotDensity
import NativeSlotTail
namespace NativeSlotTailRefined
open Real Filter MeasureTheory Set NativeSlotDensity NativeSlotTail NativeSlotShell
open scoped Topology
noncomputable section

def model (t : ℝ) := (log t+1-log (2*π))/(2*π*t)

theorem primitive (t : ℝ) (p : 0 < t) :
    HasDerivAt (fun u => -model u) (density t*(1/t^2)) t := by
  unfold model density
  convert (((((hasDerivAt_log p.ne').add_const 1).sub_const (log (2*π))).div
    ((hasDerivAt_id' t).const_mul (2*π)) (by positivity)).neg) using 1
  field_simp
  ring

theorem integral (a b : ℝ) (p : 0 < a) (h : a ≤ b) :
    (∫ t in Icc a b, density t*(1/t^2)) = model a - model b := by
  have q : ∀ t ∈ uIcc a b, 0 < t := by
    rw [uIcc_of_le h]
    exact fun t ht => p.trans_le ht.1
  have c : ContinuousOn (fun t => density t*(1/t^2)) (uIcc a b) := by
    unfold density
    fun_prop (disch := intros t ht; have := q t ht; positivity)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => primitive t (q t ht))
      c.intervalIntegrable]
  ring

theorem dyadic : ∃ B K U : ℝ, 0 ≤ B ∧ 0 ≤ K ∧ 1 < U ∧
    ∀ T : ℝ, U ≤ T →
    |(∑ ρ ∈ (Zeta23.zerosIn_finite T (2*T)).toFinset,
        (Zeta23.zeroMult ρ : ℝ)*(1/ρ.im^2)) - (model T - model (2*T))| ≤
        (B+K*(log (2*T))^2)*(9/(4*T^2)) := by
  obtain ⟨B,K,U,hB,hK,hU,h⟩ := discrepancy
  refine ⟨B,K,U,hB,hK,hU,?_⟩
  intro T hT
  have p := zero_lt_one.trans (hU.trans_le hT)
  have q : T ≤ 2*T := by linarith
  have d := h T (2*T) (2/T^3) hT q (fun t => 1/t^2) (fun t => -2/t^3)
    (by
      intro t ht
      have pt := p.trans_le ht.1
      convert (((hasDerivAt_id' t).pow 2).inv (by simp only [Pi.pow_apply]; positivity)) using 1
      · funext x; simp only [Pi.inv_apply,Pi.pow_apply,one_div]
      · simp only [Pi.pow_apply]
        field_simp
        ring)
    (by fun_prop (disch := intros t ht; have := p.trans_le ht.1; positivity))
    (by
      intro t ht
      have pt := p.trans_le ht.1
      rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ p.le ht.1 3))
  rw [integral T (2*T) p q,abs_of_pos (by positivity : 0 < 1/(2*T)^2),
    show 1/(2*T)^2 + 2/T^3*(2*T-T) = 9/(4*T^2) by field_simp; ring] at d
  exact d

#print axioms primitive
#print axioms dyadic
#print axioms integral
end
end NativeSlotTailRefined
