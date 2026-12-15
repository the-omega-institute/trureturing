import NativeSlotPhase
import NativeSlotCancel
namespace NativeSlotPhaseBlock
open Real MeasureTheory Set NativeSlotDensity NativeSlotKernel NativeSlotWave NativeSlotPhase
noncomputable section

theorem correction (a b x : ℝ) (ha : 2*π ≤ a) (hab : a ≤ b) :
    |(∫ t in Icc a b, density t*kernel x t) -
      (∫ t in Icc a b, f t*cos (x*t))| ≤ log b/(4*a^4)*(b-a) := by
  have one : 1 ≤ 2*π := by linarith [pi_gt_three]
  have p := zero_lt_one.trans_le (one.trans ha)
  have q (t : ℝ) (h : t ∈ Icc a b) := p.trans_le h.1
  have i : ContinuousOn (fun t => density t*kernel x t) (Icc a b) := by
    unfold density kernel w
    fun_prop (disch := intros t h; first | exact (q t h).ne' | positivity)
  have j : ContinuousOn (fun t => f t*cos (x*t)) (Icc a b) := by
    unfold f density
    fun_prop (disch := intros t h; have := q t h; positivity)
  rw [← integral_sub (i.integrableOn_Icc) (j.integrableOn_Icc),
    ← Real.norm_eq_abs,← Real.volume_real_Icc_of_le hab]
  apply norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
  intro t h
  have y := q t h
  have m : |density t| ≤ log b := by
    have z := log_le_log (by positivity : 0 < 2*π) (ha.trans h.1)
    unfold density
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr z) (by positivity))]
    exact (div_le_self (sub_nonneg.mpr z) one).trans
      ((sub_le_self _ (log_nonneg one)).trans (log_le_log y h.2))
  have e : density t*kernel x t - f t*cos (x*t) =
      -(density t*cos (x*t))/(4*t^2*(t^2+1/4)) := by
    unfold kernel f w
    field_simp
    ring
  rw [Real.norm_eq_abs,e,abs_div,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 4*t^2*(t^2+1/4))]
  refine div_le_div₀ ((abs_nonneg _).trans m)
    ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans m) (by positivity) ?_
  have r := pow_le_pow_left₀ p.le h.1 4
  nlinarith [sq_nonneg t]

def E (B K a b x : ℝ) :=
  (B+K*(log b)^2)*(1/a^2+(x/a^2+1/a^2*(2/a))*(b-a)) +
    log b/(4*a^4)*(b-a) + (-2*g a/x^2)

theorem transfer : ∃ B K U : ℝ, 0 ≤ B ∧ 0 ≤ K ∧ 1 < U ∧
    ∀ a b x : ℝ, U ≤ a → 1 ≤ log a-log (2*π) → a ≤ b → 0 < x →
      |G x-F x a+edge x a| ≤ E B K a b x + (NativeSlotTail.Z-NativeSlotTail.M b) +
        log b/b^2/x := by
  obtain ⟨B,K,U,b₀,k,u,h⟩ := discrete
  refine ⟨B,K,max U (2*π),b₀,k,u.trans_le (le_max_left _ _),?_⟩
  intro a b x ha r s q
  have l := (le_max_right _ _).trans ha
  have p := lt_of_lt_of_le (by positivity : 0 < 2*π) l
  have y := p.trans_le s
  have v := h a b x ((le_max_left _ _).trans ha) s
  rw [← NativeSlotCancel.block a b x p.le s,abs_of_pos q] at v
  have c := correction a b x l s
  have d := NativeSlotPhase.error a b x p r s q
  have t := NativeSlotWave.bound x b
  have e : |edge x b| ≤ log b/b^2/x := by
    have z := log_le_log (by positivity : 0 < 2*π) (l.trans s)
    have one : 1 ≤ 2*π := by linarith [pi_gt_three]
    have m : |density b| ≤ log b := by
      unfold density
      rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr z) (by positivity))]
      exact (div_le_self (sub_nonneg.mpr z) one).trans (sub_le_self _ (log_nonneg one))
    unfold edge f
    rw [abs_div,abs_of_pos q,abs_mul,abs_div,abs_of_pos (sq_pos_of_pos y)]
    apply div_le_div_of_nonneg_right _ q.le
    exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans
      (div_le_div_of_nonneg_right m (sq_nonneg _))
  unfold E
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp v,abs_le.mp c,abs_le.mp d,abs_le.mp t,abs_le.mp e]

#print axioms transfer
#print axioms correction
end
end NativeSlotPhaseBlock
