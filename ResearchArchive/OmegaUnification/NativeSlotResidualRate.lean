import NativeSlotDominated
namespace NativeSlotResidualRate
open Real Filter Set MeasureTheory NativeSlotDominated
open scoped Topology
noncomputable section

theorem angle (u : ℝ) (p : 0 < u) :
    |sin u - 2*((1-cos u)/u)| ≤ 2*u := by
  have r := Real.cos_two_mul_eq_one_sub (u/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at r
  have d := sq_le_sq.mpr (Real.abs_sin_le_abs (x := u/2))
  have a := Real.abs_sin_le_abs (x := u)
  rw [abs_of_pos p] at a
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (show 0 ≤ 2*((1-cos u)/u) from
    mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr (cos_le_one u)) p.le)),r]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right a p.le]

theorem interpolate (x t : ℝ) (p : 0 < x) (q : 0 < t) :
    |slope x t| ≤ (3/t^2)*(x*t)^((1:ℝ)/4) := by
  rcases le_total 1 (x*t) with h|h
  · exact (bound x t).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow h (by norm_num)))
  have l : x*t ≤ (x*t)^((1:ℝ)/4) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (mul_pos p q) h
      (by norm_num : (1:ℝ)/4 ≤ 1)
  unfold NativeSlotDominated.slope
  rw [abs_div,abs_of_pos (by positivity : 0 < t^2),div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact (angle _ (mul_pos p q)).trans (by nlinarith)

theorem rate : ∃ U : ℝ, 1 < U ∧ ∀ a ≥ U, ∃ C : ℝ, ∀ x : ℝ, 0 < x →
    (∫ t in Ioi a, |residual a t * NativeSlotDominated.slope x t|) ≤
      x^((1:ℝ)/4)*C := by
  obtain ⟨B,K,U,b,k,u,h⟩ := NativeSlotCount.interval
  refine ⟨U,u,?_⟩
  intro a ha
  have p := zero_lt_one.trans (u.trans_le ha)
  let f := fun t : ℝ => (B+16*K)*3*t^((1/2:ℝ)-2+1/4)
  have i : IntegrableOn f (Ioi a) := (integrableOn_Ioi_rpow_of_lt
    (by norm_num : (1/2:ℝ)-2+1/4 < -1) p).const_mul _
  refine ⟨∫ t in Ioi a, f t,?_⟩
  intro x hx
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => abs_nonneg _)) (i.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have l : a ≤ t := le_of_lt ht
  have q := p.trans_le l
  rw [abs_mul]
  refine (mul_le_mul (h a t ha l) (interpolate x t hx q) (abs_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc,Real.mul_rpow hx.le q.le]
  refine (mul_le_mul_of_nonneg_right (envelope B K t b k ((u.le.trans ha).trans l))
    (by positivity : 0 ≤ x^((1:ℝ)/4)*t^((1:ℝ)/4))).trans ?_
  unfold f
  rw [Real.rpow_add q]
  exact le_of_eq (by ring)

theorem weighted : ∃ U : ℝ, 1 < U ∧ ∀ a ≥ U,
    Tendsto (fun x => log (1/x) *
      (∫ t in Ioi a, |residual a t * NativeSlotDominated.slope x t|))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨U,u,h⟩ := rate
  refine ⟨U,u,?_⟩
  intro a ha
  obtain ⟨C,c⟩ := h a ha
  have l : Tendsto (fun t : ℝ => log t / t^((1:ℝ)/4)) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop (1:ℝ) (by norm_num : (0:ℝ)<1/4)).tendsto_div_nhds_zero
  have v := (l.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))).mul_const C
  rw [zero_mul] at v
  have e := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually (eventually_ge_atTop 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v
  · filter_upwards [e] with x hx
    rw [one_div]
    exact mul_nonneg (log_nonneg hx) (integral_nonneg (fun _ => abs_nonneg _))
  filter_upwards [e,self_mem_nhdsWithin] with x hx px
  have p : 0 < x := px
  simp only [Function.comp_apply,one_div,Real.inv_rpow p.le,div_inv_eq_mul,mul_assoc]
  simpa only [one_div] using mul_le_mul_of_nonneg_left (c x p) (log_nonneg hx)

#print axioms weighted
#print axioms rate
#print axioms angle
#print axioms interpolate
end
end NativeSlotResidualRate
