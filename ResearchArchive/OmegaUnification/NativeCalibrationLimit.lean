import NativeGainRH
namespace NativeCalibrationLimit
open NativeGainRH NativeWords Real Filter
open scoped Topology
noncomputable section

theorem decay : Tendsto windowRate atTop (𝓝 0) := by
  have t := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  unfold windowRate
  simpa only [Function.comp_def, Real.rpow_one, Real.rpow_two] using
    t.comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem fails : ¬ test windowRate := by
  rintro ⟨C,_,c⟩
  obtain ⟨N,u⟩ := eventually_atTop.mp c
  have t : Tendsto (fun i => C^2 * windowRate i) atTop (𝓝 0) := by
    simpa using decay.const_mul (C^2)
  obtain ⟨i,hi,hN,hc⟩ := ((eventually_ge_atTop 2).and
    ((eventually_ge_atTop N).and (t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))))).exists
  have p : 0 < windowRate i := by
    have e : (1:ℝ) < i := by exact_mod_cast (show 1 < i by omega)
    have := Real.log_pos e
    unfold windowRate
    positivity
  let f (m : ℕ) := windowRate m - (C*windowRate m)^2
  have a : 0 < f i := by
    unfold f
    change C^2 * windowRate i < 1 at hc
    linarith [mul_lt_mul_of_pos_right hc p]
  have reach (k : ℕ) : ∃ j ≥ i+k, f i ≤ f j := by
    induction k with
    | zero => exact ⟨i,le_rfl,le_rfl⟩
    | succ k ih =>
      obtain ⟨j,hj,b⟩ := ih
      obtain ⟨m,hm,d⟩ := u j (by omega)
      exact ⟨m,by omega,b.trans (by unfold f; linarith)⟩
  obtain ⟨K,w⟩ := eventually_atTop.mp (decay.eventually (gt_mem_nhds a))
  obtain ⟨j,hj,b⟩ := reach K
  exact (w j (by omega)).not_ge (b.trans (sub_le_self _ (sq_nonneg _)))

theorem exampleSquare :
    StrictMonoOn (fun x : ℝ => x^2) (Set.Ici 0) ∧
    (∀ i, 0 ≤ windowRate i) ∧ test (fun i => windowRate i^2) ∧ ¬ test windowRate := by
  refine ⟨?_,fun i => by unfold windowRate; positivity,?_,fails⟩
  · intro x hx y _ h
    exact pow_lt_pow_left₀ h hx (by decide)
  · refine ⟨1,by norm_num,?_⟩
    filter_upwards with i
    exact ⟨i+1,by omega,by simp⟩

#print axioms exampleSquare
end
end NativeCalibrationLimit
