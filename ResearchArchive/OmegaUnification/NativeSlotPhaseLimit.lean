import NativeSlotPhaseBlock
namespace NativeSlotPhaseLimit
open Real Filter NativeSlotPhase NativeSlotPhaseBlock NativeSlotWave NativeSlotTail
open scoped Topology
noncomputable section

def b (t : ℝ) := t*(log t)^2

theorem ratio : Tendsto (fun t => log (b t)/log t) atTop (𝓝 1) := by
  have h := ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    tendsto_log_atTop).const_mul 2).add_const 1
  rw [mul_zero,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with t ht
  have p := zero_lt_one.trans ht
  have q := log_pos ht
  simp only [Function.comp_apply,id_eq,b,log_mul p.ne' (sq_pos_of_pos q).ne',log_pow]
  push_cast
  field_simp
  ring

variable (T x : ℕ → ℝ) (c : ℝ) (p : 0 < c) (ht : Tendsto T atTop atTop)
    (hx : Tendsto (fun n => x n*T n/log (T n)) atTop (𝓝 c))
include p ht hx

theorem small (B K : ℝ) :
    Tendsto (fun n => E B K (T n) (b (T n)) (x n)*T n) atTop (𝓝 0) := by
  have l := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_log_atTop.comp ht)
  have r := ratio.comp ht
  have q : Tendsto (fun t : ℝ => (log t)^5/t) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop (5:ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
  have v := q.comp ht
  have d := (l.pow 2).const_sub 1
  have a := ((((l.pow 2).const_mul B).add ((r.pow 2).const_mul K)).mul v).mul
    ((l.pow 3).add ((hx.add (l.const_mul 2)).mul d))
  have e := (((((r.mul v).mul (l.pow 2)).mul d).div_const 4).div_atTop ht)
  have g₁ := (((((l.const_mul (log (2*π))).const_sub 1).const_mul 2).sub l).mul l).div
    ((hx.pow 2).const_mul π) (by positivity)
  have h := (a.add e).add g₁
  simp only [mul_zero,zero_mul,zero_add,zero_div] at h
  apply h.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 1),hx.eventually (lt_mem_nhds p)]
    with n t y
  have u := zero_lt_one.trans t
  have j := log_pos t
  have w : 0 < x n := by
    by_contra! z
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg z u.le) j.le)) y
  simp only [Function.comp_apply,Pi.div_apply,E,g,b]
  field_simp
  ring

theorem scaled :
    Tendsto (fun n => (G (x n)-F (x n) (T n)+edge (x n) (T n))*T n) atTop (𝓝 0) := by
  obtain ⟨B,K,U,_,_,_,h⟩ := transfer
  have l := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_log_atTop.comp ht)
  have r := ratio.comp ht
  have s : ∀ᶠ n in atTop, T n ≤ b (T n) := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0),
      (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)] with n t u
    exact le_mul_of_one_le_right t.le (one_le_pow₀ u)
  have y : Tendsto (fun n => b (T n)) atTop atTop := tendsto_atTop_mono' _ s ht
  have a := ((tail.comp y).mul r).mul l
  have e := (r.mul (l.pow 4)).div hx p.ne'
  have v := ((small T x c p ht hx B K).add a).add e
  simp only [mul_zero,zero_pow (by decide : 4 ≠ 0),zero_div,add_zero] at v
  apply squeeze_zero_norm' _ v
  filter_upwards [s,ht.eventually (eventually_ge_atTop U),
    ht.eventually (eventually_gt_atTop 1),hx.eventually (lt_mem_nhds p),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (1+log (2*π)))]
    with n u j t d m
  have z := zero_lt_one.trans t
  have k := log_pos t
  have o := log_pos (t.trans_le u)
  have w : 0 < x n := by
    by_contra! v
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg v z.le) k.le)) d
  have m' : 1+log (2*π) ≤ log (T n) := m
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos z]
  refine (mul_le_mul_of_nonneg_right (h _ _ _ j (by linarith) u w) z.le).trans ?_
  simp only [Function.comp_apply,Pi.div_apply]
  rw [add_mul,add_mul]
  apply add_le_add
  · apply add_le_add le_rfl
    field_simp
    unfold b
    exact le_of_eq (by ring)
  · unfold b
    field_simp
    exact le_of_eq (by ring)

theorem sine :
    Tendsto (fun n => (G (x n)-F (x n) (T n))*T n + sin (x n*T n)/(2*π*c))
      atTop (𝓝 0) := by
  have l := (tendsto_const_nhds (x := log (2*π))).div_atTop (tendsto_log_atTop.comp ht)
  have a := ((l.const_sub 1).div (hx.const_mul (2*π)) (by positivity))
  rw [sub_zero] at a
  have d := a.const_sub (1/(2*π*c))
  rw [sub_self] at d
  have w : Tendsto (fun n => (1/(2*π*c) -
      (1-log (2*π)/log (T n))/(2*π*(x n*T n/log (T n)))) * sin (x n*T n))
      atTop (𝓝 0) := by
    have v := d.abs
    rw [abs_zero] at v
    apply squeeze_zero_norm' _ v
    filter_upwards with n
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  have u := (scaled T x c p ht hx).add w
  rw [add_zero] at u
  apply u.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 1),hx.eventually (lt_mem_nhds p)] with n t y
  have z := zero_lt_one.trans t
  have j := log_pos t
  have o : 0 < x n := by
    by_contra! v
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg v z.le) j.le)) y
  unfold edge NativeSlotPhase.f NativeSlotDensity.density
  field_simp
  ring

#print axioms sine
#print axioms scaled
#print axioms small
#print axioms ratio
end
end NativeSlotPhaseLimit
