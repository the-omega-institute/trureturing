import NativeSlotProfileLimit
namespace NativeSlotProfileODE
open Real Filter NativeSlotTail NativeSlotWave NativeSlotProfile NativeSlotProfileLimit
open scoped Topology
noncomputable section

def Q (x : ℝ) := profile x / x

theorem scaling (a : ℝ) (p : 0 < a) :
    Tendsto (fun n : ℕ => V n 1 a) atTop (𝓝 (Q a)) := by
  have t : Tendsto (fun n : ℕ => a*n) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop p
  have g := moving _ (fun _ => a) a t tendsto_const_nhds
  have l := ((tendsto_const_nhds (x := log a)).div_atTop
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).add_const 1
  have j := (g.mul l).div_const a
  rw [zero_add,mul_one] at j
  apply j.congr'
  filter_upwards [t.eventually (eventually_gt_atTop 1),eventually_gt_atTop 1] with n hn h
  have r : 1 < (n:ℝ) := by exact_mod_cast h
  have m := zero_lt_one.trans r
  have u := log_pos hn
  have v := log_pos r
  simp only [Function.comp_apply,V,one_mul]
  rw [show a/(a*n) = 1/(n:ℝ) by field_simp]
  rw [log_mul p.ne' m.ne'] at u ⊢
  field_simp

theorem band (a b : ℝ) (p : 0 < a) (q : a ≤ b) :
    |Q a-Q b - cos a*(C/a-C/b)| ≤ (b-a)*(C/a-C/b) := by
  have pb := p.trans_le q
  have t : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have g := ((far a p).comp t).sub ((far b pb).comp t)
  apply le_of_tendsto_of_tendsto (((scaling a p).sub (scaling b pb)).sub
    (g.const_mul (cos a))).abs (g.const_mul (b-a))
  filter_upwards [t.eventually (eventually_gt_atTop 1)] with n hn
  simpa only [one_mul,W,Function.comp_apply] using segment n 1 a b 1 hn p q (by norm_num)

theorem secant (a b : ℝ) (p : 0 < a) (q : a < b) :
    |slope Q a b - cos a * slope (fun t => C/t) a b| ≤ C/a-C/b := by
  rw [slope_def_field,slope_def_field,← mul_div_assoc,← sub_div,abs_div,
    abs_of_pos (sub_pos.mpr q),div_le_iff₀ (sub_pos.mpr q)]
  rw [show Q b-Q a-cos a*(C/b-C/a) = -(Q a-Q b-cos a*(C/a-C/b)) by ring,
    abs_neg,mul_comm (C/a-C/b)]
  exact band a b p q.le

theorem derivative (a : ℝ) (p : 0 < a) :
    HasDerivAt Q (cos a * (-C/a^2)) a := by
  have d : HasDerivAt (fun t : ℝ => C/t) (-C/a^2) a := by
    simpa [Pi.div_def] using (hasDerivAt_const a C).div (hasDerivAt_id' a) p.ne'
  have m : Tendsto (fun b : ℝ => min a b) (𝓝[≠] a) (𝓝 a) := by
    have z : Tendsto (fun b : ℝ => b) (𝓝[≠] a) (𝓝 a) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (tendsto_const_nhds (x := a)).min z
  have g := (Real.continuous_cos.continuousAt.tendsto.comp m).mul (hasDerivAt_iff_tendsto_slope.mp d)
  have e := ((d.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))).const_sub (C/a)).abs
  rw [sub_self,abs_zero] at e
  have j : Tendsto (fun b => slope Q a b - cos (min a b) * slope (fun t => C/t) a b)
      (𝓝[≠] a) (𝓝 0) := by
    apply squeeze_zero_norm' _ e
    filter_upwards [self_mem_nhdsWithin, (show ∀ᶠ b in 𝓝[≠] a, 0 < b from
      (Ioi_mem_nhds p : Set.Ioi 0 ∈ 𝓝 a) |> mem_nhdsWithin_of_mem_nhds)] with b hb bp
    change b ≠ a at hb
    rw [norm_eq_abs]
    rcases lt_or_gt_of_ne hb with h|h
    · rw [min_eq_right h.le,slope_comm Q a b,slope_comm (fun t => C/t) a b]
      exact (secant b a bp h).trans (by rw [abs_sub_comm]; exact le_abs_self _)
    · rw [min_eq_left h.le]
      exact (secant a b p h).trans (le_abs_self _)
  apply hasDerivAt_iff_tendsto_slope.mpr
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using j.add g

theorem ode (a : ℝ) (p : 0 < a) :
    HasDerivAt profile ((profile a-C*cos a)/a) a := by
  have h := (hasDerivAt_id' a).mul (derivative a p)
  have eq : (fun x => x*Q x) =ᶠ[𝓝 a] profile := by
    filter_upwards [Ioi_mem_nhds p] with x hx
    exact mul_div_cancel₀ _ (show 0 < x from hx).ne'
  rw [show (profile a-C*cos a)/a = 1*Q a + a*(cos a*(-C/a^2)) by
    unfold Q; field_simp; ring]
  exact h.congr_of_eventuallyEq eq.symm

theorem stationary (a : ℝ) (p : 0 < a) (m : IsLocalMin profile a) :
    profile a = C*cos a := by
  have z := m.hasDerivAt_eq_zero (ode a p)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp z).resolve_right p.ne')

#print axioms derivative
#print axioms ode
#print axioms stationary
end
end NativeSlotProfileODE
