import NativeSlotKernel
import NativeSlotWave
namespace NativeSlotCancel
open Real Filter Set NativeSlotKernel NativeSlotWave
open scoped Topology
noncomputable section

theorem block (x y z : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) :
    F z y - F z x =
      ∑ ρ ∈ (Zeta23.zerosIn_finite x y).toFinset, (Zeta23.zeroMult ρ : ℝ)*kernel z ρ.im := by
  classical
  have e : (Zeta23.zerosIn_finite 0 y).toFinset =
      (Zeta23.zerosIn_finite 0 x).toFinset ∪ (Zeta23.zerosIn_finite x y).toFinset := by
    ext ρ
    simp only [Finset.mem_union,Set.Finite.mem_toFinset,Zeta23.zerosIn,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p,q,r⟩
      exact (le_or_gt ρ.im x).imp (fun t => ⟨p,q,t⟩) (fun t => ⟨p,t,r⟩)
    · rintro (⟨p,q,r⟩|⟨p,q,r⟩)
      · exact ⟨p,q,r.trans hy⟩
      · exact ⟨p,hx.trans_lt q,r⟩
  unfold F
  rw [e,Finset.sum_union,add_sub_cancel_left]
  · apply Finset.sum_congr rfl
    intro ρ _
    unfold kernel w
    ring
  apply Finset.disjoint_left.mpr
  intro ρ a b
  simp only [Set.Finite.mem_toFinset,Zeta23.zerosIn,Set.mem_ofPred_eq] at a b
  exact (not_lt.mpr a.2.2) b.2.1


def major (B K b l r q X : ℝ) :=
  (B*l^2+K*r^2)*q*(l+(X+2*l)*(b-1)) + (2*r+(l+2*r)*(b-1))*l/X

theorem vanish (B K b c : ℝ) (p : 1 < b) (hc : 0 < c) (x : ℝ → ℝ)
    (hx : Tendsto (fun t => x t*t/log t) atTop (𝓝 c)) :
    Tendsto (fun t => major B K b (1/log t) (log (b*t)/log t) ((log t)^2/t)
      (x t*t/log t)) atTop (𝓝 0) := by
  have l := (tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_log_atTop
  have r : Tendsto (fun t => log (b*t)/log t) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := log b)).div_atTop tendsto_log_atTop).add_const 1
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 1] with t ht
    rw [log_mul (zero_lt_one.trans p).ne' (zero_lt_one.trans ht).ne',add_div,div_self (log_pos ht).ne']
  have q : Tendsto (fun t : ℝ => (log t)^2/t) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
  have a := ((((l.pow 2).const_mul B).add ((r.pow 2).const_mul K)).mul q).mul
    (l.add ((hx.add (l.const_mul 2)).mul_const (b-1)))
  have d := (((r.const_mul 2).add ((l.add (r.const_mul 2)).mul_const (b-1))).mul l).div hx hc.ne'
  simpa [major,Pi.div_def] using a.add d

set_option maxHeartbeats 800000 in
theorem cancel (c : ℝ) (hc : 0 < c) (x : ℝ → ℝ)
    (hx : Tendsto (fun t => x t*t/log t) atTop (𝓝 c)) :
    Tendsto (fun T => (G (x T)-F (x T) T)*T/log T) atTop (𝓝 0) := by
  apply NativeSlotWave.reduce
  intro b p
  obtain ⟨B,K,U,_,_,_,h⟩ := finiteBound
  apply squeeze_zero_norm' _ (vanish B K b c p hc x hx)
  filter_upwards [eventually_ge_atTop U,eventually_gt_atTop 1,
    hx.eventually (lt_mem_nhds hc)] with t u ht v
  have a := zero_lt_one.trans ht
  have l := log_pos ht
  have y : 0 < x t := by
    have e := (lt_div_iff₀ l).mp v
    rw [zero_mul] at e
    exact pos_of_mul_pos_left e a.le
  have z := le_mul_of_one_le_left a.le p.le
  rw [Real.norm_eq_abs,block _ _ _ a.le z,abs_div,abs_mul,abs_of_pos a,abs_of_pos l]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h t (b*t) (x t) u z y) a.le) l.le) ?_
  apply le_of_eq
  rw [abs_of_pos y]
  unfold major
  field_simp
  ring

#print axioms cancel
#print axioms vanish
#print axioms block
end
end NativeSlotCancel
