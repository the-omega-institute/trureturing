import NativeSlotProfile
namespace NativeSlotProfileLimit
open Real Filter NativeSlotWave NativeSlotTail NativeSlotProfile
open scoped Topology
noncomputable section

theorem uniformPair (R ε : ℝ) (r : 0 < R) (e : 0 < ε) :
    ∃ N : ℝ, ∀ T U x : ℝ, N ≤ T → N ≤ U → |x| ≤ R →
      dist (V T x 1) (V U x 1) < ε := by
  by_contra! bad
  choose T U x h using fun n : ℕ => bad (n : ℝ)
  have t : Tendsto T atTop atTop := tendsto_atTop_mono (fun n => (h n).1) tendsto_natCast_atTop_atTop
  have u : Tendsto U atTop atTop := tendsto_atTop_mono (fun n => (h n).2.1) tendsto_natCast_atTop_atTop
  have g := (universal T U x R r (fun n => (h n).2.2.1) t u).abs
  rw [abs_zero] at g
  obtain ⟨n,hn⟩ := (g.eventually_lt_const e).exists
  exact (h n).2.2.2.not_gt (by rwa [Real.dist_eq])

theorem existsAt (x : ℝ) : ∃ z : ℝ, Tendsto (fun n : ℕ => V n x 1) atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε e
  obtain ⟨N,h⟩ := uniformPair (|x|+1) ε (by positivity) e
  obtain ⟨n,p⟩ := exists_nat_gt N
  exact ⟨n,fun a ha b hb => h _ _ x (p.le.trans (Nat.cast_le.mpr ha))
    (p.le.trans (Nat.cast_le.mpr hb)) (by linarith)⟩

def profile (x : ℝ) := (existsAt x).choose

theorem localUniform (R : ℝ) (r : 0 < R) :
    TendstoUniformlyOn (fun T x => V T x 1) profile atTop (Set.Icc (-R) R) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε e
  obtain ⟨N,h⟩ := uniformPair R (ε/2) r (half_pos e)
  filter_upwards [eventually_ge_atTop N] with T t
  intro x hx
  have l : Tendsto (fun n : ℕ => V n x 1) atTop (𝓝 (profile x)) := (existsAt x).choose_spec
  apply lt_of_le_of_lt _ (half_lt_self e)
  apply le_of_tendsto (l.dist tendsto_const_nhds)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop N)] with n hn
  exact (h _ _ _ hn t (abs_le.mpr hx)).le

theorem continuous : Continuous profile := by
  have u : TendstoUniformly (fun t x => F x t) G atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε e
    have h := converges.const_sub Z
    rw [sub_self] at h
    filter_upwards [h.eventually (gt_mem_nhds e)] with t a
    intro x
    rw [Real.dist_eq]
    exact (NativeSlotWave.bound x t).trans_lt a
  have c : Continuous G := u.continuous (Eventually.frequently (Eventually.of_forall fun t => by unfold F; fun_prop))
  rw [continuous_iff_continuousAt]
  intro x
  have w := (localUniform (|x|+1) (by positivity)).continuousOn
    (Eventually.frequently (Eventually.of_forall fun t => by
      apply Continuous.continuousOn
      unfold V F
      fun_prop))
  exact w.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le x]) (by linarith [le_abs_self x]))

theorem moving (T x : ℕ → ℝ) (a : ℝ) (ht : Tendsto T atTop atTop)
    (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun n => V (T n) (x n) 1) atTop (𝓝 (profile a)) := by
  have e : Tendsto (fun n => profile (x n) - V (T n) (x n) 1) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε h
    have g := Metric.tendstoUniformlyOn_iff.mp (localUniform (|a|+1) (by positivity)) ε h
    filter_upwards [ht.eventually g,hx.abs.eventually_lt_const (show |a| < |a|+1 by linarith)]
      with n hn kn
    simpa [Real.dist_eq] using hn (x n) (abs_le.mp kn.le)
  simpa only [Function.comp_apply,sub_sub_cancel,sub_zero] using
    ((continuous.continuousAt.tendsto.comp hx).sub e)

#print axioms moving
#print axioms localUniform
#print axioms continuous
end
end NativeSlotProfileLimit
