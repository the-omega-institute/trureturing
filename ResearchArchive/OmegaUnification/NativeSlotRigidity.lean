import NativeSlotGlobal
import NativeSlotPhaseEscape
import NativeSlotSharpEndpoint
namespace NativeSlotRigidity
open Real Filter NativeSlotWave NativeSlotHeightLaw NativeSlotPrimeSeries
open NativeSlotProfile NativeSlotProfileLimit NativeSlotTail NativeSlotFirstMinimum
open NativeSlotPrimeArc NativeSlotAllAngles NativeSlotCycle
open scoped Topology
noncomputable section

theorem strictMax (x : ℝ) (p : 0 < x) : profile x < C := by
  rcases lt_or_ge x π with q|q
  · by_contra! h
    obtain ⟨u,hu,e⟩ := sec 0 x le_rfl p
    obtain ⟨v,hv,f⟩ := sec x π p.le q
    have w := rising u v hu.1 (hu.2.trans hv.1) hv.2.le
    rw [e,f,origin,sub_zero] at w
    have b := (abs_le.mp (NativeSlotProfileIntegral.bounded π)).2.trans h
    exact (not_lt_of_ge (le_trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr b) (sub_pos.mpr q).le)
      (div_nonneg (sub_nonneg.mpr h) p.le))) w
  have t := (le_abs_self _).trans (NativeSlotDecay.decay x p)
  apply t.trans_lt
  rw [div_lt_iff₀ p,mul_comm C]
  exact mul_lt_mul_of_pos_right (by linarith [pi_gt_three])
    (by unfold C; positivity)

variable (rh : RiemannHypothesis) (h T y : ℕ → ℝ) (d : ℝ)
    (p : 0 < d) (b : ∀ n, 0 < h n) (c : ∀ n, 0 < y n) (ht : Tendsto T atTop atTop)
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d))
    (hy : Tendsto (fun n => y n*T n/log (T n)) atTop (𝓝 0))
include rh p b c ht hh hy

theorem direct (a : ℝ) (u : Tendsto (fun n => y n*T n) atTop (𝓝 a)) :
    Tendsto (fun n => (full (y n) (h n)-finite (y n) (h n) (T n))/h n)
      atTop (𝓝 (profile a/(9*d))) := by
  have v := moving T _ a ht u
  have f : Tendsto (fun n => (prime (y n)-2*F (y n) (T n))/h n) atTop (𝓝 (2*profile a/d)) := by
    apply ((v.const_mul 2).div hh p.ne').congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 1)] with n t
    have j := zero_lt_one.trans t
    have q := log_pos t
    have m := b n
    rw [NativeSlotPrimeHalf.twice rh _ (c n)]
    simp only [Pi.div_apply,V,one_mul,mul_div_cancel_right₀ _ j.ne']
    field_simp
  have e := NativeSlotEndpoint.transfer rh y h T _ d p c b ht hy f hh
  rwa [show 2*profile a/d/18 = profile a/(9*d) by ring] at e

theorem rigid (a : ℝ) (nz : profile a ≠ 0)
    (unique : ∀ x : ℝ, 0 ≤ x → profile x = profile a → x = a) :
    Tendsto (fun n => (full (y n) (h n)-finite (y n) (h n) (T n))/h n)
      atTop (𝓝 (profile a/(9*d))) ↔ Tendsto (fun n => y n*T n) atTop (𝓝 a) := by
  refine ⟨fun w => ?_,direct rh h T y d p b c ht hh hy a⟩
  obtain ⟨R,r⟩ := NativeSlotPhaseEscape.bounded rh T y h d _ p c b ht hy hh w
    (div_ne_zero nz (by positivity))
  have ev : ∀ᶠ n in atTop, y n*T n ∈ Set.Icc 0 R := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n t
    exact ⟨(mul_pos (c n) t).le,r ⟨n,rfl⟩⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  by_contra bad
  have fr : ∃ᶠ n in atTop, ε ≤ dist (y n*T n) a := by
    intro v
    apply bad
    filter_upwards [v] with n hn
    exact lt_of_not_ge hn
  have k := (isCompact_Icc (a := (0:ℝ)) (b := R)).inter_right
    (isClosed_le (continuous_const (y := ε)) (continuous_id.dist (continuous_const (y := a))))
  obtain ⟨x,hx,φ,s,u⟩ := k.tendsto_subseq' (x := fun n => y n*T n) (fr.and_eventually ev |>.mono (fun _ v => ⟨v.2,v.1⟩))
  have z := direct rh (h ∘ φ) (T ∘ φ) (y ∘ φ) d p (fun n => b (φ n)) (fun n => c (φ n))
    (ht.comp s.tendsto_atTop) (hh.comp s.tendsto_atTop) (hy.comp s.tendsto_atTop) x u
  have e := tendsto_nhds_unique z (w.comp s.tendsto_atTop)
  have l := unique x hx.1.1 ((div_left_inj' (by positivity : 9*d ≠ 0)).mp e)
  have j : ε ≤ dist x a := hx.2
  rw [l,dist_self] at j
  exact he.not_ge j

theorem upper :
    Tendsto (fun n => (full (y n) (h n)-finite (y n) (h n) (T n))/h n)
      atTop (𝓝 (1/(18*π*d))) ↔ Tendsto (fun n => y n*T n) atTop (𝓝 0) := by
  rw [show 1/(18*π*d) = profile 0/(9*d) by rw [origin]; unfold C; ring]
  apply rigid rh h T y d p b c ht hh hy 0
  · rw [origin]; unfold C; positivity
  intro x hx e
  by_contra ne
  rw [origin] at e
  exact (strictMax x (lt_of_le_of_ne hx (Ne.symm ne))).ne e

theorem lower : ∃ a ∈ Set.Ioo (π/2) π, D a = 0 ∧
    (Tendsto (fun n => (full (y n) (h n)-finite (y n) (h n) (T n))/h n)
      atTop (𝓝 (cos a/(18*π*d))) ↔ Tendsto (fun n => y n*T n) atTop (𝓝 a)) := by
  obtain ⟨a,ha,k,e,n,f⟩ := NativeSlotGlobal.globalMinimum
  refine ⟨a,ha,k,?_⟩
  rw [show cos a/(18*π*d) = profile a/(9*d) by rw [e]; unfold C; ring]
  apply rigid rh h T y d p b c ht hh hy a n.ne
  intro x hx g
  by_contra ne
  exact (f x hx ne).ne g.symm

#print axioms lower
#print axioms upper
#print axioms rigid
end
end NativeSlotRigidity
