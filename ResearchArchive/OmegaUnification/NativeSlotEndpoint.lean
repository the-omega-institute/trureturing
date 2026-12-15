import NativeSlotCriticalHeight
namespace NativeSlotEndpoint
open NativeSlotCriticalHeight NativeSlotTail
open Real Filter NativeSlotPrimeArc NativeSlotPrimeSeries NativeSlotCycle NativeSlotAllAngles
open NativeSlotWave NativeSlotHeightLaw
open scoped Topology
noncomputable section

theorem transfer (rh : RiemannHypothesis) (y h T : ℕ → ℝ) (L d : ℝ)
    (q : 0 < d) (a : ∀ n, 0 < y n) (b : ∀ n, 0 < h n)
    (ht : Tendsto T atTop atTop)
    (hy : Tendsto (fun n => y n*T n/log (T n)) atTop (𝓝 0))
    (first : Tendsto (fun n => (prime (y n)-2*F (y n) (T n))/h n) atTop (𝓝 L))
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d)) :
    Tendsto (fun n => (full (y n) (h n) - finite (y n) (h n) (T n))/h n) atTop (𝓝 (L/18)) := by
  have big : Tendsto (fun n => h n*T n) atTop atTop := by
    apply (hh.pos_mul_atTop q (tendsto_log_atTop.comp ht)).congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 1)] with n t
    exact div_mul_cancel₀ _ (log_pos t).ne'
  let x (i : Fin 18) (n : ℕ) := y n + i.val*h n
  have g (i : Fin 18) : Tendsto (fun n =>
      (prime (x i n)-2*F (x i n) (T n))/h n * alt i) atTop (𝓝 (if i=0 then L else 0)) := by
    by_cases hi : i=0
    · subst i; simpa [x,alt] using first
    rw [ite_eq_right hi]
    have ip : 0 < i.val := Fin.pos_of_ne_zero hi
    have l : Tendsto (fun n => x i n*T n/log (T n)) atTop (𝓝 (0+i.val*d)) := by
      simpa only [x,add_mul,add_div,mul_assoc,mul_div_assoc] using hy.add (hh.const_mul (i.val : ℝ))
    have u := (point rh (x i) h T _ (by positivity : 0 < 0+i.val*d)
      (fun n => by unfold x; have := a n; have := b n; positivity) b ht big l).mul_const (alt i)
    rwa [zero_mul] at u
  have r := (tendsto_finsetSum Finset.univ (fun i _ => g i)).div_const (18:ℝ)
  simp at r
  apply r.congr'
  filter_upwards with n
  unfold full finite
  rw [(spectral rh _ _ (a n) (b n).le).tsum_eq]
  unfold dot sample
  rw [← sub_div,← Finset.sum_sub_distrib,div_right_comm _ 18]
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold x
  ring


theorem uniform : TendstoUniformly (fun t x => F x t) G atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε e
  have h := converges.const_sub Z
  rw [sub_self] at h
  filter_upwards [h.eventually (gt_mem_nhds e)] with t a
  intro x
  rw [Real.dist_eq]
  exact (NativeSlotWave.bound x t).trans_lt a

theorem boundary (rh : RiemannHypothesis) (h T : ℕ → ℝ) (d : ℝ)
    (q : 0 < d) (b : ∀ n, 0 < h n) (ht : Tendsto T atTop atTop)
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d)) :
    ∃ y : ℕ → ℝ, (∀ n, 0 < y n) ∧
      Tendsto (fun n => y n*T n/log (T n)) atTop (𝓝 0) ∧
      Tendsto (fun n => (full (y n) (h n) - finite (y n) (h n) (T n))/h n)
        atTop (𝓝 (d⁻¹/π/18)) := by
  have c : Continuous G := uniform.continuous (Eventually.frequently (Eventually.of_forall fun t => by unfold F; fun_prop))
  have f : F 0 = M := by funext t; simp [F,M,NativeSlotShell.mass]
  have z : G 0 = Z := tendsto_nhds_unique (NativeSlotWave.limit 0) (by rw [f]; exact converges)
  let E (n : ℕ) (x : ℝ) := 2*(G x-F x (T n))/h n
  have pick (n : ℕ) : ∃ x : ℝ, 0 < x ∧ |x*T n/log (T n)| < 1/(n+1 : ℝ) ∧
      |E n x - E n 0| < 1/(n+1 : ℝ) := by
    have p : 0 < 1/(n+1 : ℝ) := by positivity
    have a : Continuous (fun x : ℝ => |x*T n/log (T n)|) := by fun_prop
    have e : Continuous (E n) := by
      have l : Continuous (fun x => F x (T n)) := by unfold F; fun_prop
      exact (continuous_const.mul (c.sub l)).div_const _
    have u := (a.tendsto 0).eventually_lt_const (show |0*T n/log (T n)| < 1/(n+1 : ℝ) by simp; positivity)
    have v := (e.tendsto 0).eventually (Metric.ball_mem_nhds _ p)
    obtain ⟨x,hx,ux,vx⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
      ((u.and v).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists
    exact ⟨x,hx,ux,by simpa [Metric.mem_ball,Real.dist_eq] using vx⟩
  choose y a r s using pick
  have g : Tendsto (fun n : ℕ => 1/(n+1 : ℝ)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hy : Tendsto (fun n => y n*T n/log (T n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by rw [norm_eq_abs]; exact (r n).le) g
  have l : Tendsto (fun n => E n (y n)-E n 0) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by rw [norm_eq_abs]; exact (s n).le) g
  have w : Tendsto (fun n => log (T n)/(T n*h n)) atTop (𝓝 d⁻¹) := by
    simpa only [inv_div,mul_comm] using hh.inv₀ q.ne'
  have j := l.add (envelope T h _ ht w)
  rw [zero_add] at j
  refine ⟨y,a,hy,transfer rh y h T _ d q a b ht hy ?_ hh⟩
  apply j.congr'
  filter_upwards with n
  unfold E
  rw [z,f,NativeSlotPrimeHalf.twice rh _ (a n)]
  ring

#print axioms boundary
#print axioms transfer
end
end NativeSlotEndpoint
