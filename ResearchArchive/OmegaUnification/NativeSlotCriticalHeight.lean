import NativeSlotHeightLaw
import NativeSlotWaveBound
namespace NativeSlotCriticalHeight
open Real Filter NativeSlotPrimeArc NativeSlotPrimeSeries NativeSlotCycle NativeSlotAllAngles
open NativeSlotWave NativeSlotHeightLaw
open scoped Topology
noncomputable section

theorem point (rh : RiemannHypothesis) (x h T : ℕ → ℝ) (c : ℝ) (p : 0 < c)
    (a : ∀ n, 0 < x n) (b : ∀ n, 0 < h n) (ht : Tendsto T atTop atTop)
    (big : Tendsto (fun n => h n*T n) atTop atTop)
    (hx : Tendsto (fun n => x n*T n/log (T n)) atTop (𝓝 c)) :
    Tendsto (fun n => (prime (x n) - 2*F (x n) (T n))/h n) atTop (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have g := (tendsto_const_nhds (x := 2*(16/c+1))).div_atTop big
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ g
  filter_upwards [NativeSlotWaveBound.scaled T x c p ht hx,
    ht.eventually (eventually_gt_atTop 0)] with n e t
  rw [Real.dist_eq,sub_zero,NativeSlotPrimeHalf.twice rh _ (a n),← mul_sub,
    abs_div,abs_mul,abs_of_pos (b n),abs_of_pos (by norm_num : (0:ℝ)<2),
    div_le_div_iff₀ (b n) (mul_pos (b n) t)]
  nlinarith [mul_lt_mul_of_pos_right e (b n)]

theorem critical (rh : RiemannHypothesis) (y h T : ℕ → ℝ) (c d : ℝ)
    (p : 0 < c) (q : 0 < d) (a : ∀ n, 0 < y n) (b : ∀ n, 0 < h n)
    (ht : Tendsto T atTop atTop)
    (hy : Tendsto (fun n => y n*T n/log (T n)) atTop (𝓝 c))
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d)) :
    Tendsto (fun n => (full (y n) (h n) - finite (y n) (h n) (T n))/h n) atTop (𝓝 0) := by
  have big : Tendsto (fun n => h n*T n) atTop atTop := by
    apply (hh.pos_mul_atTop q (tendsto_log_atTop.comp ht)).congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 1)] with n t
    exact div_mul_cancel₀ _ (log_pos t).ne'
  let x (i : Fin 18) (n : ℕ) := y n + i.val*h n
  have g (i : Fin 18) : Tendsto (fun n =>
      (prime (x i n)-2*F (x i n) (T n))/h n * alt i) atTop (𝓝 0) := by
    have l : Tendsto (fun n => x i n*T n/log (T n)) atTop (𝓝 (c+i.val*d)) := by
      simpa only [x,add_mul,add_div,mul_assoc,mul_div_assoc] using hy.add (hh.const_mul (i.val : ℝ))
    have u := (point rh (x i) h T _ (by positivity : 0 < c+i.val*d)
      (fun n => by unfold x; have := a n; have := b n; positivity) b ht big l).mul_const (alt i)
    rwa [zero_mul] at u
  have r := (tendsto_finsetSum Finset.univ (fun i _ => g i)).div_const (18:ℝ)
  simp only [Finset.sum_const_zero,zero_div] at r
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

#print axioms point
#print axioms critical
end
end NativeSlotCriticalHeight
