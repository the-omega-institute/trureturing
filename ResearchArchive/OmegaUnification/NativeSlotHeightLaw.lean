import NativeSlotLogLaw
import NativeSlotPrimeHalf
namespace NativeSlotHeightLaw
open Real Filter NativeSlotPrimeArc NativeSlotPrimeSeries NativeSlotCycle NativeSlotAllAngles
open NativeSlotTail NativeSlotWave
open scoped Topology
noncomputable section

def finite (y h T : ℝ) :=
  (∑ i : Fin 18, 2 * F (y+i.val*h) T * alt i)/18

def full (y h : ℝ) := ∑' k, response y h k

theorem estimate (rh : RiemannHypothesis) (y h T : ℝ) (a : 0 < y) (b : 0 < h) :
    |full y h - finite y h T| ≤ 2*(Z-M T) := by
  unfold full finite
  rw [(spectral rh _ _ a b.le).tsum_eq]
  unfold dot sample
  rw [← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos (by norm_num : (0:ℝ)<18),
      div_le_iff₀ (by norm_num)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have e (i : Fin 18) :
      |prime (y+i.val*h) * alt i - 2 * F (y+i.val*h) T * alt i| ≤ 2*(Z-M T) := by
    rw [← sub_mul,abs_mul,show |alt i| = 1 by simp [alt,abs_pow],mul_one]
    exact NativeSlotPrimeHalf.truncation rh _ _ (by positivity)
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => e i)).trans
  norm_num
  linarith

theorem envelope (T h : ℕ → ℝ) (c : ℝ) (ht : Tendsto T atTop atTop)
    (hc : Tendsto (fun n => log (T n)/(T n*h n)) atTop (𝓝 c)) :
    Tendsto (fun n => 2*(Z-M (T n))/h n) atTop (𝓝 (c/π)) := by
  have u := ((NativeSlotTail.tail.comp ht).mul hc).const_mul 2
  rw [show 2*(1/(2*π)*c) = c/π by field_simp] at u
  apply u.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 1)] with n hn
  have l := (log_pos hn).ne'
  have p : 0 < T n := by linarith
  simp only [Function.comp_apply]
  by_cases b : h n = 0
  · simp [b]
  field_simp

theorem normalized (rh : RiemannHypothesis) (y h T : ℝ) (a : 0 < y) (b : 0 < h) :
    |full y h/h - finite y h T/h| ≤ 2*(Z-M T)/h := by
  rw [← sub_div,abs_div,abs_of_pos b]
  exact div_le_div_of_nonneg_right (estimate rh y h T a b) b.le

theorem vanishes (rh : RiemannHypothesis) (y h T : ℕ → ℝ)
    (a : ∀ n, 0 < y n) (b : ∀ n, 0 < h n) (ht : Tendsto T atTop atTop)
    (hc : Tendsto (fun n => log (T n)/(T n*h n)) atTop (𝓝 0)) :
    Tendsto (fun n => full (y n) (h n)/h n - finite (y n) (h n) (T n)/h n)
      atTop (𝓝 0) := by
  have g := envelope T h 0 ht hc
  rw [zero_div] at g
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [Real.dist_eq,sub_zero]; exact normalized rh _ _ _ (a n) (b n)) g

theorem retains (rh : RiemannHypothesis) (y h T : ℕ → ℝ) (c : ℝ)
    (a : ∀ n, 0 < y n) (b : ∀ n, 0 < h n) (ht : Tendsto T atTop atTop)
    (hc : Tendsto (fun n => log (T n)/(T n*h n)) atTop (𝓝 c))
    (r : Tendsto (fun n => y n + 17*h n) atTop (𝓝 0)) :
    ∃ D : ℝ, ∀ᶠ n in atTop,
      |finite (y n) (h n) (T n)/h n + log (y n + 17*h n)/4| < D := by
  obtain ⟨B,d,hd,w⟩ := NativeSlotLogLaw.law rh
  refine ⟨B+c/π+1,?_⟩
  filter_upwards [r.eventually_lt_const hd,
    (envelope T h c ht hc).eventually_lt_const (show c/π < c/π+1 by linarith)] with n rn hn
  have l := abs_lt.mp (w _ _ (a n) (b n) rn)
  have m := abs_le.mp (normalized rh _ _ (T n) (a n) (b n))
  unfold full at m
  rw [abs_lt]
  constructor <;> linarith

#print axioms retains
#print axioms vanishes
#print axioms estimate
#print axioms envelope
end
end NativeSlotHeightLaw
