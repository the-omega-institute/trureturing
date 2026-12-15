import NativeSlotStepScale
namespace NativeSlotHeightChange
open Real Filter NativeSlotSharpEndpoint NativeSlotSignedRange NativeSlotTail NativeSlotShell
open NativeSlotHeightLaw NativeSlotPrimeSeries NativeSlotWave
open scoped Topology
noncomputable section

theorem changeBound (x T U : ℝ) : |F x T - F x U| ≤ |M T - M U| := by
  have m : Monotone (fun U => M U - F x U) := by
    intro a b hab
    dsimp only [M,mass,F]
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro ρ hr
      simp only [Set.Finite.mem_toFinset,Zeta23.zerosIn,Set.mem_ofPred_eq] at hr ⊢
      exact ⟨hr.1,hr.2.1,hr.2.2.trans hab⟩
    · intro ρ _ _
      exact sub_nonneg.mpr (mul_le_of_le_one_right (by positivity) (cos_le_one _))

  have g (a b : ℝ) (h : a ≤ b) : |F x b - F x a| ≤ |M b - M a| := by
    have j := monoWave x h
    have k := m h
    rw [abs_of_nonneg (sub_nonneg.mpr (NativeSlotTail.mono h)),abs_le]
    constructor <;> linarith
  rcases le_total T U with h|h
  · rw [abs_sub_comm,abs_sub_comm (M T)]
    exact g T U h
  exact g U T h

theorem moveScale (T U h : ℕ → ℝ) (d : ℝ) (ht : Tendsto T atTop atTop)
    (hu : Tendsto U atTop atTop) (r : Tendsto (fun n => U n / T n) atTop (𝓝 1))
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d)) :
    Tendsto (fun n => h n*U n/log (U n)) atTop (𝓝 d) := by
  have l := ((r.log one_ne_zero).div_atTop (tendsto_log_atTop.comp ht)).add_const 1
  rw [zero_add] at l
  have j := (hh.mul r).div l one_ne_zero
  rw [mul_one,div_one] at j
  apply j.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 1),hu.eventually (eventually_gt_atTop 1)] with n a b
  have t := zero_lt_one.trans a
  have u := zero_lt_one.trans b
  have p := log_pos a
  have q := log_pos b
  simp only [Function.comp_apply,Pi.div_apply]
  rw [log_div u.ne' t.ne',show (log (U n)-log (T n))/log (T n)+1 = log (U n)/log (T n) by field_simp; ring]
  field_simp

theorem stable (rh : RiemannHypothesis) (T U h y : ℕ → ℝ) (d : ℝ)
    (p : 0 < d) (a : ∀ n, 0 < y n) (b : ∀ n, 0 < h n)
    (ht : Tendsto T atTop atTop) (hu : Tendsto U atTop atTop)
    (r : Tendsto (fun n => U n / T n) atTop (𝓝 1))
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d))
    (hy : Tendsto (fun n => y n*T n/log (T n)) atTop (𝓝 0)) :
    Tendsto (fun n => err y h T n - err y h U n) atTop (𝓝 0) := by
  have hg := moveScale T U h d ht hu r hh
  have v := moveScale T U y 0 ht hu r hy
  have g (A : ℕ → ℝ) (t : Tendsto A atTop atTop)
      (w : Tendsto (fun n => h n*A n/log (A n)) atTop (𝓝 d)) :
      Tendsto (fun n => 2*(Z-M (A n))/h n) atTop (𝓝 (d⁻¹/π)) := by
    apply envelope _ _ _ t
    simpa only [inv_div,mul_comm] using w.inv₀ p.ne'
  have l := ((g T ht hh).sub (g U hu hg)).abs
  rw [sub_self,abs_zero] at l
  have k : Tendsto (fun n => 2*(F (y n) (U n)-F (y n) (T n))/h n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ l
    filter_upwards with n
    rw [norm_eq_abs,← sub_div,← mul_sub,sub_sub_sub_cancel_left,
      abs_div,abs_div,abs_mul,abs_mul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (changeBound _ _ _) (abs_nonneg _)) (abs_nonneg _)
  have w := ((residual rh y h T d p a b ht hy hh).sub
    (residual rh y h U d p a b hu v hg)).add (k.div_const 18)
  rw [sub_zero,zero_div,zero_add] at w
  apply w.congr'
  filter_upwards with n
  unfold err
  ring

theorem sameRange (rh : RiemannHypothesis) (T U h : ℕ → ℝ) (d : ℝ)
    (p : 0 < d) (b : ∀ n, 0 < h n)
    (ht : Tendsto T atTop atTop) (hu : Tendsto U atTop atTop)
    (r : Tendsto (fun n => U n / T n) atTop (𝓝 1))
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d)) :
    attain h T = attain h U := by
  ext L
  constructor
  · rintro ⟨y,a,v,w⟩
    have l : Tendsto (err y h T) atTop (𝓝 L) := w
    have k := l.sub (stable rh T U h y d p a b ht hu r hh v)
    simp only [sub_sub_cancel,sub_zero] at k
    exact ⟨y,a,moveScale T U y 0 ht hu r v,k⟩
  · rintro ⟨y,a,v,w⟩
    have i : Tendsto (fun n => T n / U n) atTop (𝓝 1) := by
      simpa only [inv_div,inv_one] using r.inv₀ one_ne_zero
    have j := moveScale U T y 0 hu ht i v
    have l : Tendsto (err y h U) atTop (𝓝 L) := w
    have k := (stable rh T U h y d p a b ht hu r hh j).add l
    simp only [sub_add_cancel,zero_add] at k
    exact ⟨y,a,j,k⟩

#print axioms sameRange
#print axioms stable
end
end NativeSlotHeightChange
