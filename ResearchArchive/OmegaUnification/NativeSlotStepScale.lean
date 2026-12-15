import NativeSlotSignedRange
namespace NativeSlotStepScale
open Real Filter NativeSlotSharpEndpoint NativeSlotSignedRange
open NativeSlotHeightLaw NativeSlotPrimeSeries NativeSlotWave
open scoped Topology
noncomputable section

theorem scale (rh : RiemannHypothesis) (h g T y : ℕ → ℝ) (d e L : ℝ)
    (p : 0 < d) (q : 0 < e) (a : ∀ n, 0 < h n) (b : ∀ n, 0 < g n)
    (ht : Tendsto T atTop atTop)
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d))
    (hg : Tendsto (fun n => g n*T n/log (T n)) atTop (𝓝 e))
    (u : ∀ n, 0 < y n) (v : Tendsto (fun n => y n*T n/log (T n)) atTop (𝓝 0))
    (w : Tendsto (err y h T) atTop (𝓝 L)) :
    Tendsto (err y g T) atTop (𝓝 (L*d/e)) := by
  have r := residual rh y h T d p u a ht v hh
  have s := residual rh y g T e q u b ht v hg
  have j := (((w.sub r).mul hh).div hg q.ne').add s
  rw [sub_zero,add_zero] at j
  apply j.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 1)] with n hn
  have l := log_pos hn
  have t := zero_lt_one.trans hn
  have m := a n
  have k := b n
  simp only [Pi.div_apply,err,sub_sub_cancel]
  field_simp
  ring

theorem rangeScale (rh : RiemannHypothesis) (h g T : ℕ → ℝ) (d e L : ℝ)
    (p : 0 < d) (q : 0 < e) (a : ∀ n, 0 < h n) (b : ∀ n, 0 < g n)
    (ht : Tendsto T atTop atTop)
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d))
    (hg : Tendsto (fun n => g n*T n/log (T n)) atTop (𝓝 e)) :
    L ∈ attain h T ↔ L*d/e ∈ attain g T := by
  constructor
  · rintro ⟨y,u,v,w⟩
    exact ⟨y,u,v,scale rh h g T y d e L p q a b ht hh hg u v w⟩
  · rintro ⟨y,u,v,w⟩
    have l := scale rh g h T y e d _ q p b a ht hg hh u v w
    rw [div_mul_cancel₀ _ q.ne',mul_div_cancel_right₀ _ p.ne'] at l
    exact ⟨y,u,v,l⟩

theorem minimum (rh : RiemannHypothesis) (h g T : ℕ → ℝ) (d e m : ℝ)
    (p : 0 < d) (q : 0 < e) (a : ∀ n, 0 < h n) (b : ∀ n, 0 < g n)
    (ht : Tendsto T atTop atTop)
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d))
    (hg : Tendsto (fun n => g n*T n/log (T n)) atTop (𝓝 e))
    (hm : IsLeast (attain h T) m) : IsLeast (attain g T) (m*d/e) := by
  refine ⟨(rangeScale rh h g T d e m p q a b ht hh hg).mp hm.1,?_⟩
  intro x hx
  have k := hm.2 ((rangeScale rh g h T e d x q p b a ht hg hh).mp hx)
  exact (div_le_iff₀ q).mpr ((le_div_iff₀ p).mp k)

#print axioms minimum
#print axioms scale
#print axioms rangeScale
end
end NativeSlotStepScale
