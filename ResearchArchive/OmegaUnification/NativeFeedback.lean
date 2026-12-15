import NativePhaseRate
import NativeConcrete

namespace NativeWords
open Filter Real
open scoped Topology

theorem feedback_rate (a t y z B : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (ht : Tendsto t atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 ≤ t n) (hb : ∀ᶠ n in atTop, 0 ≤ B n)
    (h : ∀ᶠ n in atTop, y n ^ 2 + z n ^ 2 =
      (1 + t n ^ 2) * tan (π * a n / 128) ^ 2) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, |a n| ≤ C * B n) ↔
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ambiguity (t n) (y n) (z n) (C * B n)) := by
  have small : ∀ᶠ n in atTop, |a n| < 64 :=
    ha.abs.eventually (gt_mem_nhds (by norm_num))
  have phase : Tendsto (fun n => π * a n / 128) atTop (𝓝 0) := by
    simpa using (ha.const_mul π).div_const (128 : ℝ)
  have tanlim : Tendsto (fun n => tan (π * a n / 128)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((continuousAt_tan (x := 0)).mpr (by simp)).tendsto.comp phase
  have lim : Tendsto (fun n => t n ^ 2 + (1 + t n ^ 2) *
      tan (π * a n / 128) ^ 2) atTop (𝓝 0) := by
    simpa using (ht.pow 2).add (((ht.pow 2).const_add 1).mul (tanlim.pow 2))
  have ball : ∀ᶠ n in atTop, ‖vec (t n) (y n) (z n)‖ ≤ 1/1024 := by
    filter_upwards [h, lim.eventually (gt_mem_nhds
      (show (0:ℝ) < (1/1024 : ℝ)^2 by norm_num))] with n hn hu
    rw [← hn] at hu
    nlinarith only [hu,vec_sq (t n) (y n) (z n)]
  have he : ∀ᶠ n in atTop, radiusSq (t n) (y n) (z n) = sin (π*a n/128)^2 := by
    filter_upwards [h,small] with n hn hs
    exact encoded_radius _ _ _ _ (phase_bounds _ hs).1 hn
  rw [phase_rate a B small hb, ← budget_rate t y z B hp hb ball]
  constructor
  · rintro ⟨C,hC,hu⟩
    exact ⟨C,hC,(he.and hu).mono fun _ h' => h'.1.le.trans h'.2⟩
  · rintro ⟨C,hC,hu⟩
    exact ⟨C,hC,(he.and hu).mono fun _ h' => h'.1.ge.trans h'.2⟩

theorem logarithmic_rate (a y z : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, y n ^ 2 + z n ^ 2 =
      (1 + (1/(n:ℝ))^2) * tan (π*a n/128)^2) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, |a n| ≤ C * (log n ^ 2 / n)) ↔
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ambiguity (1/(n:ℝ)) (y n) (z n) (C * (log n ^ 2 / n))) := by
  refine feedback_rate a (fun n => 1/(n:ℝ)) y z (fun n => log n ^ 2 / n) ha
    ?_ (Eventually.of_forall fun n => by positivity)
    (Eventually.of_forall fun n => by positivity) h
  simp only [one_div]
  exact tendsto_natCast_atTop_atTop.inv_tendsto_atTop

#print axioms logarithmic_rate
#print axioms feedback_rate
end NativeWords
