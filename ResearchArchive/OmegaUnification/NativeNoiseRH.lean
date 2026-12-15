import NativeGeometryRH
import NativeTurnSharp

namespace NativeWords
open Filter Real NativeFourAxis
open scoped Topology
noncomputable section

theorem all_angles_noise (t r ε : ℝ) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    (∃ x : ℝ, ∀ α, |phaseBudget t r α - x| ≤ ε) ↔ spread t r / 2 ≤ ε := by
  rcases hr.eq_or_lt with h|h
  · subst r
    simp only [spread, phaseBudget, zero_mul, sub_self, zero_div]
    exact ⟨fun ⟨x,hx⟩ => (abs_nonneg _).trans (hx 0),
      fun he => ⟨budgetCube t 0 0, fun _ => by simpa using he⟩⟩
  exact common_noise_iff t r ε ht h

theorem noise_comparison (t y : ℝ) (ht : 0 ≤ t) :
    budgetCube t y 0 / 8 ≤ spread t |y| / 2 ∧
    spread t |y| / 2 ≤ budgetCube t y 0 / 2 := by
  have he : budgetCube t y 0 = phaseBudget t |y| 0 := by
    simp only [phaseBudget, cos_zero, sin_zero, mul_one, mul_zero]
    exact (budget_class _ _ _ _ _ (by simp)).mpr (Or.inl (by simp))
  rw [he]
  rcases (abs_nonneg y).eq_or_lt with h|h
  · rw [← h]
    have hp : 0 ≤ (scaleFactor t 0 0*t)^3 := by unfold scaleFactor; positivity
    simp [spread,phaseBudget,budgetCube,max_eq_left (neg_nonpos.mpr hp)]
  rw [axis_maximum _ _ ht h, spread_formula _ _ ht h]
  have hs : √2 ≤ 3/2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hm : max (√2/4) (√2/2-(t/|y|)^3) ≤ 3/4 :=
    max_le (by linarith) (by linarith [show 0 ≤ (t/|y|)^3 by positivity])
  have hn : 0 ≤ max (√2/4) (√2/2-(t/|y|)^3) := le_max_of_le_left (by positivity)
  have hp : 0 ≤ (scaleFactor t |y| 0*|y|)^3 := by unfold scaleFactor; positivity
  constructor
  · linarith [mul_le_mul_of_nonneg_left hm hp]
  · linarith [mul_nonneg hp hn]

theorem small_axis (S : Finset ℕ) (k : ℕ → ℤ) :
    ∀ᶠ n : ℕ in atTop, ‖vec (1/(n:ℝ)) (transverse S k n) 0‖ ≤ 1/1024 := by
  have ht : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have ha : Tendsto (fun n => π * residual S k n / 128) atTop (𝓝 0) := by
    simpa using ((residual_zero S k).const_mul π).div_const (128:ℝ)
  have hu : Tendsto (transverse S k) atTop (𝓝 0) := by
    have htan := ((continuousAt_tan (x := 0)).mpr (by simp)).tendsto.comp ha
    unfold transverse
    simpa [Function.comp_def] using (((ht.pow 2).const_add 1).sqrt.mul htan)
  filter_upwards [((ht.pow 2).add (hu.pow 2)).eventually (gt_mem_nhds
    (show (0:ℝ)^2 + 0^2 < (1/1024 : ℝ)^2 by norm_num))] with n hn
  nlinarith [vec_sq (1/(n:ℝ)) (transverse S k n) 0]

theorem noise_rate_iff_rh (S : Finset ℕ) (k : ℕ → ℤ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      spread (1/(n:ℝ)) |transverse S k n| / 2 ≤ C * windowRate n ^ 3) ↔
      RiemannHypothesis := by
  rw [← rotated_iff_rh S k 0]
  simp only [rotatedBudget, Pi.zero_apply, cos_zero, sin_zero, mul_one, mul_zero]
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨8*C+1,by positivity,?_⟩
    filter_upwards [small_axis S k,h] with n hx hn
    have hw : 0 ≤ windowRate n := by unfold windowRate; positivity
    apply (exact_budget _ _ _ _ (by positivity) (by positivity) hx).mpr
    rw [mul_pow]
    have hc : 8*C ≤ (8*C+1)^3 := by
      nlinarith [show 0 ≤ C^3 by positivity]
    apply le_trans _ (mul_le_mul_of_nonneg_right hc (pow_nonneg hw 3))
    linarith [(noise_comparison (1/(n:ℝ)) (transverse S k n) (by positivity)).1]
  · rintro ⟨C,hC,h⟩
    refine ⟨C^3,by positivity,?_⟩
    filter_upwards [small_axis S k,h] with n hx hn
    have hw : 0 ≤ windowRate n := by unfold windowRate; positivity
    have hb := (exact_budget _ _ _ _ (by positivity) (by positivity) hx).mp hn
    rw [mul_pow] at hb
    linarith [(noise_comparison (1/(n:ℝ)) (transverse S k n) (by positivity)).2,
      show 0 ≤ C^3 * windowRate n ^ 3 by positivity]

theorem common_reading_iff_rh (S : Finset ℕ) (k : ℕ → ℤ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∃ x : ℝ, ∀ α : ℝ,
      |phaseBudget (1/(n:ℝ)) |transverse S k n| α - x| ≤ C * windowRate n ^ 3) ↔
      RiemannHypothesis := by
  rw [← noise_rate_iff_rh S k]
  exact exists_congr fun C => and_congr_right fun _ =>
    eventually_congr (Eventually.of_forall fun n =>
      all_angles_noise _ _ _ (by positivity) (abs_nonneg _))

theorem two_angle_test (S : Finset ℕ) (n : ℕ) (ε : ℝ) :
    (∃ x : ℝ, ∀ (k : ℕ → ℤ) (α : ℝ),
      |phaseBudget (1/(n:ℝ)) |transverse S k n| α - x| ≤ ε) ↔
    (∃ x : ℝ, |phaseBudget (1/(n:ℝ)) |transverse S 0 n| 0 - x| ≤ ε ∧
      |phaseBudget (1/(n:ℝ)) |transverse S 0 n| (π/4) - x| ≤ ε) := by
  constructor
  · exact fun ⟨x,h⟩ => ⟨x,h 0 0,h 0 (π/4)⟩
  rintro ⟨x,h₁,h₂⟩
  obtain ⟨z,hz⟩ := (all_angles_noise (1/(n:ℝ)) |transverse S 0 n| ε
    (by positivity) (abs_nonneg _)).mpr (by
      unfold spread
      linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).1])
  refine ⟨z,fun k α => ?_⟩
  have he : transverse S k n = transverse S 0 n := by
    simp only [transverse,residual,three_shift]
  rw [he]
  exact hz α

theorem two_angle_iff_rh (S : Finset ℕ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∃ x : ℝ,
      |phaseBudget (1/(n:ℝ)) |transverse S 0 n| 0 - x| ≤ C * windowRate n ^ 3 ∧
      |phaseBudget (1/(n:ℝ)) |transverse S 0 n| (π/4) - x| ≤ C * windowRate n ^ 3) ↔
      RiemannHypothesis := by
  rw [← common_reading_iff_rh S 0]
  refine exists_congr fun C => and_congr_right fun _ =>
    eventually_congr (Eventually.of_forall fun n => ?_)
  rw [← two_angle_test]
  constructor
  · exact fun ⟨x,h⟩ => ⟨x,h 0⟩
  · rintro ⟨x,h⟩
    refine ⟨x,fun k α => ?_⟩
    have he : transverse S k n = transverse S 0 n := by
      simp only [transverse,residual,three_shift]
    rw [he]
    exact h α

#print axioms two_angle_test
#print axioms two_angle_iff_rh
#print axioms noise_rate_iff_rh
#print axioms common_reading_iff_rh
end
end NativeWords
