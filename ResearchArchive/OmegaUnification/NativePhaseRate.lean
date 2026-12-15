import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp

namespace NativeWords
open Real Filter

theorem encoded_radius (t y z θ : ℝ) (hc : cos θ ≠ 0)
    (h : y^2+z^2 = (1+t^2)*(tan θ)^2) :
    let a := 1 / √(1+t^2+y^2+z^2)
    (a*y)^2+(a*z)^2 = sin θ ^ 2 := by
  dsimp only
  rw [mul_pow, mul_pow, ← mul_add, div_pow, sq_sqrt (by positivity), one_pow,
    add_assoc (1+t^2), h, tan_eq_sin_div_cos]
  have hd : 0 < 1+t^2+(1+t^2)*(sin θ / cos θ)^2 := by positivity
  rw [one_div, inv_mul_eq_div, div_eq_iff hd.ne']
  field_simp
  linear_combination -(sin θ)^2 * Real.sin_sq_add_cos_sq θ

theorem small_phase (θ : ℝ) (h : |θ| < π/2) :
    cos θ ≠ 0 ∧ 2/π * |θ| ≤ |sin θ| ∧ |sin θ| ≤ |θ| := by
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  refine ⟨(cos_pos_of_mem_Ioo ⟨hl,hu⟩).ne',?_,abs_sin_le_abs⟩
  have hw := Real.mul_le_sin (abs_nonneg θ) h.le
  rcases le_total 0 θ with hp | hn
  · rw [abs_of_nonneg hp] at hw ⊢
    exact hw.trans (le_abs_self _)
  · rw [abs_of_nonpos hn,sin_neg] at hw
    rw [abs_of_nonpos hn]
    exact hw.trans (neg_le_abs _)

theorem phase_bounds (a : ℝ) (ha : |a| < 64) :
    cos (π*a/128) ≠ 0 ∧
      |a|/64 ≤ |sin (π*a/128)| ∧ |sin (π*a/128)| ≤ π/128*|a| := by
  have he : |π*a/128| = π/128*|a| := by
    rw [abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos (by norm_num : (0:ℝ)<128)]
    ring
  have hx : |π*a/128| < π/2 := by
    rw [he]
    linarith [mul_lt_mul_of_pos_left ha pi_pos]
  obtain ⟨hc,hl,hu⟩ := small_phase _ hx
  rw [he] at hl hu
  have h : 2/π*(π/128*|a|) = |a|/64 := by field_simp; ring
  exact ⟨hc,h ▸ hl,hu⟩

theorem phase_rate (a B : ℕ → ℝ) (ha : ∀ᶠ n in atTop, |a n| < 64)
    (hb : ∀ᶠ n in atTop, 0 ≤ B n) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, |a n| ≤ C*B n) ↔
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, sin (π*a n/128)^2 ≤ (C*B n)^2) := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨π/128*C,by positivity,?_⟩
    filter_upwards [ha,h] with n hn hu
    have hs := (phase_bounds _ hn).2.2.trans
      (mul_le_mul_of_nonneg_left hu (by positivity))
    rw [← mul_assoc] at hs
    exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hs 2)
  · rintro ⟨C,hC,h⟩
    refine ⟨64*C,by positivity,?_⟩
    filter_upwards [ha,hb,h] with n hn bn hu
    have hs : |sin (π*a n/128)| ≤ C*B n := by
      nlinarith [sq_abs (sin (π*a n/128)),mul_nonneg hC bn]
    linarith [(phase_bounds _ hn).2.1]

#print axioms phase_rate
#print axioms phase_bounds
#print axioms encoded_radius
#print axioms small_phase
end NativeWords
