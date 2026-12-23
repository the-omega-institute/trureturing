/- GID: D5/S3/Geometry/Lorentz/CenteredMasslessCFL
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/CenteredMasslessCFL
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strict-CFL centered massless triads have a zero input or output covector. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Lorentz.CenteredMasslessCFL

/-- The massless centered shell for a temporal angle and three spatial angles. -/
def OnShell (weight : Fin 3 → ℝ) (time : ℝ) (space : Fin 3 → ℝ) : Prop :=
  Real.sin time ^ 2 = ∑ i, weight i * Real.sin (space i) ^ 2

/-- Vanishing of every sine in the centered covector. -/
def CenteredZero (time : ℝ) (space : Fin 3 → ℝ) : Prop :=
  Real.sin time = 0 ∧ ∀ i, Real.sin (space i) = 0

private theorem phase_row {weight : Fin 3 → ℝ} {time : ℝ} {space : Fin 3 → ℝ}
    (h : OnShell weight time space) :
    Real.cos (2 * time) = (1 - ∑ i, weight i) +
      ∑ i, weight i * Real.cos (2 * space i) := by
  unfold OnShell at h
  simp only [Real.cos_two_mul_eq_one_sub, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three] at h
  linear_combination -2 * h

/-- The squared norm of a combination of the three temporal phase vectors. -/
private noncomputable def phaseNorm (u v z first second : ℝ) : ℝ :=
  (u + v * Real.cos (2 * first) + z * Real.cos (2 * (first + second))) ^ 2 +
  (v * Real.sin (2 * first) + z * Real.sin (2 * (first + second))) ^ 2

private theorem phaseNorm_eq (u v z first second : ℝ) :
    phaseNorm u v z first second =
      u ^ 2 + v ^ 2 + z ^ 2 +
      2 * u * v * Real.cos (2 * first) +
      2 * u * z * Real.cos (2 * (first + second)) +
      2 * v * z * Real.cos (2 * second) := by
  have hcross : Real.cos (2 * (first + second)) * Real.cos (2 * first) +
      Real.sin (2 * (first + second)) * Real.sin (2 * first) =
      Real.cos (2 * second) := by
    rw [← Real.cos_sub]
    congr 1
    ring
  unfold phaseNorm
  linear_combination v ^ 2 * Real.cos_sq_add_sin_sq (2 * first) +
    z ^ 2 * Real.cos_sq_add_sin_sq (2 * (first + second)) + 2 * v * z * hcross

/-- Equality of the Gram quadratic forms from the three shell relations. -/
private theorem phaseNorm_weighted {weight : Fin 3 → ℝ} {p₀ q₀ : ℝ} {p q : Fin 3 → ℝ}
    (hp : OnShell weight p₀ p) (hq : OnShell weight q₀ q)
    (hr : OnShell weight (p₀ + q₀) (fun i => p i + q i)) (u v z : ℝ) :
    (1 - ∑ i, weight i) * (u + v + z) ^ 2 +
      ∑ i, weight i * phaseNorm u v z (p i) (q i) =
        phaseNorm u v z p₀ q₀ := by
  have hp' := phase_row hp
  have hq' := phase_row hq
  have hr' := phase_row hr
  simp only [Fin.sum_univ_three] at hp' hq' hr'
  simp only [phaseNorm_eq, Fin.sum_univ_three]
  linear_combination -(2 * u * v) * hp' - (2 * v * z) * hq' - (2 * u * z) * hr'

/-- An explicit dependence of the three temporal phase vectors. -/
private theorem temporal_dependence (p q : ℝ) :
    phaseNorm (Real.sin (2 * q)) (-Real.sin (2 * (p + q))) (Real.sin (2 * p)) p q = 0 := by
  have hcos : Real.sin (2 * q) + -Real.sin (2 * (p + q)) * Real.cos (2 * p) +
      Real.sin (2 * p) * Real.cos (2 * (p + q)) = 0 := by
    simp only [mul_add, Real.sin_add, Real.cos_add]
    linear_combination -(Real.sin (2 * q)) * Real.sin_sq_add_cos_sq (2 * p)
  rw [phaseNorm, hcos]
  ring

private theorem dependence_sum (p q : ℝ) :
    Real.sin (2 * q) - Real.sin (2 * (p + q)) + Real.sin (2 * p) =
      4 * Real.sin p * Real.sin q * Real.sin (p + q) := by
  simp only [Real.sin_two_mul, Real.sin_add, Real.cos_add]
  linear_combination -(2 * Real.sin q * Real.cos q) * Real.sin_sq_add_cos_sq p -
    (2 * Real.sin p * Real.cos p) * Real.sin_sq_add_cos_sq q

private theorem centeredZero_of_time {weight : Fin 3 → ℝ} {time : ℝ} {space : Fin 3 → ℝ}
    (positive : ∀ i, 0 < weight i) (h : OnShell weight time space)
    (htime : Real.sin time = 0) : CenteredZero time space := by
  have hsum : ∑ i, weight i * Real.sin (space i) ^ 2 = 0 := by
    rw [← h, htime]
    norm_num
  refine ⟨htime, fun i => ?_⟩
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (positive j).le (sq_nonneg (Real.sin (space j))))).mp
      hsum i (Finset.mem_univ i)
  have hsquare := (mul_eq_zero.mp hterm).resolve_left (positive i).ne'
  exact mul_self_eq_zero.mp (by simpa only [pow_two] using hsquare)

/-- Three massless centered-shell modes at strict CFL have a centered-zero input or sum. -/
theorem strict_massless_centered_triad (weight : Fin 3 → ℝ)
    (positive : ∀ i, 0 < weight i) (strict : ∑ i, weight i < 1)
    (p₀ q₀ : ℝ) (p q : Fin 3 → ℝ)
    (hp : OnShell weight p₀ p) (hq : OnShell weight q₀ q)
    (hr : OnShell weight (p₀ + q₀) (fun i => p i + q i)) :
    CenteredZero p₀ p ∨ CenteredZero q₀ q ∨
      (Real.sin (p₀ + q₀) = 0 ∧ ∀ i, Real.sin (p i + q i) = 0) := by
  have hgram := phaseNorm_weighted hp hq hr
    (Real.sin (2 * q₀)) (-Real.sin (2 * (p₀ + q₀))) (Real.sin (2 * p₀))
  rw [temporal_dependence] at hgram
  have hspace : 0 ≤ ∑ i, weight i *
      phaseNorm (Real.sin (2 * q₀)) (-Real.sin (2 * (p₀ + q₀))) (Real.sin (2 * p₀))
        (p i) (q i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (positive i).le (by unfold phaseNorm; positivity)
  have hslack : 0 < 1 - ∑ i, weight i := sub_pos.mpr strict
  have hnonneg := mul_nonneg hslack.le (sq_nonneg (Real.sin (2 * q₀) -
    Real.sin (2 * (p₀ + q₀)) + Real.sin (2 * p₀)))
  have hprod : (1 - ∑ i, weight i) *
      (Real.sin (2 * q₀) - Real.sin (2 * (p₀ + q₀)) + Real.sin (2 * p₀)) ^ 2 = 0 := by
    simp only [← sub_eq_add_neg] at hgram
    exact le_antisymm (by linarith only [hgram, hspace]) hnonneg
  have hsquare := (mul_eq_zero.mp hprod).resolve_left hslack.ne'
  have hsum : Real.sin (2 * q₀) - Real.sin (2 * (p₀ + q₀)) +
      Real.sin (2 * p₀) = 0 :=
    mul_self_eq_zero.mp (by simpa only [pow_two] using hsquare)
  rw [dependence_sum] at hsum
  rcases mul_eq_zero.mp hsum with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (centeredZero_of_time positive hp
        ((mul_eq_zero.mp h).resolve_left (by norm_num)))
    · exact Or.inr (Or.inl (centeredZero_of_time positive hq h))
  · exact Or.inr (Or.inr (centeredZero_of_time positive hr h))

end D5.S3.Geometry.Lorentz.CenteredMasslessCFL
