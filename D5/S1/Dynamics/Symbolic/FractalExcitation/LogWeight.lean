/- GID: D5/S1/Dynamics/Symbolic/FractalExcitation/LogWeight
   generality: G
   mirror-B: D5/B/S1/Dynamics/Symbolic/FractalExcitation/LogWeight
   mirror-E: none(waiver:no external mirror)
   anchors: []
   utility: none
   digest: Prove exponential flipped-bit growth for every fractal-generator witness. -/

import D5.S1.Dynamics.Symbolic.FractalExcitation.WeightBounds
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Logarithmic form of the flipped-bit weight bounds
-/

set_option autoImplicit false

namespace D5.S1.Dynamics.Symbolic.FractalExcitation

open Asymptotics Filter

private theorem log_weight_isTheta (w : ℕ → ℕ) (a C t r₀ : ℕ)
    (ha : 0 < a) (hC : 0 < C) (ht : 2 ≤ t)
    (upper : ∀ r, w r ≤ C * t ^ r) (lower : ∀ r, r₀ ≤ r → 2 ^ r ≤ a * w r) :
    (fun r => Real.log (w r : ℝ)) =Θ[atTop] (fun r : ℕ => (r : ℝ)) := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hC' : 0 < (C : ℝ) := by exact_mod_cast hC
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hlogC : 0 ≤ Real.log (C : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ C by omega))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨R, hR⟩ := exists_nat_ge (2 * Real.log (a : ℝ) / Real.log 2)
  have eventual : ∀ᶠ r : ℕ in atTop,
      0 ≤ Real.log (w r : ℝ) ∧
      Real.log (w r : ℝ) ≤ (Real.log (C : ℝ) + Real.log (t : ℝ)) * (r : ℝ) ∧
      (r : ℝ) * Real.log 2 / 2 ≤ Real.log (w r : ℝ) := by
    filter_upwards [eventually_ge_atTop r₀, eventually_ge_atTop R,
      eventually_ge_atTop (1 : ℕ)] with r hr hRr hr1
    have hl := lower r hr
    have hw : 0 < w r := by
      by_contra! hw
      have hn : 0 < (2 : ℕ) ^ r := Nat.two_pow_pos r
      rw [Nat.eq_zero_of_le_zero hw, Nat.mul_zero] at hl
      omega
    have hw' : 0 < (w r : ℝ) := by exact_mod_cast hw
    have hu' : (w r : ℝ) ≤ (C : ℝ) * (t : ℝ) ^ r := by exact_mod_cast upper r
    have hl' : (2 : ℝ) ^ r ≤ (a : ℝ) * (w r : ℝ) := by exact_mod_cast hl
    have huLog := Real.log_le_log hw' hu'
    rw [Real.log_mul hC'.ne' (pow_ne_zero _ ht'.ne'), Real.log_pow] at huLog
    have hlLog := Real.log_le_log (pow_pos (by norm_num) _) hl'
    rw [Real.log_pow, Real.log_mul ha'.ne' hw'.ne'] at hlLog
    have hRr' : (R : ℝ) ≤ (r : ℝ) := by exact_mod_cast hRr
    have hscale := (div_le_iff₀ hlog2).mp (hR.trans hRr')
    have hr1' : 1 ≤ (r : ℝ) := by exact_mod_cast hr1
    have hconst := mul_le_mul_of_nonneg_left hr1' hlogC
    refine ⟨Real.log_nonneg (by exact_mod_cast (show 1 ≤ w r by omega)), ?_, ?_⟩
    · rw [add_mul]
      linarith only [huLog, hconst]
    · linarith only [hlLog, hscale]
  constructor
  · apply isBigO_iff.mpr
    refine ⟨Real.log (C : ℝ) + Real.log (t : ℝ), eventual.mono ?_⟩
    intro r hr
    simpa [Real.norm_eq_abs, abs_of_nonneg hr.1] using hr.2.1
  · apply isBigO_iff.mpr
    refine ⟨2 / Real.log 2, eventual.mono ?_⟩
    intro r hr
    simp only [Real.norm_eq_abs, abs_of_nonneg hr.1, abs_of_nonneg (show 0 ≤ (r : ℝ) by positivity)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hr.2.2 |>.trans_eq (mul_comm _ _)

/-- For each witness, the weight of the constructed family grows exponentially. -/
theorem log_weight_isTheta_of_witness {q m : ℕ} (H : Config q →ₗ[Laurent] Config m)
    (f : Laurent) (p : Config q) (e : Config m)
    (hf : f ≠ 0) (hp : H p = f • e) (he : e ∉ Set.range H) :
    (fun r => Real.log (weight (f ^ (2 ^ r - 1) • p) : ℝ)) =Θ[atTop]
      (fun r : ℕ => (r : ℝ)) := by
  have hp' := (nonzero_witness H f p e hf hp he).2
  have hpos : 0 < weight p := by
    apply Finset.card_pos.mpr
    apply Finsupp.support_nonempty_iff.mpr
    intro hz
    exact hp' (labelled.injective (by simpa using hz))
  have hrad : 1 ≤ radius H := le_max_left _ _
  have ht := generator_card_ge_two H f p e hf hp he
  refine log_weight_isTheta (fun r => weight (f ^ (2 ^ r - 1) • p))
    (4 * radius H) (weight p) f.coeff.support.card (2 * diameter e)
    (Nat.mul_pos (by omega) (by omega)) hpos ht
    (fun r => (remark_2_11_bounds H f p e hf hp he r).2.1) ?_
  intro r hr
  have hpow : r < (2 : ℕ) ^ r := Nat.lt_two_pow_self
  exact weight_lower_exponential H f p e hf hp he r
    (max_le (by omega) (by omega)) _
    (remark_2_11_bounds H f p e hf hp he r).1

/-- Each fractal generator admits a family as in Remark 2.11. -/
theorem remark_2_11_log_weight {q m : ℕ} (H : Config q →ₗ[Laurent] Config m)
    (f : Laurent) (hf : FractalGenerator H f) :
    ∃ (e : Config m) (E : ℕ → Config q), e ∉ Set.range H ∧
      (∀ r, H (E r) = f ^ (2 ^ r) • e) ∧
      (fun r => Real.log (weight (E r) : ℝ)) =Θ[atTop] (fun r : ℕ => (r : ℝ)) := by
  obtain ⟨hfn, p, e, hp, he⟩ := hf
  exact ⟨e, fun r => f ^ (2 ^ r - 1) • p, he,
    fun r => (remark_2_11_bounds H f p e hfn hp he r).1,
    log_weight_isTheta_of_witness H f p e hfn hp he⟩

end D5.S1.Dynamics.Symbolic.FractalExcitation
