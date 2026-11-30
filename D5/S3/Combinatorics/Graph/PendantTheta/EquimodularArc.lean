/- GID: D5/S3/Combinatorics/Graph/PendantTheta/EquimodularArc
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/PendantTheta/EquimodularArc
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The pendant theta equimodular locus has a nonreal arc outside the shifted unit circle. -/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A graph parametrization of the equimodular locus for the pendant theta family. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.PendantTheta.EquimodularArc

/-- The positive imaginary branch over the real coordinates from `-1` to `-1/2`. -/
noncomputable def equimodularArc (s : Set.Icc (0 : ℝ) (1 / 2)) : ℂ :=
  ⟨(s : ℝ) - 1, Real.sqrt (2 - (s : ℝ) ^ 2 + Real.sqrt (5 - 4 * (s : ℝ)))⟩

/-- The parametrization is continuous and injective. Its entire image is on the
equimodular locus, strictly above the real axis and strictly outside the shifted
unit circle. The parameter interval contains an interior point. -/
theorem equimodular_arc_spec :
    Continuous equimodularArc ∧ Function.Injective equimodularArc ∧
    (∀ s, ‖1 + equimodularArc s‖ ^ 2 = ‖1 + 2 * equimodularArc s‖ ∧
      0 < (equimodularArc s).im ∧ 1 < ‖1 + equimodularArc s‖) ∧
    ∃ s : Set.Icc (0 : ℝ) (1 / 2), (s : ℝ) ∈ Set.Ioo 0 (1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Continuous (Complex.equivRealProdCLM.symm ∘
      fun s : Set.Icc (0 : ℝ) (1 / 2) =>
        ((s : ℝ) - 1, Real.sqrt (2 - (s : ℝ) ^ 2 + Real.sqrt (5 - 4 * (s : ℝ)))))
    exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)
  · intro s₁ s₂ h
    apply Subtype.ext
    have hre := congrArg Complex.re h
    change (s₁ : ℝ) - 1 = (s₂ : ℝ) - 1 at hre
    exact sub_left_injective hre
  · intro s
    let t : ℝ := s
    let r := Real.sqrt (5 - 4 * t)
    let y := Real.sqrt (2 - t ^ 2 + r)
    have ht₀ : 0 ≤ t := s.property.1
    have ht₁ : t ≤ 1 / 2 := s.property.2
    have ht_sq : t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ ht₀ ht₁ 2
    have hr_arg : 0 < 5 - 4 * t := by linarith
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_arg
    have hr_sq : r ^ 2 = 5 - 4 * t := Real.sq_sqrt hr_arg.le
    have hy_arg : 0 < 2 - t ^ 2 + r := by linarith
    have hy_pos : 0 < y := Real.sqrt_pos.mpr hy_arg
    have hy_sq : y ^ 2 = 2 - t ^ 2 + r := Real.sq_sqrt hy_arg.le
    have hz : equimodularArc s = ⟨t - 1, y⟩ := rfl
    have hleft : 1 + equimodularArc s = ⟨t, y⟩ := by
      rw [hz]
      apply Complex.ext <;> simp [Complex.add_re, Complex.add_im]
    have hright : 1 + 2 * equimodularArc s = ⟨2 * t - 1, 2 * y⟩ := by
      rw [hz, two_mul]
      apply Complex.ext <;> simp [Complex.add_re, Complex.add_im] <;> ring
    have norm_sq (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [pow_two]
    have hleft_sq : ‖1 + equimodularArc s‖ ^ 2 = 2 + r := by
      rw [hleft, norm_sq, hy_sq]
      ring
    refine ⟨?_, hy_pos, ?_⟩
    · apply (pow_left_inj₀ (sq_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
      rw [hleft_sq, hright, norm_sq, mul_pow, hy_sq]
      linear_combination hr_sq
    · rw [← one_lt_sq_iff₀ (norm_nonneg _), hleft_sq]
      linarith
  · exact ⟨⟨1 / 4, by constructor <;> norm_num⟩, by constructor <;> norm_num⟩

end D5.S3.Combinatorics.Graph.PendantTheta.EquimodularArc
