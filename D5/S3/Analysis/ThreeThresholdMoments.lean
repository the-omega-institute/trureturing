/- GID: D5/S3/Analysis/ThreeThresholdMoments
   generality: G
   mirror-B: D5/B/S3/Analysis/ThreeThresholdMoments
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Fin]
   utility: none
   digest: Mixed moment cancellation and cubic residual for three distinct thresholds. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Mixed-moment cancellation for two coupling profiles on three distinct real thresholds. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace D5.S3.Analysis.ThreeThresholdMoments

/-- The signed cyclic threshold differences span the kernel of mass and first moment. -/
def stencil (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ![x 2 - x 1, x 0 - x 2, x 1 - x 0] i

/-- The oriented product of the pairwise threshold differences. -/
def vandermonde (x : Fin 3 → ℝ) : ℝ :=
  (x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1)

/-- The signed first and second power differences both have zero mass and first moment. -/
def Cancels (x u v : Fin 3 → ℝ) : Prop :=
  (∑ i, (u i - v i)) = 0 ∧
  (∑ i, x i * (u i - v i)) = 0 ∧
  (∑ i, (u i ^ 2 - v i ^ 2)) = 0 ∧
  (∑ i, x i * (u i ^ 2 - v i ^ 2)) = 0

private theorem eq_scalar_stencil (x f : Fin 3 → ℝ) (h : x 2 ≠ x 1)
    (hmass : (∑ i, f i) = 0) (hmoment : (∑ i, x i * f i) = 0) (i : Fin 3) :
    f i = (f 0 / (x 2 - x 1)) * stencil x i := by
  have h21 : x 2 - x 1 ≠ 0 := sub_ne_zero.mpr h
  simp [Fin.sum_univ_succ] at hmass hmoment
  fin_cases i <;> simp [stencil] <;> field_simp
  · linear_combination x 2 * hmass - hmoment
  · linear_combination hmoment - x 1 * hmass

private theorem cancels_stencil (x : Fin 3 → ℝ) (c l : ℝ) :
    Cancels x (fun i => c + l * stencil x i) (fun i => c - l * stencil x i) := by
  unfold Cancels
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.succ_zero_eq_one]
  norm_num [stencil]
  exact ⟨by ring, by ring, by ring, by ring⟩

private theorem cubic_stencil (x : Fin 3 → ℝ) (c l α β γ : ℝ) :
    (∑ i, ((α + β * x i + γ * (c + l * stencil x i)) ^ 3 -
      (α + β * x i + γ * (c - l * stencil x i)) ^ 3)) / 6 =
      vandermonde x * (β ^ 2 * γ * l - (γ * l) ^ 3) := by
  simp [Fin.sum_univ_succ, stencil, vandermonde]
  ring

/-- At distinct thresholds, nonidentical profiles with the four cancellations share a constant
center and opposite stencil shifts. The affine cubic difference is independent of that center. -/
theorem cancels_iff (x u v : Fin 3 → ℝ) (hx : Function.Injective x) :
    Cancels x u v ↔
      u = v ∨ ∃ c l : ℝ, l ≠ 0 ∧
        u = (fun i => c + l * stencil x i) ∧
        v = (fun i => c - l * stencil x i) ∧
        ∀ α β γ : ℝ,
          (∑ i, ((α + β * x i + γ * u i) ^ 3 - (α + β * x i + γ * v i) ^ 3)) / 6 =
            vandermonde x * (β ^ 2 * γ * l - (γ * l) ^ 3) := by
  constructor
  · rintro ⟨hm, hxm, hs, hxs⟩
    by_cases huv : u = v
    · exact Or.inl huv
    · right
      have h21 : x 2 ≠ x 1 := fun h => (by decide : (2 : Fin 3) ≠ 1) (hx h)
      let d := (u 0 - v 0) / (x 2 - x 1)
      have hd (i : Fin 3) : u i - v i = d * stencil x i :=
        eq_scalar_stencil x (fun j => u j - v j) h21 hm hxm i
      have hd0 : d ≠ 0 := by
        intro hz
        apply huv
        funext i
        exact sub_eq_zero.mp (by simpa [hz] using hd i)
      have hdq (i : Fin 3) :
          u i ^ 2 - v i ^ 2 = (u 0 + v 0) * (d * stencil x i) := by
        calc
          _ = ((u 0 ^ 2 - v 0 ^ 2) / (x 2 - x 1)) * stencil x i :=
            eq_scalar_stencil x (fun j => u j ^ 2 - v j ^ 2) h21 hs hxs i
          _ = _ := by unfold d; ring
      have hw (i : Fin 3) : stencil x i ≠ 0 := by
        have h02 : x 0 ≠ x 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (hx h)
        have h10 : x 1 ≠ x 0 := fun h => (by decide : (1 : Fin 3) ≠ 0) (hx h)
        fin_cases i
        · exact sub_ne_zero.mpr h21
        · exact sub_ne_zero.mpr h02
        · exact sub_ne_zero.mpr h10
      have hc (i : Fin 3) : u i + v i = u 0 + v 0 := by
        apply mul_right_cancel₀ (mul_ne_zero hd0 (hw i))
        calc
          _ = u i ^ 2 - v i ^ 2 := by rw [← hd i]; ring
          _ = _ := hdq i
      let center := (u 0 + v 0) / 2
      let shift := d / 2
      have hu : u = (fun i => center + shift * stencil x i) := by
        funext i
        change u i = (u 0 + v 0) / 2 + (d / 2) * stencil x i
        linear_combination (hc i + hd i) / 2
      have hv : v = (fun i => center - shift * stencil x i) := by
        funext i
        change v i = (u 0 + v 0) / 2 - (d / 2) * stencil x i
        linear_combination (hc i - hd i) / 2
      refine ⟨center, shift, div_ne_zero hd0 (by norm_num), hu, hv, ?_⟩
      intro α β γ
      rw [hu, hv]
      exact cubic_stencil x center shift α β γ
  · rintro (rfl | ⟨c, l, _, rfl, rfl, _⟩)
    · simp [Cancels]
    · exact cancels_stencil x c l

end D5.S3.Analysis.ThreeThresholdMoments
