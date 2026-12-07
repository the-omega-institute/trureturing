/- GID: D5/S3/Geometry/Lorentz/TransverseMediatorBudget
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/TransverseMediatorBudget
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Directional margins give a finite cone budget and an upper bound on transverse inertia. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Directional energy and the finite mediator cone budget -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Lorentz.TransverseMediatorBudget

open scoped BigOperators

noncomputable section

/-- Sum of coupling squares discounted by the individual positive directional margins. -/
def budget (n : ℕ) (margin coupling : Fin n → ℝ) : ℝ :=
  ∑ j, coupling j ^ 2 / margin j

/-- Directional energy minus the weighted normal flux, after removing gradient squares. -/
def directed (n : ℕ) (wave : ℝ) (margin coupling : Fin n → ℝ)
    (a : ℝ) (b : Fin n → ℝ) : ℝ :=
  wave * a ^ 2 + ∑ j, (margin j * b j ^ 2 - 2 * coupling j * a * b j)

private theorem directed_squares (n : ℕ) (wave : ℝ) (margin coupling : Fin n → ℝ)
    (hmargin : ∀ j, 0 < margin j) (a : ℝ) (b : Fin n → ℝ) :
    directed n wave margin coupling a b =
      (wave - budget n margin coupling) * a ^ 2 +
        ∑ j, margin j * (b j - coupling j * a / margin j) ^ 2 := by
  have term (j : Fin n) :
      margin j * b j ^ 2 - 2 * coupling j * a * b j =
        margin j * (b j - coupling j * a / margin j) ^ 2 -
          (coupling j ^ 2 / margin j) * a ^ 2 := by
    field_simp [(hmargin j).ne']
    ring
  unfold directed budget
  simp_rw [term]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- Exact cone budget for the directional quadratic, with the induced bound on the
low-frequency inertia for a second positive denominator family. -/
theorem sharp_cone_budget (n : ℕ) (wave : ℝ) (margin coupling : Fin n → ℝ)
    (hmargin : ∀ j, 0 < margin j) :
    ((∀ (a : ℝ) (b : Fin n → ℝ), 0 ≤ directed n wave margin coupling a b) ↔
      budget n margin coupling ≤ wave) ∧
      ∀ (massSquared : Fin n → ℝ) (efficiency : ℝ),
        (∀ j, 0 < massSquared j) → 0 ≤ efficiency →
        (∀ j, margin j ≤ efficiency * massSquared j) →
        budget n margin coupling ≤ wave →
        budget n massSquared coupling ≤ efficiency * wave := by
  constructor
  · constructor
    · intro h
      have test := h 1 (fun j => coupling j / margin j)
      rw [directed_squares n wave margin coupling hmargin] at test
      exact sub_nonneg.mp (by simpa using test)
    · intro h a b
      rw [directed_squares n wave margin coupling hmargin]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg a))
        (Finset.sum_nonneg fun j _ => mul_nonneg (hmargin j).le (sq_nonneg _))
  · intro massSquared efficiency hmass heff hcompare hcone
    calc
      budget n massSquared coupling ≤ efficiency * budget n margin coupling := by
        unfold budget
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        apply (div_le_iff₀ (hmass j)).mpr
        calc
          coupling j ^ 2 = (coupling j ^ 2 / margin j) * margin j :=
            (div_mul_cancel₀ _ (hmargin j).ne').symm
          _ ≤ (coupling j ^ 2 / margin j) * (efficiency * massSquared j) :=
            mul_le_mul_of_nonneg_left (hcompare j)
              (div_nonneg (sq_nonneg _) (hmargin j).le)
          _ = (efficiency * (coupling j ^ 2 / margin j)) * massSquared j := by ring
      _ ≤ efficiency * wave := mul_le_mul_of_nonneg_left hcone heff

end
end D5.S3.Geometry.Lorentz.TransverseMediatorBudget
