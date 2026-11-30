/- GID: D5/S3/Analytic/RHForwardGridPacking
   generality: G
   mirror-B: D5/B/S3/Analytic/RHForwardGridPacking
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: Sharp prefix bounds for forward grid packing -/

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Order

namespace D5.S3.Analytic.RHForwardGridPacking

/-- Choose the least natural slot meeting the lower bound and strictly exceeding the previous slot. -/
def forwardGridPacking (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => b 0
  | i + 1 => max (b (i + 1)) (forwardGridPacking b i + 1)

/-- The packing respects every lower bound and leaves at least one unit between slots. -/
theorem forward_grid_packing_admissible (b : ℕ → ℕ) :
    (∀ i, b i ≤ forwardGridPacking b i) ∧
      (∀ i, forwardGridPacking b i + 1 ≤ forwardGridPacking b (i + 1)) := by
  constructor
  · intro i
    cases i with
    | zero => exact Nat.le_refl _
    | succ i => exact Nat.le_max_left _ _
  · intro i
    exact Nat.le_max_right _ _

/-- A cap on the last slot is equivalent to the lower bound from each earlier item. -/
theorem forward_grid_packing_le_iff (b : ℕ → ℕ) (i r : ℕ) :
    forwardGridPacking b i ≤ r ↔ ∀ j ≤ i, b j + (i - j) ≤ r := by
  induction i generalizing r with
  | zero =>
      constructor
      · intro h j hj
        have hj0 : j = 0 := by omega
        subst j
        simpa [forwardGridPacking] using h
      · intro h
        simpa [forwardGridPacking] using h 0 (Nat.le_refl 0)
  | succ i ih =>
      rw [forwardGridPacking, Nat.max_le]
      constructor
      · rintro ⟨hb, hp⟩ j hj
        by_cases hji : j ≤ i
        · have hprev : forwardGridPacking b i ≤ r - 1 := by omega
          have hjb := (ih (r - 1)).mp hprev j hji
          omega
        · have hlast : j = i + 1 := by omega
          subst j
          simpa using hb
      · intro h
        constructor
        · simpa using h (i + 1) (Nat.le_refl _)
        · have hr := h i (Nat.le_succ i)
          have hprev : forwardGridPacking b i ≤ r - 1 := by
            apply (ih (r - 1)).mpr
            intro j hj
            have hjb := h j (Nat.le_trans hj (Nat.le_succ i))
            omega
          omega

/-- Every admissible assignment lies coordinatewise above the greedy packing. -/
theorem forward_grid_packing_minimal (b f : ℕ → ℕ)
    (lower : ∀ i, b i ≤ f i) (step : ∀ i, f i + 1 ≤ f (i + 1)) (i : ℕ) :
    forwardGridPacking b i ≤ f i := by
  induction i with
  | zero => exact lower 0
  | succ i ih =>
      rw [forwardGridPacking, Nat.max_le]
      exact ⟨lower (i + 1), Nat.le_trans (Nat.add_le_add_right ih 1) (step i)⟩

end D5.S3.Analytic.RHForwardGridPacking
