/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Potential15
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Potential15
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Data.Fintype.Fin]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.noColoring24; premises=D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Potential15.comparison_diff
   digest: The order-15 comparison table satisfies every admissible second-difference bound. -/

/-
admission_basis: escape-witness
Direct frozen dependencies: none.
proof_shape and live content
comparison_diff checks the table on the full guarded domain and supplies the comparison premise of the obstruction.
The mathematical source is Lin, arXiv:2612.05310v1, §§1–3. The Lean proof is repository-derived.
-/

import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Ring.Int

/-! Integer comparison table and its guarded finite second differences. -/

set_option autoImplicit false

namespace IntervalOrder15

/-- 15 times Lin's order-15 comparison function, tabulated on 0 through 15.
Its finite second-difference inequalities suffice for the bound. -/
def comparison (x : ℕ) : ℤ :=
  ([0, 31, 47, 60, 64, 75, 75, 68, 68, 75, 75, 64, 60, 47, 31, 0] : List ℤ)[x]?.getD 0

theorem comparison_diff (x b : ℕ) (hx : x ≤ 15) (hb : b ≤ x) (hr : x + b ≤ 15) :
    2 * comparison x - comparison (x - b) - comparison (x + b) ≤ 15 * (b : ℤ) := by
  have checked : ∀ x : Fin 16, ∀ b : Fin 8,
      b.val ≤ x.val → x.val + b.val ≤ 15 →
      2 * comparison x.val - comparison (x.val - b.val) - comparison (x.val + b.val) ≤
        15 * (b.val : ℤ) := by decide
  exact checked ⟨x, by omega⟩ ⟨b, by omega⟩ hb hr

end IntervalOrder15
