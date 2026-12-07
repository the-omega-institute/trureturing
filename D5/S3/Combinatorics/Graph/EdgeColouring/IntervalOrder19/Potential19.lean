/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Potential19
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Potential19
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Data.Fintype.Fin]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Optimum19.noColoring32; premises=D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Potential19.comparison_diff
   digest: The order-19 comparison table satisfies every admissible second-difference bound. -/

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

namespace IntervalOrder19

/-- 9709 times Lin's order-19 comparison function, tabulated on 0 through 19.
Its finite second-difference inequalities suffice for the bound. -/
def comparison (x : ℕ) : ℤ :=
  ([0, 22173, 34637, 44080, 49856, 51661, 59033, 59812, 60876, 54777,
    54777, 60876, 59812, 59033, 51661, 49856, 44080, 34637, 22173, 0] : List ℤ)[x]?.getD 0

theorem comparison_diff (x b : ℕ) (hx : x ≤ 19) (hb : b ≤ x) (hr : x + b ≤ 19) :
    2 * comparison x - comparison (x - b) - comparison (x + b) ≤ 9709 * (b : ℤ) := by
  have checked : ∀ x : Fin 20, ∀ b : Fin 10,
      b.val ≤ x.val → x.val + b.val ≤ 19 →
      2 * comparison x.val - comparison (x.val - b.val) - comparison (x.val + b.val) ≤
        9709 * (b.val : ℤ) := by decide
  exact checked ⟨x, by omega⟩ ⟨b, by omega⟩ hb hr

end IntervalOrder19
