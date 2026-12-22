/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Foundations
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Foundations
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The native three-row complete graph direct product. -/

import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic

namespace K3DirectProduct

/-- The direct product of the complete graph on three rows with the complete graph on
an `n`-element cyclic column set. -/
def directProduct (n : ℕ) : SimpleGraph (Fin 3 × ZMod n) where
  Adj x y := x.1 ≠ y.1 ∧ x.2 ≠ y.2
  symm.symm x y h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl x h := h.1 rfl

instance directProduct_decidable (n : ℕ) : DecidableRel (directProduct n).Adj := by
  exact fun x y => inferInstanceAs (Decidable (x.1 ≠ y.1 ∧ x.2 ≠ y.2))

end K3DirectProduct
