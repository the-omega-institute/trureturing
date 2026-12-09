/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Regrouping/SquarefreeAggregation
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Squarefree Aggregation for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.SquarefreeCount

set_option autoImplicit false

namespace ThawinrakRegroup

/-- Complete the polynomial input from the rooted count and finite binomial aggregation. -/
theorem postnikov14_of_squarefreeClonedHall (h : SquarefreeActualCount) : Postnikov14 := by
  unfold SquarefreeActualCount at h
  unfold Postnikov14
  intro U V hU hV dU dV N y
  calc
    Nat.card {x : V → ℕ // Capacity N y x} = Nat.card (SquarefreeClonedHall N y) := h N y
    _ = squareSum N y := card_squarefreeClonedHall N y

end ThawinrakRegroup
