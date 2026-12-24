/- GID: D5/S3/StatisticalMechanics/CellularAutomata/Rule110/ForbiddenBlock
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/CellularAutomata/Rule110/ForbiddenBlock
   mirror-E: none(waiver:rule110-forbidden-output-block)
   anchors: []
   utility: none
   digest: Consecutive outputs of Rule 110 cannot form 01010 on a nonempty ring. -/

import D5.S3.StatisticalMechanics.CellularAutomata.Rule110.PeriodicColumns

set_option autoImplicit false

namespace D5.S3.StatisticalMechanics.CellularAutomata.Rule110.ForbiddenBlock

private def localRule (left center right : Bool) : Bool :=
  (center || right) && !(left && center && right)

private theorem forbiddenWindow
    (a b c d e f g : Bool)
    (h0 : localRule a b c = false)
    (h1 : localRule b c d = true)
    (h2 : localRule c d e = false)
    (h3 : localRule d e f = true)
    (h4 : localRule e f g = false) : False := by
  cases c <;> cases d <;> cases e <;>
    simp [localRule] at h0 h1 h2 h3 h4 <;>
    grind

open Rule110PeriodicColumns

/-- The word 01010 cannot occur along five consecutive cyclic cells in a Rule 110 image. -/
theorem no_alternating_zero_ended_block :
    ∀ {n : Nat} (source : Fin (n + 1) → Bool) (start : Fin (n + 1)),
      let successor := fun (i : Fin (n + 1)) => next i
      scalarStep source start = false →
      scalarStep source (successor start) = true →
      scalarStep source (successor (successor start)) = false →
      scalarStep source (successor (successor (successor start))) = true →
      scalarStep source (successor (successor (successor (successor start)))) = false →
      False := by
  intro n source start successor h0 h1 h2 h3 h4
  have previous (i : Fin (n + 1)) : prev (next i) = i := by
    apply Fin.ext
    simp [next, prev, Nat.add_assoc, Nat.add_comm 1 n, Nat.mod_eq_of_lt i.isLt]
  simp only [successor, scalarStep, previous] at h0 h1 h2 h3 h4
  exact forbiddenWindow _ _ _ _ _ _ _ h0 h1 h2 h3 h4

end D5.S3.StatisticalMechanics.CellularAutomata.Rule110.ForbiddenBlock
