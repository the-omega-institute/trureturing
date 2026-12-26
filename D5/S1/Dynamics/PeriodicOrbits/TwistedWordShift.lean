/- GID: D5/S1/Dynamics/PeriodicOrbits/TwistedWordShift
   generality: G
   mirror-B: D5/B/S1/Dynamics/PeriodicOrbits/TwistedWordShift
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Each winding of a twisted word shift applies the twist once to the transported letter. -/

import Mathlib.Logic.Function.Iterate

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Dynamics.PeriodicOrbits.TwistedWordShift

variable {A : Type*} {n : Nat}

/-- Shift each letter one place to the left, applying the twist only to the letter
that moves from the first position to the last. -/
def twistedShift (positive : 0 < n) (twist : A → A) (word : Fin n → A) (i : Fin n) : A :=
  if h : i.val + 1 < n then word ⟨i.val + 1, h⟩ else twist (word ⟨0, positive⟩)

/-- The residue gives the source position and the quotient counts passages through
the twisted boundary, for every number of steps. -/
theorem iterate_twistedShift_apply (positive : 0 < n) (twist : A → A)
    (word : Fin n → A) (steps : Nat) (i : Fin n) :
    ((twistedShift positive twist)^[steps]) word i =
      (twist^[(i.val + steps) / n]) (word ⟨(i.val + steps) % n, Nat.mod_lt _ positive⟩) := by
  induction steps generalizing i with
  | zero => simp [Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt]
  | succ steps ih =>
      rw [Function.iterate_succ_apply', twistedShift]
      split
      · rename_i hasNext
        rw [ih ⟨i.val + 1, hasNext⟩]
        have index : (i.val + 1) + steps = i.val + (steps + 1) := by omega
        simp only [index]
      · rename_i atBoundary
        rw [ih ⟨0, positive⟩]
        have index : i.val + (steps + 1) = steps + n := by
          have within := i.isLt
          omega
        simp only [Nat.zero_add, index, Nat.add_div_right _ positive, Nat.add_mod_right,
          Function.iterate_succ_apply']

end D5.S1.Dynamics.PeriodicOrbits.TwistedWordShift
