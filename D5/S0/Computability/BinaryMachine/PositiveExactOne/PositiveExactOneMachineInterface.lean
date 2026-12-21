import D5.S0.Computability.BinaryMachine.PositiveExactOne.PositiveExactOneReadout
import D5.S0.Computability.BinaryMachine.StackCompile

set_option autoImplicit false

namespace Foucaud45946.PositiveExactOne

open Complexity

/-- A bounded run of the pinned stack machine supplies the exact binary Karp reduction. -/
theorem polyRed_of_stack (M : StackMachine.Machine) (bound : Nat → Nat)
    (hp : PolynomialBound bound)
    (hrun : ∀ word : Word, ∃ time registers, time ≤ bound word.length ∧
      StackMachine.runInput M time word = some (true, registers) ∧
      registers 0 = reduceWord word) :
    PolyRed SAT.ThreeSAT language :=
  polyRed_of_polyTime (StackCompile.polyTime_of_stack M bound hp hrun)

end Foucaud45946.PositiveExactOne
