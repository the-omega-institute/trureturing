/- GID: D5/S0/Computability/BinaryMachine/FinalEmitter
   generality: G
   mirror-B: D5/B/S0/Computability/BinaryMachine/FinalEmitter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cook–Levin finite-machine SAT hardness supply from Complexity/FinalEmitter.lean. -/
module

/- Source: RBarish-UTokyo/NPCompleteness-Lean4, Complexity/FinalEmitter.lean,
revision 3e603e795b44fedcf7d6dd65b7d1e30547ead925. Apache-2.0.
See docs/reports/licenses/RBarishBinaryMachine.md and RBarishBinaryMachine-LICENSE.txt. -/

public import D5.S0.Computability.BinaryMachine.MachineEmitter
public import D5.S0.Computability.BinaryMachine.EmitterTableauTools
public import D5.S0.Computability.BinaryMachine.CookLevin

/-!
First-order emission of the final accepting-control constraint.
-/

@[expose] public section

namespace Complexity.FinalEmitter

open StackTableauEmitter

def program {n : Nat} (M : Machine) (width steps : NumExpr n) : ClauseProgram n :=
  (ConstraintEmitter.Tree.value (FiniteRows.decisionValue M true)).program
    (MachineEmitter.rowIndex width steps (.const 0))

theorem program_correct {n : Nat} (M : Machine) (width steps : NumExpr n)
    (input : Word) (env : Env n) :
    (program M width steps).emit input env =
      (Tableau.mapInstance (Tableau.cell (Fin.last (steps.eval env)))
        (CookLevin.accepting M (width.eval env))).map CSPSAT.forbiddenClause := by
  rw [program, ConstraintEmitter.Tree.emit_program, CookLevin.accepting, mapInstance_pin]
  simp only [ConstraintEmitter.Tree.eval, MachineEmitter.eval_rowIndex, NumExpr.eval]
  exact RawConstraint.encode_ofTree_val
    (LocalConstraint.Tree.value (FiniteRows.decisionValue M true))
    (Tableau.cell (Fin.last (steps.eval env)) (FiniteRows.stateSlot (width.eval env)))

end Complexity.FinalEmitter
