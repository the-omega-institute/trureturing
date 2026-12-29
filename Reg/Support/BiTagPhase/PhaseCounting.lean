import D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.BiTagPhases

open _root_.D5.S0.Computability.WordNetwork
open BiTagInput
open _root_.D5.S0.Computability.WordNetwork.BiTagPhases
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

namespace PhaseCounting

abbrev dividerCount : Signature :=
  signature Unit (fun _ => List Complexity.Symbol) (fun _ => Nat)

def countActual : Realization dividerCount :=
  realize dividerCount (fun _ _ word => countDividers word) (fun e => nomatch e)

private def countZero : Realization dividerCount :=
  realize dividerCount (fun _ _ _ => 0) (fun e => nomatch e)

def countWrong : Realization dividerCount :=
  realize dividerCount (fun _ _ _ => 1) (fun e => nomatch e)

theorem countDepends : ObservationalDependence dividerCount countActual := by
  intro role
  cases role
  refine ⟨(), [], [sep], ?_⟩
  change (0 : Nat) ≠ 1
  decide

namespace LetterRuleDividers

abbrev arena : Arena where
  signature := dividerCount
  Law R := ∀ {q : Nat} (a : Fin q), R.readout () () (aRule a) = 6

private theorem replacement_fails : ¬ arena.Law countZero := by
  intro law
  exact (by decide : (0 : Nat) ≠ 6) (law (q := 1) 0)

def family : Registration arena (type_of% @aRule_dividers) where
  actual := countActual
  bridge := Iff.rfl
  variation := ⟨@aRule_dividers, countZero, replacement_fails⟩
  sensitivity := sensitivity arena.Law countActual countZero replacement_fails
  dependence := countDepends

end LetterRuleDividers

namespace ActionRuleDividers

abbrev arena : Arena where
  signature := dividerCount
  Law R := ∀ {q h : Nat} (prod : Production q h),
    R.readout () () (actionRule prod) = 7

private theorem replacement_fails : ¬ arena.Law countZero := by
  intro law
  exact (by decide : (0 : Nat) ≠ 7) (law (.one 0 0 : Production 1 1))

def family : Registration arena (type_of% @actionRule_dividers) where
  actual := countActual
  bridge := Iff.rfl
  variation := ⟨@actionRule_dividers, countZero, replacement_fails⟩
  sensitivity := sensitivity arena.Law countActual countZero replacement_fails
  dependence := countDepends

end ActionRuleDividers

namespace NonemptyCount

abbrev arena : Arena where
  signature := dividerCount
  Law R := ∀ (rows : List (List Complexity.Symbol)) (gap : List Complexity.Symbol)
    (n : Nat) (nonempty : rows ≠ []) (each : ∀ row ∈ rows, countDividers row = n),
    R.readout () () (gap.intercalate rows) + countDividers gap =
      rows.length * (n + countDividers gap)

private theorem replacement_fails : ¬ arena.Law countWrong := by
  intro law
  exact (by decide : (1 : Nat) ≠ 0) (law [[]] [] 0 (by simp) (by simp [countDividers]))

def family : Registration arena (type_of% @nonempty_count) where
  actual := countActual
  bridge := Iff.rfl
  variation := ⟨@nonempty_count, countWrong, replacement_fails⟩
  sensitivity := sensitivity arena.Law countActual countWrong replacement_fails
  dependence := countDepends

end NonemptyCount

end PhaseCounting

end
end Reg.D5.S0.Computability.WordNetwork.BiTagPhases
