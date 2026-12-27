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

namespace IndexLayout

abbrev coveredSignature : Signature :=
  signature (List (List Complexity.Symbol)) (fun _ => List Complexity.Symbol) (fun _ => List Complexity.Symbol)

private def coveredActual : Realization coveredSignature :=
  realize coveredSignature (fun _ blocks used => covered used blocks) (fun e => nomatch e)

private def coveredEmpty : Realization coveredSignature :=
  realize coveredSignature (fun _ _ _ => []) (fun e => nomatch e)

private theorem coveredDepends : ObservationalDependence coveredSignature coveredActual := by
  intro role
  cases role
  refine ⟨[], [], [sep], ?_⟩
  change [g, .blank] ≠ ([g, sep, .blank] : List Complexity.Symbol)
  decide

abbrev evenBlocksSignature : Signature :=
  signature (Σ _ : Complexity.Symbol, List Complexity.Symbol) (fun _ => List Nat) (fun _ => List Complexity.Symbol)

private def evenBlocksActual : Realization evenBlocksSignature :=
  realize evenBlocksSignature (fun _ pair runs => evenBlocks pair.1 runs pair.2) (fun e => nomatch e)

private def evenBlocksEmpty : Realization evenBlocksSignature :=
  realize evenBlocksSignature (fun _ _ _ => []) (fun e => nomatch e)

private theorem evenBlocksDepends : ObservationalDependence evenBlocksSignature evenBlocksActual := by
  intro role
  cases role
  refine ⟨⟨b, []⟩, [], [0], ?_⟩
  change ([] : List Complexity.Symbol) ≠ [sep]
  decide

abbrev restoredPairSignature : Signature :=
  signature (Σ _ : List Nat, List Nat) (fun _ => List Complexity.Symbol) (fun _ => List Complexity.Symbol)

private def restoredPairActual : Realization restoredPairSignature :=
  realize restoredPairSignature (fun _ runs left => restoredLeft (runs.1 ++ runs.2) left) (fun e => nomatch e)

private def restoredPairEmpty : Realization restoredPairSignature :=
  realize restoredPairSignature (fun _ _ _ => []) (fun e => nomatch e)

private theorem restoredPairDepends : ObservationalDependence restoredPairSignature restoredPairActual := by
  intro role
  cases role
  refine ⟨⟨[], []⟩, [], [sep], ?_⟩
  change ([] : List Complexity.Symbol) ≠ [sep]
  decide

abbrev restoredRowsSignature : Signature :=
  signature (List Nat) (fun _ => List Complexity.Symbol) (fun _ => List Complexity.Symbol)

private def restoredRowsActual : Realization restoredRowsSignature :=
  realize restoredRowsSignature (fun _ rows left => restoredLeft rows.reverse left) (fun e => nomatch e)

private def restoredRowsEmpty : Realization restoredRowsSignature :=
  realize restoredRowsSignature (fun _ _ _ => []) (fun e => nomatch e)

private theorem restoredRowsDepends : ObservationalDependence restoredRowsSignature restoredRowsActual := by
  intro role
  cases role
  refine ⟨[], [], [sep], ?_⟩
  change ([] : List Complexity.Symbol) ≠ [sep]
  decide

abbrev marksSignature : Signature :=
  signature (Unit) (fun _ => List Complexity.Symbol) (fun _ => List Complexity.Symbol)

private def marksActual : Realization marksSignature :=
  realize marksSignature (fun _ _ marks => List.map printLeftLetter marks) (fun e => nomatch e)

private def marksEmpty : Realization marksSignature :=
  realize marksSignature (fun _ _ _ => []) (fun e => nomatch e)

private theorem marksDepends : ObservationalDependence marksSignature marksActual := by
  intro role
  cases role
  refine ⟨(), [], [.blank], ?_⟩
  change ([] : List Complexity.Symbol) ≠ [sep]
  decide

namespace CoveredLayout

abbrev arena : Arena where
  signature := coveredSignature
  Law R := ∀ (used : List Complexity.Symbol) (blocks : List (List Complexity.Symbol)),
    R.readout () blocks used = List.replicate (blocks.length + 1) g ++ used ++
      (blocks.flatMap (fun block => .blank :: block) ++ [.blank])

private theorem replacement_fails : ¬ arena.Law coveredEmpty := by
  intro law
  exact (by decide : ([] : List Complexity.Symbol) ≠ [g, .blank]) (law [] [])

def family : Registration arena (type_of% @covered_layout) where
  actual := coveredActual
  bridge := Iff.rfl
  variation := ⟨@covered_layout, coveredEmpty, replacement_fails⟩
  sensitivity := sensitivity arena.Law coveredActual coveredEmpty replacement_fails
  dependence := coveredDepends

end CoveredLayout

namespace EvenBlocksJoin

abbrev arena : Arena where
  signature := evenBlocksSignature
  Law R := ∀ (bit : Complexity.Symbol) (xs ys : List Nat) (tail : List Complexity.Symbol),
    R.readout () ⟨bit, tail⟩ (xs ++ ys) = evenBlocks bit xs (evenBlocks bit ys tail)

private theorem replacement_fails : ¬ arena.Law evenBlocksEmpty := by
  intro law
  exact (by decide : ([] : List Complexity.Symbol) ≠ [sep]) (law b [] [] [sep])

def family : Registration arena (type_of% @evenBlocks_join) where
  actual := evenBlocksActual
  bridge := Iff.rfl
  variation := ⟨@evenBlocks_join, evenBlocksEmpty, replacement_fails⟩
  sensitivity := sensitivity arena.Law evenBlocksActual evenBlocksEmpty replacement_fails
  dependence := evenBlocksDepends

end EvenBlocksJoin

namespace RestoredLeftJoin

abbrev arena : Arena where
  signature := restoredPairSignature
  Law R := ∀ (xs ys : List Nat) (left : List Complexity.Symbol),
    R.readout () ⟨xs, ys⟩ left = restoredLeft ys (restoredLeft xs left)

private theorem replacement_fails : ¬ arena.Law restoredPairEmpty := by
  intro law
  exact (by decide : ([] : List Complexity.Symbol) ≠ [sep]) (law [] [] [sep])

def family : Registration arena (type_of% @restoredLeft_join) where
  actual := restoredPairActual
  bridge := Iff.rfl
  variation := ⟨@restoredLeft_join, restoredPairEmpty, replacement_fails⟩
  sensitivity := sensitivity arena.Law restoredPairActual restoredPairEmpty replacement_fails
  dependence := restoredPairDepends

end RestoredLeftJoin

namespace IndexedMarks

abbrev arena : Arena where
  signature := marksSignature
  Law R := ∀ (rows : List Nat) (spacers : Nat) (tail : List Complexity.Symbol),
    R.readout () () ((.blank :: covered (List.replicate (2 * spacers) g) (greenRows rows)).reverse)
        ++ tail =
      sep :: evenBlocks b rows.reverse
        (List.replicate (2 * spacers + (rows.length + 1)) b ++ sep :: tail)

private theorem replacement_fails : ¬ arena.Law marksEmpty := by
  intro law
  exact (by decide : ([] : List Complexity.Symbol) ≠ [sep, b, sep]) (law [] 0 [])

def family : Registration arena (type_of% @indexedMarks) where
  actual := marksActual
  bridge := Iff.rfl
  variation := ⟨@indexedMarks, marksEmpty, replacement_fails⟩
  sensitivity := sensitivity arena.Law marksActual marksEmpty replacement_fails
  dependence := marksDepends

end IndexedMarks

namespace RestoredDividers

abbrev arena : Arena where
  signature := restoredRowsSignature
  Law R := ∀ (rows : List Nat) (left : List Complexity.Symbol),
    R.readout () rows (sep :: left) = sep :: dividers left (greenRows rows)

private theorem replacement_fails : ¬ arena.Law restoredRowsEmpty := by
  intro law
  exact (by decide : ([] : List Complexity.Symbol) ≠ [sep]) (law [] [])

def family : Registration arena (type_of% @restored_dividers) where
  actual := restoredRowsActual
  bridge := Iff.rfl
  variation := ⟨@restored_dividers, restoredRowsEmpty, replacement_fails⟩
  sensitivity := sensitivity arena.Law restoredRowsActual restoredRowsEmpty replacement_fails
  dependence := restoredRowsDepends

end RestoredDividers

end IndexLayout

end
end Reg.D5.S0.Computability.WordNetwork.BiTagPhases
