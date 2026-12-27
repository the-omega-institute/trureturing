import D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.BiTagPhases

open _root_.D5.S0.Computability.WordNetwork
open BiTagInput
open _root_.D5.S0.Computability.WordNetwork.TerminalOnlyObstruction (afterMoves)
open _root_.D5.S0.Computability.WordNetwork.BiTagPhases
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

namespace TimedPrefixes

abbrev indexSignature : Signature :=
  signature (Σ _ : List (List Complexity.Symbol), List Complexity.Symbol) (fun _ => Configuration) (fun _ => Option Configuration)

private def indexActual : Realization indexSignature :=
  realize indexSignature (fun _ p c => afterMoves (indexTicks p.2 p.1) c) (fun e => nomatch e)

private def indexEmpty : Realization indexSignature :=
  realize indexSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem indexDepends : ObservationalDependence indexSignature indexActual := by
  intro role
  cases role
  refine ⟨⟨[], []⟩, ⟨5, ⟨[], []⟩⟩, ⟨0, ⟨[sep], [b]⟩⟩, ?_⟩
  change (none : Option Configuration) ≠ some ⟨0, ⟨[g, .blank], []⟩⟩
  intro impossible
  cases impossible

abbrev restoreSignature : Signature :=
  signature (Σ _ : List Nat, Nat) (fun _ => Configuration) (fun _ => Option Configuration)

private def restoreActual : Realization restoreSignature :=
  realize restoreSignature (fun _ p c => afterMoves (evenFuel p.1 + (p.2 * 2 + 2)) c) (fun e => nomatch e)

private def restoreEmpty : Realization restoreSignature :=
  realize restoreSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem restoreDepends : ObservationalDependence restoreSignature restoreActual := by
  intro role
  cases role
  refine ⟨⟨[], 0⟩, ⟨5, ⟨[], []⟩⟩, ⟨4, ⟨[], [b, sep]⟩⟩, ?_⟩
  change (none : Option Configuration) ≠ some ⟨0, ⟨[g, g], []⟩⟩
  intro impossible
  cases impossible

namespace IndexProductionPrefix

abbrev arena : Arena where
  signature := indexSignature
  Law R := ∀ (blocks : List (List Complexity.Symbol))
    (used left right : List Complexity.Symbol) (valid : ∀ a ∈ used, a = g ∨ a = .blank)
    (green : ∀ block ∈ blocks, ∀ a ∈ block, a = g),
    R.readout () ⟨blocks, used⟩
        ⟨0, ⟨used ++ sep :: dividers left blocks,
          List.replicate (blocks.length + 1) b ++ right⟩⟩ =
      some ⟨0, ⟨covered used blocks ++ left, right⟩⟩

private theorem replacement_fails : ¬ arena.Law indexEmpty := by
  intro law
  have impossible := law [] [] [] [] (by simp) (by simp)
  change (none : Option Configuration) = some _ at impossible
  cases impossible

def family : Registration arena (type_of% @index_production_prefix) where
  actual := indexActual
  bridge := Iff.rfl
  variation := ⟨@index_production_prefix, indexEmpty, replacement_fails⟩
  sensitivity := sensitivity arena.Law indexActual indexEmpty replacement_fails
  dependence := indexDepends

end IndexProductionPrefix

namespace RestoreProductionPrefix

abbrev arena : Arena where
  signature := restoreSignature
  Law R := ∀ (ns : List Nat) (n : Nat)
    (left right : List Complexity.Symbol),
    R.readout () ⟨ns, n⟩
        ⟨4, ⟨left, evenBlocks b ns (List.replicate (n * 2) b ++ b :: sep :: right)⟩⟩ =
      some ⟨0, ⟨g :: g :: (List.replicate (n * 2) g ++ restoredLeft ns left), right⟩⟩

private theorem replacement_fails : ¬ arena.Law restoreEmpty := by
  intro law
  have impossible := law [] 0 [] []
  change (none : Option Configuration) = some _ at impossible
  cases impossible

def family : Registration arena (type_of% @restore_production_prefix) where
  actual := restoreActual
  bridge := Iff.rfl
  variation := ⟨@restore_production_prefix, restoreEmpty, replacement_fails⟩
  sensitivity := sensitivity arena.Law restoreActual restoreEmpty replacement_fails
  dependence := restoreDepends

end RestoreProductionPrefix

end TimedPrefixes

end
end Reg.D5.S0.Computability.WordNetwork.BiTagPhases
