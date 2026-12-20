import D5.S3.Combinatorics.Graph.CutComplex.CutShelling
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Combinatorics.Graph.CutComplex.FourCutShelling
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.CutComplex.CutShelling

open LeanInformationAudit
open _root_.HexFour (DisconnectedSet HasCutShelling hasCutShelling_iff_exists_exchange_order)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.D5.S3.Combinatorics.Graph.CutComplex.FourCutShelling
  (obstruction obstruction_not_shellable replacement)

universe u

noncomputable section

private abbrev graphSignature : Signature.{u + 1, u, 0, u, 0} where
  Params := Type u
  State := SimpleGraph
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := SimpleGraph
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization graphSignature.{u} :=
  realize graphSignature (fun _ _ G => G) (fun e => nomatch e)

private def rejected : Realization graphSignature.{u} :=
  realize graphSignature (fun _ V G => replacement V G) (fun e => nomatch e)

private abbrev law (R : Realization graphSignature.{u}) : Prop :=
  ∀ {V : Type u} (G : SimpleGraph V) (k : ℕ) [inst : Fintype V] [inst_1 : DecidableEq V],
    @HasCutShelling V (R.readout () V G) k inst inst_1 ↔
      ∃ order : LinearOrder (DisconnectedSet G k),
        ∀ ⦃S T : DisconnectedSet G k⦄, order.lt S T →
          ∃ U : DisconnectedSet G k, order.lt U T ∧
            ∃ w ∈ S.val \ T.val, U.val \ T.val = {w}

private abbrev arena : Arena := ⟨graphSignature.{u}, law⟩

theorem sourceEquivalence :
    (type_of% (@hasCutShelling_iff_exists_exchange_order.{u})) ↔ law actual.{u} :=
  Iff.rfl

private abbrev TestVertex := ULift.{u} (Fin 6)
private abbrev complete := SimpleGraph.completeGraph TestVertex.{u}

private theorem noDeleted (T : DisconnectedSet complete.{u} 4) : False := by
  have hPos : 0 < T.val.card := T.property.1.symm ▸ (by decide : 0 < 4)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hPos
  apply T.property.2
  rw [SimpleGraph.induce_top]
  exact @SimpleGraph.connected_top _ ⟨⟨v, hv⟩⟩

private abbrev completeOrder : LinearOrder (DisconnectedSet complete.{u} 4) :=
  LinearOrder.lift' (fun _ => (0 : ℕ)) (fun S _ _ => (noDeleted S).elim)

private theorem complete_shellable : HasCutShelling complete.{u} 4 :=
  (hasCutShelling_iff_exists_exchange_order complete 4).mpr
    ⟨completeOrder, fun {S} {_} _ => (noDeleted S).elim⟩

private theorem rejected_law : ¬ law rejected.{u} := by
  intro h
  have exchange := (hasCutShelling_iff_exists_exchange_order complete 4).mp complete_shellable
  have shelling := (@h TestVertex.{u} complete 4 inferInstance inferInstance).mpr exchange
  have replaced : rejected.{u}.readout () TestVertex.{u} complete = obstruction.{u} := by
    change replacement TestVertex.{u} complete = _
    simp [replacement, TestVertex]
  rw [replaced] at shelling
  exact obstruction_not_shellable shelling

private theorem dependence : ObservationalDependence graphSignature.{u} actual := by
  intro role
  refine ⟨TestVertex.{u}, complete, obstruction, ?_⟩
  change complete.{u} ≠ obstruction.{u}
  intro same
  apply obstruction_not_shellable
  rw [← same]
  exact complete_shellable

private theorem sensitivity : Sensitivity arena.{u} actual := by
  constructor
  · intro role
    refine ⟨rejected, ?_, ?_, rejected_law⟩
    · intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · funext e
      exact nomatch e
  · intro e
    exact nomatch e

def family : Registration arena.{u} (type_of% (@hasCutShelling_iff_exists_exchange_order.{u})) where
  actual := actual
  bridge := sourceEquivalence
  variation := ⟨sourceEquivalence.mp (@hasCutShelling_iff_exists_exchange_order.{u}),
    rejected, rejected_law⟩
  sensitivity := sensitivity
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hasCutShelling_iff_exists_exchange_order.{u}) (Realization graphSignature.{u}) Unit Unit where
  unitName := `HexFour.hasCutShelling_iff_exists_exchange_order.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CutComplex.CutShelling.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize graphSignature (fun _ _ G => G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CutComplex.CutShelling
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body",
        "fn", "arg", "fn", "fn", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end

end Reg.D5.S3.Combinatorics.Graph.CutComplex.CutShelling
