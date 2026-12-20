import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The colorability readout varies with the list assignment. -/

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Coloring.Knor
open _root_.D5.S3.Combinatorics.Graph.Coloring.Knor.Support
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev Lists := Fin 15 → Finset (Fin 14)

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Lists (fun _ => Fin 15)
    (fun _ => Finset (Fin 14))

private def actual : Realization signature :=
  realize signature (fun _ L v => L v) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (L : Lists), (∀ v, (L v).card = 6) →
    ∃ x : Fin 15 → Fin 14, (∀ v, x v ∈ R.readout () L v) ∧
      ∀ u v, (representativeConflict 7).Adj u v → x u ≠ x v

private def sixLists : Lists := fun _ => {0, 1, 2, 3, 4, 5}

private theorem sixLists_card (v : Fin 15) : (sixLists v).card = 6 := by
  revert v
  decide +kernel

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨x, hx, _⟩ := h sixLists sixLists_card
  exact Finset.notMem_empty (x 0) (hx 0)

private theorem actual_dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨fun v => if v = 0 then {0, 1, 2, 3, 4, 5} else {1, 2, 3, 4, 5, 6}, 0, 1, ?_⟩
  decide +kernel

def colorabilitySource : Registration arena (type_of% @survivor_fin14_colorable) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@survivor_fin14_colorable, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def colorabilityAudit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@survivor_fin14_colorable) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.colorabilityUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.colorabilitySource
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨colorabilitySource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "body", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion
