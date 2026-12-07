import D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest12
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the number of arcs on each fixed finite vertex carrier. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest12

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling
open AceskaLortRippergerSparsest14 DDMOGSparsest12
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private theorem empty_edgeCount : edgeCount (⊥ : Digraph (Fin 12)) = 0 := by
  classical
  unfold edgeCount
  rw [Fintype.card_subtype]
  simp

namespace connectedArcCounts12_isLeast

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Digraph (Fin 12)) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ D => edgeCount D) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let count := R.readout () ()
    IsLeast {m : ℕ | ∃ (D : Digraph (Fin 12)) (f : Fin 12 → ℤ),
      Std.Asymm D.Adj ∧ D.toSimpleGraphInclusive.Connected ∧
        IsDDMLabeling D f ∧ count D = m} 19

private theorem zero_rejected : ¬ arena.Law zero := by
  intro h
  obtain ⟨_, _, _, _, _, hm⟩ := h.1
  exact (by decide : (0 : ℕ) ≠ 19) hm

private theorem actual_dependence : ObservationalDependence signature actual := by
  obtain ⟨D, _, _, _, _, hD⟩ := DDMOGSparsest12.connectedArcCounts12_isLeast.1
  intro i
  cases i
  refine ⟨(), D, ⊥, ?_⟩
  change edgeCount D ≠ edgeCount (⊥ : Digraph (Fin 12))
  change edgeCount D = 19 at hD
  rw [hD, empty_edgeCount]
  decide

def family : Registration arena (type_of% @DDMOGSparsest12.connectedArcCounts12_isLeast) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨DDMOGSparsest12.connectedArcCounts12_isLeast, zero, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual zero zero_rejected
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@DDMOGSparsest12.connectedArcCounts12_isLeast) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest12.connectedArcCounts12_isLeast.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest12.connectedArcCounts12_isLeast.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ D => edgeCount D) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest12
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end connectedArcCounts12_isLeast

end
end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest12
