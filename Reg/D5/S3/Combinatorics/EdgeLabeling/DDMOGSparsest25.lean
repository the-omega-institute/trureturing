import D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest25
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the arc count in the connected minimum at order 25. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest25

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling
open AceskaLortRippergerSparsest14
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private theorem empty_edgeCount : edgeCount (⊥ : Digraph (Fin 25)) = 0 := by
  classical
  unfold edgeCount
  rw [Fintype.card_subtype]
  simp

namespace connectedArcCounts25_isLeast

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Digraph (Fin 25)) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ D => edgeCount D) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let count := R.readout () ()
    IsLeast {m : ℕ | ∃ (D : Digraph (Fin 25)) (f : Fin 25 → ℤ),
      Std.Asymm D.Adj ∧ D.toSimpleGraphInclusive.Connected ∧
        IsDDMLabeling D f ∧ count D = m} 38

private theorem zero_rejected : ¬ arena.Law zero := by
  intro h
  obtain ⟨_, _, _, _, _, hm⟩ := h.1
  exact (by decide : (0 : ℕ) ≠ 38) hm

private theorem actual_dependence : ObservationalDependence signature actual := by
  obtain ⟨D, _, _, _, _, hD⟩ := DDMOGSparsest25.connectedArcCounts25_isLeast.1
  intro i
  cases i
  refine ⟨(), D, ⊥, ?_⟩
  change edgeCount D ≠ edgeCount (⊥ : Digraph (Fin 25))
  change edgeCount D = 38 at hD
  rw [hD, empty_edgeCount]
  decide

def family : Registration arena (type_of% @DDMOGSparsest25.connectedArcCounts25_isLeast) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨DDMOGSparsest25.connectedArcCounts25_isLeast, zero, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual zero zero_rejected
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@DDMOGSparsest25.connectedArcCounts25_isLeast) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest25.connectedArcCounts25_isLeast.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest25.connectedArcCounts25_isLeast.family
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
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest25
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

end connectedArcCounts25_isLeast

end

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest25
