import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.TenArcWitness
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the number of internal ornament arcs. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.TenArcWitness

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling
open AceskaLortRippergerSparsest14
open DDMOGThreeNodeOrnaments.WeightedSum (UnshiftedAttachment)
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.TenArcWitness
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Digraph (Fin 11)) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ H => edgeCount H) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := UnshiftedAttachment 3 (⊥ : Digraph (Fin 3)) baseLabel witness witnessLabel ∧
    R.readout () () witness = 10

private theorem zero_fails : ¬ arena.Law zero := by
  intro h
  have count := h.2
  change (0 : ℕ) = 10 at count
  omega

private theorem empty_count : edgeCount (⊥ : Digraph (Fin 11)) = 0 := by
  classical
  unfold edgeCount
  rw [Fintype.card_subtype]
  simp

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), witness, ⊥, ?_⟩
  change edgeCount witness ≠ edgeCount (⊥ : Digraph (Fin 11))
  rw [tenArcWitness.2, empty_count]
  decide

def family : Registration arena (type_of% @tenArcWitness) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tenArcWitness, zero, zero_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual zero zero_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tenArcWitness) (Realization signature) Unit Unit where
  unitName := .str `D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.TenArcWitness.tenArcWitness "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.TenArcWitness.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ H => edgeCount H) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.TenArcWitness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.TenArcWitness
