import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the number of internal ornament arcs. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling
open AceskaLortRippergerSparsest14
open DDMOGThreeNodeOrnaments.WeightedSum (UnshiftedAttachment)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites (edgeCount_ge_ten minimum_ten)

private abbrev Params := Σ W : Type, Fintype W

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Params (fun p => Digraph p.1) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ p H => @edgeCount p.1 p.2 H) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {V W : Type} [Fintype V] [inst : Fintype W]
      {G : Digraph V} {g : V → ℤ} {H : Digraph W} {h : W → ℤ},
    IsDDMLabeling G g → Fintype.card W = 11 → UnshiftedAttachment 3 G g H h →
    10 ≤ R.readout () ⟨W, inst⟩ H

private theorem zero_fails : ¬ arena.Law zero := by
  intro h
  obtain ⟨V, W, fV, fW, G, g, H, hLabel, hg, hW, ha, _⟩ := minimum_ten.1
  letI := fV
  letI := fW
  have bound := h hg hW ha
  exact (by decide : ¬ (10 : ℕ) ≤ 0) bound

private theorem empty_count {W : Type} [Fintype W] : edgeCount (⊥ : Digraph W) = 0 := by
  classical
  unfold edgeCount
  rw [Fintype.card_subtype]
  simp

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  obtain ⟨_, W, _, fW, _, _, H, _, _, _, _, hcount⟩ := minimum_ten.1
  letI := fW
  refine ⟨⟨W, fW⟩, H, ⊥, ?_⟩
  change edgeCount H ≠ edgeCount (⊥ : Digraph W)
  rw [hcount, empty_count]
  decide

def family : Registration arena (type_of% @edgeCount_ge_ten) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@edgeCount_ge_ten, zero, zero_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual zero zero_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@edgeCount_ge_ten) (Realization signature) Unit Unit where
  unitName := .str `D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.edgeCount_ge_ten "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p H => @edgeCount p.1 p.2 H) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites
