import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.Minimum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the internal arc count in the uniform lower bound. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.CycleObstructions

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.AceskaLortRippergerSparsest14
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.CycleObstructions
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.Minimum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev Params := Σ W : Type, Fintype W

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Params (fun p => Digraph p.1) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ p H => @edgeCount p.1 p.2 H) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {V W : Type} [Fintype V] [Fintype W] (G : Digraph V) (g : V → ℤ)
      (H : Digraph W) (h : W → ℤ), IsDDMLabeling G g → UnshiftedAttachment 2 G g H h →
      8 ≤ R.readout () ⟨W, inferInstance⟩ H

private theorem zero_fails : ¬ arena.Law zero := by
  intro h
  obtain ⟨g, H, f, hg, ha, _⟩ := (twoSites_minimum_eight 8 (by decide)).2
  exact (by decide : ¬ (8 : ℕ) ≤ 0) (h ⊥ g H f hg ha)

private theorem dependence : ObservationalDependence signature actual := by
  classical
  intro role
  cases role
  obtain ⟨_, H, _, _, _, hcount⟩ := (twoSites_minimum_eight 8 (by decide)).2
  refine ⟨⟨Fin 8, inferInstance⟩, H, ⊥, ?_⟩
  change edgeCount H ≠ edgeCount (⊥ : Digraph (Fin 8))
  have hzero : edgeCount (⊥ : Digraph (Fin 8)) = 0 := by
    unfold edgeCount
    rw [Fintype.card_subtype]
    simp
  rw [hcount, hzero]
  decide

def family : Registration arena (type_of% @eight_le_edgeCount) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eight_le_edgeCount, zero, zero_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual zero zero_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eight_le_edgeCount) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.CycleObstructions.eight_le_edgeCount
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.CycleObstructions.family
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
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.CycleObstructions
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.CycleObstructions
