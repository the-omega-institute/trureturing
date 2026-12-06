import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Threshold
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the order in the premise of the attainment clause. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Threshold

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.AceskaLortRippergerSparsest14
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Threshold
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ k => k) (fun e => nomatch e)

private def constantThirteen : Realization signature :=
  realize signature (fun _ _ _ => 13) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    (∀ {V W : Type} [Fintype V] [Fintype W] (G : Digraph V) (g : V → ℤ)
      (H : Digraph W) (h : W → ℤ), IsDDMLabeling G g →
      UnshiftedAttachment 3 G g H h →
      9 ≤ edgeCount H ∧ (Fintype.card W ≤ 12 → 10 ≤ edgeCount H)) ∧
    (∃ H : Digraph (Fin 12),
      IsDDMLabeling (⊥ : Digraph (Fin 3)) (fun i => (i.val : ℤ) + 1) ∧
      UnshiftedAttachment 3 (⊥ : Digraph (Fin 3)) (fun i => (i.val : ℤ) + 1)
        H (fun i => (i.val : ℤ) + 4) ∧ edgeCount H = 10) ∧
    (∀ k : ℕ, 13 ≤ R.readout () () k → ∃ H : Digraph (Fin k),
      IsDDMLabeling (⊥ : Digraph (Fin 3)) (fun i => (i.val : ℤ) + 1) ∧
      UnshiftedAttachment 3 (⊥ : Digraph (Fin 3)) (fun i => (i.val : ℤ) + 1)
        H (fun i => (i.val : ℤ) + 4) ∧ edgeCount H = 9)

private theorem constant_thirteen_fails : ¬ arena.Law constantThirteen := by
  intro h
  obtain ⟨H, hg, ha, hcount⟩ := h.2.2 12 le_rfl
  have hlower := (threeSites_nine_arc_threshold.1 _ _ H _ hg ha).2 (Fintype.card_fin 12).le
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), 12, 13, ?_⟩
  change (12 : ℕ) ≠ 13
  decide

def family : Registration arena (type_of% @threeSites_nine_arc_threshold) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨threeSites_nine_arc_threshold, constantThirteen, constant_thirteen_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual constantThirteen constant_thirteen_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@threeSites_nine_arc_threshold) (Realization signature) Type Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Threshold.threeSites_nine_arc_threshold
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Threshold.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Threshold
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Threshold
