import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Scaled
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the ornament order in the upper label bound for positive-copy attainment. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Scaled

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.AceskaLortRippergerSparsest14
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments (edgeless_ddm)
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Threshold
  (threeSites_nine_arc_threshold)
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Scaled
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
    (∀ {V W : Type} [Fintype V] [Fintype W] {s : ℕ}
        {G : Digraph V} {g : V → ℤ} {H : Digraph W} {h : W → ℤ},
      IsDDMLabeling G g → UnshiftedAttachment s G g H h → 3 * s ≤ edgeCount H) ∧
    (∀ r n k : ℕ, 1 ≤ r → 3 * (16 * r - 15) ≤ n → n < 4 * (15 * r - 14) →
      16 * (16 * r - 15) ≤ n + R.readout () () k →
      ∃ (W : Type) (_fW : Fintype W) (H : Digraph W) (h : W → ℤ),
        Fintype.card W = k ∧
        UnshiftedAttachment (3 * r) (⊥ : Digraph (Fin n)) (fun v => (v.val : ℤ) + 1) H h ∧
        edgeCount H = 9 * r) ∧
    (∀ n k : ℕ,
      UnshiftedAttachment 0 (⊥ : Digraph (Fin n)) (fun v => (v.val : ℤ) + 1)
        (⊥ : Digraph (Fin k)) (fun v => (v.val : ℤ) + ((n : ℤ) + 1)) ∧
      edgeCount (⊥ : Digraph (Fin k)) = 0)

private theorem constant_thirteen_fails : ¬ arena.Law constantThirteen := by
  intro h
  obtain ⟨W, inst, H, labels, hW, ha, hc⟩ := h.2.1 1 3 12 (by decide) (by decide) (by decide) (by decide)
  letI := inst
  have hmin := (threeSites_nine_arc_threshold.1 _ _ H labels (edgeless_ddm 3) ha).2 hW.le
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), 12, 13, ?_⟩
  change (12 : ℕ) ≠ 13
  decide

def family : Registration arena (type_of% @scaled_site_counts) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨scaled_site_counts, constantThirteen, constant_thirteen_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual constantThirteen constant_thirteen_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scaled_site_counts) (Realization signature) Type Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Scaled.scaled_site_counts
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Scaled.family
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
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Scaled
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "fn", "arg", "body", "body", "body", "body", "body", "body",
        "domain", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Scaled
