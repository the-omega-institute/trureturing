import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.Attainment
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the ornament order in the premise of eventual attainment. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.Attainment

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.AceskaLortRippergerSparsest14
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.Attainment
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ k => k) (fun e => nomatch e)

private def constantThirty : Realization signature :=
  realize signature (fun _ _ _ => 30) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    (∀ {V W : Type} [Fintype V] [Fintype W] {G : Digraph V} {g : V → ℤ}
      {H : Digraph W} {h : W → ℤ}, IsDDMLabeling G g →
      UnshiftedAttachment 4 G g H h → 13 ≤ edgeCount H) ∧
    (∀ k : ℕ, 30 ≤ R.readout () () k → ∃ H : Digraph (Fin k),
      IsDDMLabeling (⊥ : Digraph (Fin 6)) (fun i => (i.val : ℤ) + 1) ∧
      UnshiftedAttachment 4 (⊥ : Digraph (Fin 6)) (fun i => (i.val : ℤ) + 1)
        H (fun i => (i.val : ℤ) + 7) ∧ edgeCount H = 13)

private theorem constant_thirty_fails : ¬ arena.Law constantThirty := by
  intro h
  obtain ⟨H, hg, ha, _⟩ := h.2 0 le_rfl
  have hsites := ((unshiftedAttachment_iff hg).mp ha).2.2.2.2.2
  simp at hsites

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  exact ⟨(), 0, 30, by decide⟩

def family : Registration arena (type_of% @four_sites_eventual_minimum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨four_sites_eventual_minimum, constantThirty, constant_thirty_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual constantThirty constant_thirty_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@four_sites_eventual_minimum) (Realization signature) Type Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.Attainment.four_sites_eventual_minimum
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.Attainment.family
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
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.Attainment
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.Attainment
