import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites.SmallOrders
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the ornament order in the attainment premise of the five-site profile. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites.SmallOrders

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.AceskaLortRippergerSparsest14
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Threshold.CoreData (label)
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites (five_sites_small_order_profile)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ k => k) (fun e => nomatch e)

private def constantSixteen : Realization signature :=
  realize signature (fun _ _ _ => 16) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    (∀ {V W : Type} [Fintype V] [Fintype W] {G : Digraph V} {g : V → ℤ}
      {H : Digraph W} {h : W → ℤ}, IsDDMLabeling G g → UnshiftedAttachment 5 G g H h →
      Fintype.card W ≤ 17 → 16 ≤ Fintype.card W ∧ 17 ≤ edgeCount H) ∧
    (∀ k : ℕ, 16 ≤ R.readout () () k → k ≤ 17 → ∃ H : Digraph (Fin k),
      IsDDMLabeling (⊥ : Digraph (Fin 5)) (fun v => (v.val : ℤ) + 1) ∧
      UnshiftedAttachment 5 (⊥ : Digraph (Fin 5)) (fun v => (v.val : ℤ) + 1)
        H (label 5) ∧ edgeCount H = 17)

private theorem constant_sixteen_fails : ¬ arena.Law constantSixteen := by
  intro h
  obtain ⟨H, hg, ha, _⟩ := h.2 0 le_rfl (by decide)
  have impossible := (five_sites_small_order_profile.1 hg ha (by simp)).1
  simp at impossible

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  exact ⟨(), 0, 16, by decide⟩

def family : Registration arena (type_of% @five_sites_small_order_profile) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨five_sites_small_order_profile, constantSixteen, constant_sixteen_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual constantSixteen constant_sixteen_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@five_sites_small_order_profile) (Realization signature) Type Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites.five_sites_small_order_profile
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites.SmallOrders.family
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
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites.SmallOrders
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

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites.SmallOrders
