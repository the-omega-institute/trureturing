import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.OrderProfile
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the ornament order in the attainment premise. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.OrderProfile

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.AceskaLortRippergerSparsest14
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites (four_sites_order_profile)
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
    (∀ {W V : Type} [Fintype W] [Fintype V] {G : Digraph V} {g : V → ℤ}
      {H : Digraph W} {h : W → ℤ}, IsDDMLabeling G g → UnshiftedAttachment 4 G g H h →
      13 ≤ Fintype.card W ∧ (if Fintype.card W = 13 then 14 else 13) ≤ edgeCount H) ∧
    (∀ k : ℕ, 13 ≤ R.readout () () k → ∃ H : Digraph (Fin k),
      IsDDMLabeling (⊥ : Digraph (Fin 5)) (fun i => (i.val : ℤ) + 1) ∧
      UnshiftedAttachment 4 (⊥ : Digraph (Fin 5)) (fun i => (i.val : ℤ) + 1)
        H (fun i => (i.val : ℤ) + 6) ∧ edgeCount H = (if k = 13 then 14 else 13))

private theorem constant_thirteen_fails : ¬ arena.Law constantThirteen := by
  intro law
  obtain ⟨_, hg, ha, _⟩ := law.2 0 le_rfl
  have lower := (four_sites_order_profile.1 hg ha).1
  simp at lower

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  exact ⟨(), 12, 13, by decide⟩

def family : Registration arena (type_of% @four_sites_order_profile) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨four_sites_order_profile, constantThirteen, constant_thirteen_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual constantThirteen constant_thirteen_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@four_sites_order_profile) (Realization signature) Type Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.four_sites_order_profile
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.OrderProfile.family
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
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.OrderProfile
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

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.OrderProfile
