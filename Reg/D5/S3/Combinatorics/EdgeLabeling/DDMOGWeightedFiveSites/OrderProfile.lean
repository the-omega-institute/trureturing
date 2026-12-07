import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites.OrderProfile
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the ornament order in the threshold for attainment. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites.OrderProfile

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.AceskaLortRippergerSparsest14
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites (five_sites_order_profile)
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Threshold.CoreData (label)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ k => k) (fun e => nomatch e)

private def constantEighteen : Realization signature :=
  realize signature (fun _ _ _ => 18) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    (∀ {V W : Type} [Fintype V] [Fintype W] {G : Digraph V} {g : V → ℤ}
      {H : Digraph W} {h : W → ℤ}, IsDDMLabeling G g → UnshiftedAttachment 5 G g H h →
      15 ≤ edgeCount H ∧ (Fintype.card W ≤ 20 → 16 ≤ edgeCount H)) ∧
    (∀ k : ℕ, 18 ≤ R.readout () () k → ∃ n : ℕ, ∃ H : Digraph (Fin k),
      IsDDMLabeling (⊥ : Digraph (Fin n)) (fun v => (v.val : ℤ) + 1) ∧
      UnshiftedAttachment 5 (⊥ : Digraph (Fin n)) (fun v => (v.val : ℤ) + 1) H (label n) ∧
      (k ≤ 20 → edgeCount H = 16) ∧ (21 ≤ k → edgeCount H = 15))

private theorem constant_eighteen_fails : ¬ arena.Law constantEighteen := by
  intro law
  obtain ⟨_, H, _, _, small, _⟩ := law.2 0 le_rfl
  have count := small (Nat.zero_le 20)
  have empty : edgeCount H = 0 := by
    classical
    unfold edgeCount
    exact Fintype.card_of_isEmpty
  simp [empty] at count

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  exact ⟨(), 17, 18, by decide⟩

def family : Registration arena (type_of% @five_sites_order_profile) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨five_sites_order_profile, constantEighteen, constant_eighteen_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual constantEighteen constant_eighteen_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@five_sites_order_profile) (Realization signature) Type Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites.five_sites_order_profile
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites.OrderProfile.family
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
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites.OrderProfile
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

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFiveSites.OrderProfile
