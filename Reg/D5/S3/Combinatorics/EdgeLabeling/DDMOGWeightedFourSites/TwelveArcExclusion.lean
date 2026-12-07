import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcExclusion
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeThreeCycles
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the internal arc count in the four-site lower bound. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcExclusion

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling
open AceskaLortRippergerSparsest14
open DDMOGThreeNodeOrnaments.WeightedSum (Positions UnshiftedAttachment cycles next)
open DDMOGFourNodeThreeCycles (threeCycles_fourNode_minimum)
open DDMOGWeightedFourSites (four_sites_thirteen_le)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev Params := Σ W : Type, Fintype W

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Params (fun p => Digraph p.1) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ p H => @edgeCount p.1 p.2 H) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

open Classical in
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {W : Type} [fW : Fintype W] {V : Type} [Fintype V]
      {G : Digraph V} {g : V → ℤ} {H : Digraph W} {h : W → ℤ},
    IsDDMLabeling G g → UnshiftedAttachment 4 G g H h →
    13 ≤ R.readout () ⟨W, fW⟩ H

private theorem pentagon_count : edgeCount (cycles 3 5) = 15 := by
  classical
  let edge : Positions 3 5 ≃ {e : Positions 3 5 × Positions 3 5 // (cycles 3 5).Adj e.1 e.2} :=
    { toFun := fun v => ⟨(v, next v), rfl⟩
      invFun := fun e => e.val.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨_, _⟩, he⟩ => Subtype.ext (Prod.ext rfl he.symm) }
  unfold edgeCount
  rw [← Fintype.card_congr edge]
  simp [Positions]

private theorem zero_fails : ¬ arena.Law zero := by
  intro law
  obtain ⟨G, g, _, hg, h, ha⟩ := threeCycles_fourNode_minimum.2
  have count : 13 ≤ (0 : ℕ) := law hg ha
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨Positions 3 5, inferInstance⟩, cycles 3 5, ⊥, ?_⟩
  change edgeCount (cycles 3 5) ≠ edgeCount (⊥ : Digraph (Positions 3 5))
  have empty : edgeCount (⊥ : Digraph (Positions 3 5)) = 0 := by
    classical
    unfold edgeCount
    rw [Fintype.card_subtype]
    simp
  rw [pentagon_count, empty]
  decide

def family : Registration arena (type_of% @four_sites_thirteen_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@four_sites_thirteen_le, zero, zero_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual zero zero_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@four_sites_thirteen_le) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.four_sites_thirteen_le
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcExclusion.family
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
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcExclusion
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcExclusion
