import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the high-label assignment in the attained nine-arc ornament. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.AceskaLortRippergerSparsest14
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Fin 7 → ℤ) (fun _ => Fin 7 → ℤ)

private def actual : Realization signature :=
  realize signature (fun _ _ h => h) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    (∀ {V W : Type} [Fintype V] [Fintype W] (G : Digraph V) (g : V → ℤ)
      (H : Digraph W) (h : W → ℤ),
      Std.Asymm G.Adj → IsDDMLabeling G g → Fintype.card W ≤ 7 →
      UnshiftedAttachment 2 G g H h → Fintype.card W = 7 ∧ 9 ≤ edgeCount H) ∧
    (∃ (G : Digraph (Fin 2)) (g : Fin 2 → ℤ) (H : Digraph (Fin 7)) (h : Fin 7 → ℤ),
      Std.Asymm G.Adj ∧ IsDDMLabeling G g ∧
      UnshiftedAttachment 2 G g H (R.readout () () h) ∧ edgeCount H = 9)

private theorem zero_fails : ¬ arena.Law zero := by
  rintro ⟨_, G, g, H, h, _, _, hh, _⟩
  have h0 := hh.1.mapsTo (show (0 : Fin 7) ∈ Set.univ from Set.mem_univ _)
  change (0 : ℤ) ∈ Set.Icc ((Fintype.card (Fin 2) : ℤ) + 1)
    ((Fintype.card (Fin 2) : ℤ) + Fintype.card (Fin 7)) at h0
  norm_num at h0

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), (fun i => i.val + 3), (fun _ => 0), ?_⟩
  intro h
  have h0 : (3 : ℤ) = 0 := congrFun h (0 : Fin 7)
  omega

def family : Registration arena (type_of% @twoSites_minimum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨twoSites_minimum, zero, zero_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual zero zero_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@twoSites_minimum) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.twoSites_minimum
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ h => h) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites
