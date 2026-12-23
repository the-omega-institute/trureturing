import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.Minimum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the high-label assignment in the attained eight-arc ornament. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.Minimum

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.AceskaLortRippergerSparsest14
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.Minimum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature ℕ (fun k => Fin k → ℤ) (fun k => Fin k → ℤ)

private def actual : Realization signature :=
  realize signature (fun _ _ h => h) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ), 8 ≤ k →
    (∀ {V W : Type} [Fintype V] [Fintype W] (G : Digraph V) (g : V → ℤ)
      (H : Digraph W) (h : W → ℤ), IsDDMLabeling G g → Fintype.card W = k →
      UnshiftedAttachment 2 G g H h → 8 ≤ edgeCount H) ∧
    (∃ (g : Fin 2 → ℤ) (H : Digraph (Fin k)) (h : Fin k → ℤ),
      IsDDMLabeling ⊥ g ∧
      UnshiftedAttachment 2 ⊥ g H (R.readout () k h) ∧ edgeCount H = 8)

private theorem zero_fails : ¬ arena.Law zero := by
  intro h
  obtain ⟨g, H, f, _, hh, _⟩ := (h 8 (by decide)).2
  have h0 := hh.1.mapsTo (Set.mem_univ (0 : Fin 8))
  change (0 : ℤ) ∈ Set.Icc ((Fintype.card (Fin 2) : ℤ) + 1)
    ((Fintype.card (Fin 2) : ℤ) + Fintype.card (Fin 8)) at h0
  norm_num at h0

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨8, (fun i => i.val + 3), (fun _ => 0), ?_⟩
  intro h
  have h0 : (3 : ℤ) = 0 := congrFun h (0 : Fin 8)
  omega

def family : Registration arena (type_of% @twoSites_minimum_eight) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨twoSites_minimum_eight, zero, zero_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual zero zero_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@twoSites_minimum_eight) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.Minimum.twoSites_minimum_eight
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.Minimum.family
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
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.Minimum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "arg", "body", "arg", "body", "arg",
        "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.Minimum
