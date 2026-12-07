import D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64PayloadGramImage
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64PayloadGramImage

open _root_.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64PayloadGramImage
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

namespace Classification

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℚ (fun _ => ℚ) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ x z => deficit x z) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    (∀ x z : ℚ, ¬ PurePreparable 0 x z) ∧
    (∀ x z : ℚ, PurePreparable 1 x z ↔ R.readout () x z = 0) ∧
    (∀ x z : ℚ, PurePreparable 2 x z ↔ ∃ r : ℚ, deficit x z = r ^ 2) ∧
    (∀ k : ℕ, (k = 3 ∨ k = 4) → ∀ x z : ℚ,
      PurePreparable k x z ↔ ∃ i j l : ℚ, deficit x z = i ^ 2 + j ^ 2 + l ^ 2) ∧
    (∀ k : ℕ, 5 ≤ k → ∀ x z : ℚ, PurePreparable k x z ↔ x ^ 2 + z ^ 2 ≤ 1)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hP : PurePreparable 1 0 0 := (h.2.1 0 0).mpr rfl
  have hd := (pure_image_classification.2.1 0 0).mp hP
  norm_num [deficit] at hd

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨0, 0, 1, ?_⟩
  change deficit 0 0 ≠ deficit 0 1
  norm_num [deficit]

def source : Registration arena (type_of% @pure_image_classification) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨pure_image_classification, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64PayloadGramImage.pure_image_classification) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64PayloadGramImage.pure_image_classification.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64PayloadGramImage.Classification.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ x z => deficit x z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64PayloadGramImage
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["arg", "fn", "arg", "body", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Classification

namespace SameImage

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ k => SamePureImage k) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => True) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ k : ℕ, R.readout () () k ↔ k = 3 ∨ k = 4

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have h₁ := (h 0).mp trivial
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 3, 0, ?_⟩
  change SamePureImage 3 ≠ SamePureImage 0
  intro h
  have h₃ : SamePureImage 3 := (samePureImage_iff 3).mpr (Or.inl rfl)
  rw [h, samePureImage_iff] at h₃
  omega

def source : Registration arena (type_of% @samePureImage_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨samePureImage_iff, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64PayloadGramImage.samePureImage_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64PayloadGramImage.samePureImage_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64PayloadGramImage.SameImage.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => SamePureImage k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64PayloadGramImage
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SameImage

end Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64PayloadGramImage
