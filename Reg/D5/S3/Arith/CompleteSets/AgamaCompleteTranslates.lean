import D5.S3.Arith.CompleteSets.AgamaCompleteTranslates
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The product of the translated pair varies with the shift. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.CompleteSets.AgamaCompleteTranslates

open _root_.D5.S3.Arith.CompleteSets.AgamaCompleteTranslates
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators Pointwise

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℤ) (fun _ => ℤ)

private def actual : Realization signature :=
  realize signature (fun _ _ s => ∏ x ∈ ({3, 6} : Finset ℤ) + {s}, x) (fun e => nomatch e)

private def zeroProduct : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ s : ℤ,
    ((∑ x ∈ ({3, 6} : Finset ℤ) + {s}, x) ∣ R.readout () () s) ↔
      s ∈ ({-9, -6, -5, -4, -3, 0} : Finset ℤ)

private theorem zeroProduct_fails : ¬ arena.Law zeroProduct := by
  intro law
  have h : (∑ x ∈ ({3, 6} : Finset ℤ) + {1}, x) ∣ zeroProduct.readout () () 1 := by
    change _ ∣ (0 : ℤ)
    exact dvd_zero _
  exact (by decide : (1 : ℤ) ∉ ({-9, -6, -5, -4, -3, 0} : Finset ℤ)) ((law 1).mp h)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  exact ⟨(), (0 : ℤ), (1 : ℤ), by decide⟩

def family : Registration arena (type_of% complete_translate_three_six_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨complete_translate_three_six_iff, zeroProduct, zeroProduct_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual zeroProduct zeroProduct_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    complete_translate_three_six_iff (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.CompleteSets.AgamaCompleteTranslates.complete_translate_three_six_iff.audit
  realizationName := `Reg.D5.S3.Arith.CompleteSets.AgamaCompleteTranslates.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => ∏ x ∈ ({3, 6} : Finset ℤ) + {s}, x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.CompleteSets.AgamaCompleteTranslates
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.CompleteSets.AgamaCompleteTranslates
