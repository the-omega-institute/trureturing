import D5.S3.Quantum.AURICOmega.Hurwitz.NativeHurwitzMinimax
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Bind the signed overlap after two applications of the native word. -/

open scoped Quaternion

namespace Reg.D5.S3.Quantum.AURICOmega.Hurwitz.NativeHurwitzMinimax

open _root_.D5.S3.Quantum.AURICOmega.Hurwitz.NativeHurwitzMinimax
open _root_.D5.S3.Quantum.AURICOmega.HurwitzGateRelation (Gate)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

set_option autoImplicit false

private abbrev signature :=
  SingleDependentReadout.signature ℍ[ℚ] (fun _ => ℍ[ℚ]) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ x image => (star x * image).re)
    (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ word : List Gate, ∃ x : ℍ[ℚ], r.readout () x (wordAction word (wordAction word x)) ≠ 0

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨x, empty⟩ := law []
  exact empty rfl

def overlapSource : Registration arena (type_of% (@native_word_second_nonorthogonal)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨native_word_second_nonorthogonal, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    rintro ⟨⟩
    refine ⟨1, 0, 1, ?_⟩
    change (star (1 : ℍ[ℚ]) * 0).re = (star (1 : ℍ[ℚ]) * 1).re → False
    decide +kernel

def overlapAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@native_word_second_nonorthogonal) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Hurwitz.NativeHurwitzMinimax.native_word_second_nonorthogonal.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Hurwitz.NativeHurwitzMinimax.overlapSource
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨overlapSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ x image => (star x * image).re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Hurwitz.NativeHurwitzMinimax
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.Hurwitz.NativeHurwitzMinimax
