import D5.S3.Quantum.AURICOmega.NativeHurwitzMinimax
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Bind the signed overlap after two applications of the native word. -/

open scoped Quaternion

namespace Reg.D5.S3.Quantum.AURICOmega.NativeHurwitzMinimax

open _root_.D5.S3.Quantum.AURICOmega.NativeHurwitzMinimax
open _root_.D5.S3.Quantum.AURICOmega.HurwitzGateRelation (Gate)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

set_option autoImplicit false

private abbrev signature :=
  SingleDependentReadout.signature Unit (fun _ => List Gate) (fun _ => ℍ[ℚ] → ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ word x => (star x * wordAction word (wordAction word x)).re)
    (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ word : List Gate, ∃ x : ℍ[ℚ], r.readout () () word x ≠ 0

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
    refine ⟨(), [], [1], ?_⟩
    intro same
    have point := congrFun same (1 : ℍ[ℚ])
    change (star (1 : ℍ[ℚ]) * wordAction [] (wordAction [] 1)).re =
      (star (1 : ℍ[ℚ]) * wordAction [1] (wordAction [1] 1)).re at point
    revert point
    decide +kernel

def fidelityAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@native_word_second_nonorthogonal) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.NativeHurwitzMinimax.native_word_second_nonorthogonal.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.NativeHurwitzMinimax.overlapSource
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨overlapSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ word x => (star x * wordAction word (wordAction word x)).re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.NativeHurwitzMinimax
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.NativeHurwitzMinimax
