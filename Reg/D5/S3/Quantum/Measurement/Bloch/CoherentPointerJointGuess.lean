import D5.S3.Quantum.Measurement.Bloch.CoherentPointerJointGuess
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Erasing the sine quadrature changes the optimal compatible guessing contrast. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.CoherentPointerJointGuess
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Measurement.Bloch.CoherentPointerJointGuess

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ × ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ sine => Real.sqrt (1 - sine.2 ^ 2)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private def law (M : Realization signature) : Prop :=
  ∀ (sine : ℝ × ℝ) (bound : ℝ), sine.1 ^ 2 + sine.2 ^ 2 ≤ 1 →
    let optimum := M.readout () () sine
    guessLaw sine bound ↔ bound = optimum

private abbrev arena : Arena := ⟨signature, law⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro bad
  have erasedLaw := bad (0, 1) 1 (by norm_num)
  change guessLaw (0, 1) 1 ↔ (1 : ℝ) = 1 at erasedLaw
  have contradiction := (coherent_pointer_joint_guess (0, 1) 1 (by norm_num)).mp
    (erasedLaw.mpr rfl)
  norm_num at contradiction

def source : Registration arena (type_of% @coherent_pointer_joint_guess) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coherent_pointer_joint_guess, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), (0, 0), (0, 1), ?_⟩
    change Real.sqrt (1 - (0 : ℝ) ^ 2) ≠ Real.sqrt (1 - (1 : ℝ) ^ 2)
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coherent_pointer_joint_guess) (Realization signature) Unit Unit where
  unitName := `CoherentPointerJointGuess.coherent_pointer_joint_guess.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Bloch.CoherentPointerJointGuess.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ sine => Real.sqrt (1 - sine.2 ^ 2))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Bloch.CoherentPointerJointGuess
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Measurement.Bloch.CoherentPointerJointGuess
