import D5.S3.Analytic.CalibratedWalshTilt
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Read out the sum-direction weight belonging to the calibrated dot product. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.CalibratedWalshTilt
open LeanInformationAudit Set

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Analytic.CalibratedWalshTilt

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ c => 1 + c) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def angleLaw (R : Realization signature) : Prop :=
  ∀ c : ℝ, c ∈ Icc (0 : ℝ) 1 →
    let sumWeight := R.readout () () c
    detectorDot 0 = 0 ∧ detectorDot (2 / 3) = 1 ∧
    (∀ x ∈ Icc (0 : ℝ) (2 / 3), 0 < deriv detectorDot x) ∧
    StrictMonoOn detectorDot (Icc (0 : ℝ) (2 / 3)) ∧
    ∃! x : ℝ, x ∈ Icc (0 : ℝ) (2 / 3) ∧
      sumWeight * sumTerm x = (1 - c) * differenceTerm x

private abbrev arena : Arena := ⟨signature, angleLaw⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨x, ⟨hx, hzero⟩, _⟩ := (law 0 (by norm_num)).2.2.2.2
  have hx0 := hx.1
  have hpos : 0 < differenceTerm x := by
    unfold differenceTerm
    positivity
  norm_num [erased, realize] at hzero
  linarith only [hpos, hzero]

def source : Registration arena (type_of% @unique_calibrated_walsh_tilt) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@unique_calibrated_walsh_tilt, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change (1 : ℝ) + 0 ≠ 1 + 1
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unique_calibrated_walsh_tilt) (Realization signature) Unit Unit where
  unitName := `CalibratedWalshTilt.unique_calibrated_walsh_tilt.__information_unit
  realizationName := `Reg.D5.S3.Analytic.CalibratedWalshTilt.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ c => 1 + c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.CalibratedWalshTilt
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.CalibratedWalshTilt
