import D5.S3.Quantum.AURICOmega.OutputPlane.Klein64OutputPlaneSymmetry
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Quantum.AURICOmega.OutputPlane.Klein64OutputPlaneSymmetry

open _root_.D5.S3.Quantum.AURICOmega.OutputPlane.Klein64OutputPlaneSymmetry
open _root_.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℚ × ℚ) (fun _ => State)

private def actual : Realization signature :=
  realize signature (fun _ _ p => output p.1 p.2) (fun e => nomatch e)

/-- A diagonal readout with one nonzero entry `X`; it keeps `X²` as purity but not the trace. -/
private def bad (X : ℚ) : State := Matrix.diagonal (Pi.single (false, 0) X)

private def erased : Realization signature :=
  realize signature (fun _ _ p => bad p.1) (fun e => nomatch e)

private theorem trace_bad (X : ℚ) : (bad X).trace = X := by
  simp [bad, Matrix.trace_diagonal]

private theorem trace_bad_sq (X : ℚ) : (bad X * bad X).trace = X ^ 2 := by
  rw [bad, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp [Pi.single_apply, sq]

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ X Z Y W : ℚ,
    (R.readout () () (X, Z) * R.readout () () (X, Z)).trace =
        (R.readout () () (Y, W) * R.readout () () (Y, W)).trace ↔
      OrthogonallySimilar (R.readout () () (X, Z)) (R.readout () () (Y, W))

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have h₁ := h 1 0 (-1) 0
  change (bad 1 * bad 1).trace = (bad (-1) * bad (-1)).trace ↔
    OrthogonallySimilar (bad 1) (bad (-1)) at h₁
  obtain ⟨Q, hQ, hconj⟩ := h₁.mp (by rw [trace_bad_sq, trace_bad_sq]; norm_num)
  have ht := congrArg Matrix.trace hconj
  rw [Matrix.trace_mul_cycle, hQ, one_mul, trace_bad, trace_bad] at ht
  norm_num at ht

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), (0, 0), (0, 1), ?_⟩
  change output 0 0 ≠ output 0 1
  intro h
  have entry := congrArg (fun M : State => M (false, 0) (false, 0)) h
  norm_num [output, sheet] at entry

def source : Registration arena (type_of% @purity_eq_iff_orthogonallySimilar) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨purity_eq_iff_orthogonallySimilar, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S3.Quantum.AURICOmega.OutputPlane.Klein64OutputPlaneSymmetry.purity_eq_iff_orthogonallySimilar) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.OutputPlane.Klein64OutputPlaneSymmetry.purity_eq_iff_orthogonallySimilar.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.OutputPlane.Klein64OutputPlaneSymmetry.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => output p.1 p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.OutputPlane.Klein64OutputPlaneSymmetry
