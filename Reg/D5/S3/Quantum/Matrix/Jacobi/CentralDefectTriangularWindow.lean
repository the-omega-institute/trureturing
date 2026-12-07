import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Matrix.Jacobi.CentralDefectTriangularWindow
import Reg.Support.SingleDependentReadout

/-! Dependence of the central path observation on the time-window horizon. -/

noncomputable section
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Matrix.CentralSqrtTwoDefectGap
open _root_.D5.S3.Quantum.Matrix.Jacobi.ReflectedSpectralWindow
open _root_.D5.S3.Quantum.Matrix.Jacobi.TriangularSpectralWindow
open _root_.D5.S3.Quantum.Matrix.Jacobi.CentralDefectTriangularWindow
open scoped Matrix.Norms.L2Operator

namespace Reg.D5.S3.Quantum.Matrix.Jacobi.CentralDefectTriangularWindow

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℝ) (fun _ => ℝ)

private def observed (n : ℕ) (T : ℝ) : ℝ :=
  triangularMean T (fun t => ‖evolution (centralDefect (n + 1) (by omega)) t (Fin.last _) 0‖ ^ 2)

private def actual : Realization signature :=
  realize signature (fun _ n T => observed n T) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (T ε : ℝ), 0 < ε → ε < 1 →
    letI : Nontrivial (Fin (2 * (n + 1) - 1 + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    let A := centralDefect (n + 1) (by omega)
    let δ := actualGap (central_hermitian n).eigenvalues
    0 < δ ∧ (2 * Real.sqrt 2 / (1 + Real.sqrt 2)^2) / (n+1 : ℝ)^3 ≤ δ ∧
    (Real.pi / (δ * Real.sqrt ε) ≤ T →
      (1-ε)/(2*(n+1 : ℝ)) ≤ R.readout () n T)

private def sampleGap : ℝ :=
  letI : Nontrivial (Fin (2 * (0 + 1) - 1 + 1)) := Fin.nontrivial_iff_two_le.mpr (by decide)
  actualGap (central_hermitian 0).eigenvalues

private def sampleHorizon : ℝ := Real.pi / (sampleGap * Real.sqrt (1/2))

private theorem sample_bound : (1/4 : ℝ) ≤ observed 0 sampleHorizon := by
  have h := central_defect_triangular_average 0 sampleHorizon (1/2) (by norm_num) (by norm_num)
  have h' := h.2.2 (by change sampleHorizon ≤ sampleHorizon; rfl)
  change (1-(1/2 : ℝ))/(2*((0 : ℕ) + (1 : ℝ))) ≤ observed 0 sampleHorizon at h'
  norm_num at h' ⊢
  exact h'

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := (h 0 sampleHorizon (1/2) (by norm_num) (by norm_num)).2.2
    (by change sampleHorizon ≤ sampleHorizon; rfl)
  change (1-(1/2 : ℝ))/(2*((0 : ℕ) + (1 : ℝ))) ≤ -1 at hh
  norm_num at hh

private theorem dependence : ObservationalDependence signature actual := by
  intro r
  cases r
  refine ⟨0, sampleHorizon, 0, ?_⟩
  change observed 0 sampleHorizon ≠ observed 0 0
  have hz : observed 0 0 = 0 := by simp [observed, triangularMean]
  rw [hz]
  exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/4) sample_bound).ne'

def family : Registration arena (type_of% central_defect_triangular_average) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨central_defect_triangular_average, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      central_defect_triangular_average (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Matrix.Jacobi.CentralDefectTriangularWindow.central_defect_triangular_average.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Matrix.Jacobi.CentralDefectTriangularWindow.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n T => observed n T) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Matrix.Jacobi.CentralDefectTriangularWindow
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Matrix.Jacobi.CentralDefectTriangularWindow
