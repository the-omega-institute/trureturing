import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.ProcessReconstruction.PauliDiagonalPPTSharp
import Reg.Support.SingleDependentReadout

/-! Source-bound audits of the realignment trace norm in the bound and its attainment. -/

namespace Reg.D5.S3.Quantum.ProcessReconstruction.PauliDiagonalPPTSharp

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.ProcessReconstruction.PauliDiagonalPPTTomography
open _root_.D5.S3.Quantum.Entanglement.Witness.RealignmentSchurBound
  (realign singularVector)
open _root_.D5.S3.Quantum.Foundation.FiniteTraceDistance
  (traceNorm traceNorm_of_posSemidef)
open _root_.D5.S3.Quantum.Dynamics.KickedIsingNegativityRefutation (partialTranspose)
open _root_.Matrix
open scoped ComplexOrder MatrixOrder

open private equalityCoeff from D5.S3.Quantum.ProcessReconstruction.PauliDiagonalPPTSharp

set_option autoImplicit false
noncomputable section

private abbrev Realigned := Matrix (QubitPair × QubitPair) (QubitPair × QubitPair) ℂ

abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Realigned) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ R => traceNorm R) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 0, 1, ?_⟩
  change traceNorm (0 : Realigned) ≠ traceNorm (1 : Realigned)
  have h0 : traceNorm (0 : Realigned) = 0 := by
    simp [_root_.D5.S3.Quantum.Foundation.FiniteTraceDistance.traceNorm, Matrix.trace]
  have hp : (1 : Realigned).PosSemidef := Matrix.PosSemidef.one
  have h1 := congrArg Complex.re (traceNorm_of_posSemidef hp)
  change traceNorm (1 : Realigned) = (1 : Realigned).trace.re at h1
  rw [h0, h1, Matrix.trace_one]
  norm_num [Fintype.card_prod]

abbrev boundArena : Arena where
  signature := signature
  Law S := ∀ (coeff : BellLabel → ℝ),
    (diagonalProbe twoQubitPauli coeff).PosSemidef →
    (partialTranspose (diagonalProbe twoQubitPauli coeff)).PosSemidef →
    (diagonalProbe twoQubitPauli coeff).trace = 1 →
    let R := realign (diagonalProbe twoQubitPauli coeff)
    S.readout () () R ≤ 5 / 4 + 3 * Finset.univ.inf' Finset.univ_nonempty (singularVector R)

abbrev attainmentArena : Arena where
  signature := signature
  Law S := ∀ (a : ℝ), 3 / 4 ≤ a → a ≤ 1 →
    let ρ := diagonalProbe twoQubitPauli (equalityCoeff a)
    let R := realign ρ
    ρ.PosSemidef ∧ (partialTranspose ρ).PosSemidef ∧ ρ.trace = 1 ∧
    S.readout () () R = 1 / 2 + a ∧
    Finset.univ.inf' Finset.univ_nonempty (singularVector R) = a / 3 - 1 / 4

private theorem rejected_bound : ¬ boundArena.Law rejected := by
  intro h
  obtain ⟨hρ, hpt, htr, _, hmin⟩ := two_qubit_ppt_realignment_attains 1 (by norm_num) le_rfl
  have hb := h (equalityCoeff 1) hρ hpt htr
  change (2 : ℝ) ≤ 5 / 4 + 3 * Finset.univ.inf' Finset.univ_nonempty
    (singularVector (realign (diagonalProbe twoQubitPauli (equalityCoeff 1)))) at hb
  rw [hmin] at hb
  norm_num at hb

private theorem rejected_attainment : ¬ attainmentArena.Law rejected := by
  intro h
  have he := (h 1 (by norm_num) le_rfl).2.2.2.1
  change (2 : ℝ) = 1 / 2 + 1 at he
  norm_num at he

def boundFamily : Registration boundArena (type_of% @two_qubit_ppt_realignment_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_qubit_ppt_realignment_bound, rejected, rejected_bound⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    boundArena.Law actual rejected rejected_bound
  dependence := dependence

def attainmentFamily : Registration attainmentArena
    (type_of% @two_qubit_ppt_realignment_attains) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_qubit_ppt_realignment_attains, rejected, rejected_attainment⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    attainmentArena.Law actual rejected rejected_attainment
  dependence := dependence

def boundAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_qubit_ppt_realignment_bound) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.ProcessReconstruction.PauliDiagonalPPTSharp.boundUnit
  realizationName := `Reg.D5.S3.Quantum.ProcessReconstruction.PauliDiagonalPPTSharp.boundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundArena⟩
  objectArena := .source ⟨boundArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundArena ⟨boundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ R => traceNorm R) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.ProcessReconstruction.PauliDiagonalPPTSharp
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def attainmentAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_qubit_ppt_realignment_attains) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.ProcessReconstruction.PauliDiagonalPPTSharp.attainmentUnit
  realizationName := `Reg.D5.S3.Quantum.ProcessReconstruction.PauliDiagonalPPTSharp.attainmentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨attainmentArena⟩
  objectArena := .source ⟨attainmentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source attainmentArena ⟨attainmentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ R => traceNorm R) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.ProcessReconstruction.PauliDiagonalPPTSharp
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "arg", "fn", "arg",
        "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.ProcessReconstruction.PauliDiagonalPPTSharp
