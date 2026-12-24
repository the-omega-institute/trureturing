import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.Rotations.SO3DirectedTrace
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false

noncomputable section

open Matrix LeanInformationAudit
open _root_.D5.S3.Geometry.Rotations.SO3DirectedTrace
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Geometry.Rotations.SO3DirectedTrace

private abbrev RotationMatrix := Matrix (Fin 3) (Fin 3) ℝ
private abbrev signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => RotationMatrix) (fun _ => ℝ)

private def observed : Realization signature :=
  realize signature (fun _ _ M => M.trace) (fun e => nomatch e)

private def overstated : Realization signature :=
  realize signature (fun _ _ M => M.trace + 1) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def traceLaw (R : Realization signature) : Prop :=
  ∀ {Q : RotationMatrix}, Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
    ∀ {u v w : ℝ}, 0 < u → u ^ 2 ≤ symmetricDirectedSq Q → skewDirectedSq Q ≤ v ^ 2 →
    0 ≤ w → 1 - u ^ 2 ≤ w ^ 2 →
    let q := ((1 + w) / 2) * (v / u) ^ 2
    R.readout () () Q ≤ (3 * q - 1) / (1 + q)

private def transferLaw (R : Realization signature) : Prop :=
  ∀ {O M : RotationMatrix}, Oᵀ * O = 1 →
    ∀ {u v w e : ℝ}, 0 < u → u ^ 2 ≤ symmetricDirectedSq O → skewDirectedSq O ≤ v ^ 2 →
    0 ≤ w → 1 - u ^ 2 ≤ w ^ 2 → |M.trace - O.trace| ≤ e →
    let q := ((1 + w) / 2) * (v / u) ^ 2
    (1 - 3 * q) / (1 + q) - e ≤ |R.readout () () M|

private abbrev traceArena : Arena := ⟨signature, traceLaw⟩
private abbrev transferArena : Arena := ⟨signature, transferLaw⟩

private def halfTurn : RotationMatrix := !![0, 1, 0; 1, 0, 0; 0, 0, -1]

private theorem halfTurn_orthogonal : halfTurnᵀ * halfTurn = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [halfTurn, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

private theorem halfTurn_special :
    halfTurn ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  apply Matrix.mem_specialOrthogonalGroup_iff.mpr
  exact ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr halfTurn_orthogonal,
    by norm_num [halfTurn, Matrix.det_fin_three]⟩

private theorem overstated_fails : ¬ traceArena.Law overstated := by
  intro h
  have bad := h (Q := halfTurn) halfTurn_special (u := 1) (v := 0) (w := 0)
    (by norm_num) (by norm_num [symmetricDirectedSq, halfTurn])
    (by norm_num [skewDirectedSq, halfTurn]) (by norm_num) (by norm_num)
  norm_num [overstated, realize, halfTurn, Matrix.trace, Fin.sum_univ_three] at bad

private theorem erased_fails : ¬ transferArena.Law erased := by
  intro h
  have bad := h (O := halfTurn) (M := halfTurn) halfTurn_orthogonal
    (u := 1) (v := 0) (w := 0) (e := 0) (by norm_num)
    (by norm_num [symmetricDirectedSq, halfTurn]) (by norm_num [skewDirectedSq, halfTurn])
    (by norm_num) (by norm_num) (by simp)
  norm_num [erased, realize] at bad

private theorem trace_dependence : ObservationalDependence signature observed := by
  rintro ⟨⟩
  refine ⟨(), (0 : RotationMatrix), (1 : RotationMatrix), ?_⟩
  norm_num [observed, realize]

def traceEvidence : Registration traceArena (type_of% (@trace_le_of_directed_sq)) where
  actual := observed
  bridge := Iff.rfl
  variation := ⟨trace_le_of_directed_sq, overstated, overstated_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    traceLaw observed overstated overstated_fails
  dependence := trace_dependence

def transferEvidence : Registration transferArena (type_of% (@abs_trace_ge_of_polar_error)) where
  actual := observed
  bridge := Iff.rfl
  variation := ⟨abs_trace_ge_of_polar_error, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    transferLaw observed erased erased_fails
  dependence := trace_dependence

def traceRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@trace_le_of_directed_sq) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Rotations.SO3DirectedTrace.trace_le_of_directed_sq.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Rotations.SO3DirectedTrace.traceEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨traceArena⟩
  objectArena := .source ⟨traceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source traceArena ⟨traceEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ M => M.trace) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.SO3DirectedTrace
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def transferRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@abs_trace_ge_of_polar_error) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Rotations.SO3DirectedTrace.abs_trace_ge_of_polar_error.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Rotations.SO3DirectedTrace.transferEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨transferArena⟩
  objectArena := .source ⟨transferArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source transferArena ⟨transferEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ M => M.trace) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.SO3DirectedTrace
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Rotations.SO3DirectedTrace
