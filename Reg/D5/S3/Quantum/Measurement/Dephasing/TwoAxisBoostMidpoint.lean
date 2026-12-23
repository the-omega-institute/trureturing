import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.Measurement.Dephasing.TwoAxisBoostMidpoint

noncomputable section

namespace Reg.D5.S3.Quantum.Measurement.Dephasing.TwoAxisBoostMidpoint

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Measurement.Dephasing.TwoAxisBoostMidpoint

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ slope => slope) (fun e => nomatch e)

def zeroSlope : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law q :=
    ∀ {ax az bx bz e β : ℝ},
      3 / 4 ≤ β → β < 1 → e ≤ 1 / 4 →
      |ax - (1 - bx ^ 2) / (1 + β * bx)| ≤ e →
      |ax - (1 - bx ^ 2) / (1 - β * bx)| ≤ e →
      |az - (1 - bz ^ 2) / (1 + β * bz)| ≤ e →
      |az - (1 - bz ^ 2) / (1 - β * bz)| ≤ e →
      |ax| + |bx| ≤ 1 → |az| + |bz| ≤ 1 →
      ax ^ 2 + bx ^ 2 + bz ^ 2 ≤ 1 → az ^ 2 + bx ^ 2 + bz ^ 2 ≤ 1 →
      (1 - e ≤ q.readout () () ax ∧ |bx| ≤ e ∧ (1 - ax + |bx|) / 2 ≤ e) ∧
      (1 - e ≤ az ∧ |bz| ≤ e ∧ (1 - az + |bz|) / 2 ≤ e)

private theorem zeroSlope_fails : ¬ arena.Law zeroSlope := by
  intro enforce
  have impossible : (1 : ℝ) - 0 ≤ 0 :=
    (enforce (ax := 1) (az := 1) (bx := 0) (bz := 0) (e := 0) (β := 4 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).1.1
  norm_num at impossible

def family : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@midpoint_stability, zeroSlope, zeroSlope_fails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨zeroSlope, fun other h => (h (Subsingleton.elim other role)).elim, rfl,
        zeroSlope_fails⟩
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro role
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℝ) ≠ 1
    norm_num

def slopeRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@midpoint_stability) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Dephasing.TwoAxisBoostMidpoint.midpoint_stability.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Dephasing.TwoAxisBoostMidpoint.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ slope => slope) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.TwoAxisBoostMidpoint
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Measurement.Dephasing.TwoAxisBoostMidpoint
