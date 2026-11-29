import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.VertexAlgebra.StateField.C48MLDEUniqueness

set_option autoImplicit false

namespace Reg.D5.S3.VertexAlgebra.StateField.C48MLDEUniqueness

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.VertexAlgebra.StateField.C48MLDEUniqueness
open PowerSeries (C constantCoeff constantCoeff_C)

noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => PowerSeries ℂ) (fun _ => PowerSeries ℂ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {E2 E4 E6 f g : PowerSeries ℂ},
    constantCoeff E2 = -1 / 12 →
    constantCoeff E4 = 1 / 720 →
    constantCoeff E6 = -1 / 30240 →
    mlde E2 E4 E6 f = 0 →
    mlde E2 E4 E6 g = 0 →
    constantCoeff f = constantCoeff g →
    R.readout () () f g

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let E2 : PowerSeries ℂ := C (-1 / 12)
  let E4 : PowerSeries ℂ := C (1 / 720)
  let E6 : PowerSeries ℂ := C (-1 / 30240)
  exact h (E2 := E2) (E4 := E4) (E6 := E6) (f := 0) (g := 0)
    (constantCoeff_C _) (constantCoeff_C _) (constantCoeff_C _)
    (map_zero _) (map_zero _) rfl

def family : Registration arena (type_of% @eq_of_solutions) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eq_of_solutions, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := by
    intro role
    refine ⟨(), 0, 1, ?_⟩
    intro h
    exact (one_ne_zero : (1 : PowerSeries ℂ) ≠ 0) (Eq.mp (congrFun h 0) rfl)

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@eq_of_solutions) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.VertexAlgebra.StateField.C48MLDEUniqueness.eq_of_solutions.__information_unit
  realizationName := `Reg.D5.S3.VertexAlgebra.StateField.C48MLDEUniqueness.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.StateField.C48MLDEUniqueness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.VertexAlgebra.StateField.C48MLDEUniqueness
