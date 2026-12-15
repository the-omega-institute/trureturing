import D5.S3.LinearAlgebra.Matrix.OuterProductSignStability
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Exact scalar comparison readouts for the outer-product inverse estimate. -/

namespace Reg.D5.S3.LinearAlgebra.Matrix.OuterProductSignStability

open _root_.D5.S3.LinearAlgebra.Matrix.OuterProductSignStability
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false
noncomputable section
universe u

abbrev signature : Signature :=
  SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

def ordered : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

def equal : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

def indiscriminate : Realization signature :=
  realize signature (fun _ _ _ _ => True) (fun e => nomatch e)

private theorem ordered_dependence : ObservationalDependence signature ordered := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro he
  have hh : (1 : ℝ) ≤ 0 := Eq.mp (congrFun he 0) le_rfl
  norm_num at hh

private theorem equal_dependence : ObservationalDependence signature equal := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro he
  have hh : (1 : ℝ) = 0 := Eq.mp (congrFun he 0) rfl
  norm_num at hh

namespace Stability

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ι : Type u} [Fintype ι] (x y : ι → ℝ),
    R.readout () () ((min (∑ i, (x i - y i)^2) (∑ i, (x i + y i)^2))^2)
      (2 * ∑ i, ∑ j, (x i * x j - y i * y j)^2)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  exact h (ι := ULift.{u} Unit) (fun _ => 0) (fun _ => 0)

def evidence : Registration arena.{u} (type_of% (@sign_stability.{u})) where
  actual := ordered
  bridge := Iff.rfl
  variation := ⟨@sign_stability.{u}, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law ordered rejected rejected_law
  dependence := ordered_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sign_stability.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.LinearAlgebra.Matrix.OuterProductSignStability.sign_stability.audit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.OuterProductSignStability.Stability.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨evidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.OuterProductSignStability
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Stability

namespace Fibre

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ι : Type u} [Finite ι] (x y : ι → ℝ),
    (∀ i j, R.readout () () (x i * x j) (y i * y j)) → x = y ∨ x = -y

private theorem rejected_law : ¬ arena.{u}.Law indiscriminate := by
  intro h
  have bad := h (ι := ULift.{u} Unit) (fun _ => 1) (fun _ => 0) (fun _ _ => trivial)
  rcases bad with he | he
  · have H := congrFun he (ULift.up ())
    norm_num at H
  · have H := congrFun he (ULift.up ())
    change (1 : ℝ) = -0 at H
    norm_num at H

def evidence : Registration arena.{u} (type_of% (@eq_or_eq_neg_of_outer_eq.{u})) where
  actual := equal
  bridge := Iff.rfl
  variation := ⟨@eq_or_eq_neg_of_outer_eq.{u}, indiscriminate, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law equal indiscriminate rejected_law
  dependence := equal_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eq_or_eq_neg_of_outer_eq.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.LinearAlgebra.Matrix.OuterProductSignStability.eq_or_eq_neg_of_outer_eq.audit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.OuterProductSignStability.Fibre.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨evidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.OuterProductSignStability
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Fibre

namespace Sharpness

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {K : ℝ},
    (∀ x y : Fin 2 → ℝ,
      (min (∑ i, (x i - y i)^2) (∑ i, (x i + y i)^2))^2 ≤
        K * ∑ i, ∑ j, (x i * x j - y i * y j)^2) →
      R.readout () () 2 K

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h (K := 2) sign_stability

def evidence : Registration arena (type_of% (@sharp_constant)) where
  actual := ordered
  bridge := Iff.rfl
  variation := ⟨@sharp_constant, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law ordered rejected rejected_law
  dependence := ordered_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_constant) (Realization signature) Unit Unit where
  unitName := `D5.S3.LinearAlgebra.Matrix.OuterProductSignStability.sharp_constant.audit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.OuterProductSignStability.Sharpness.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.OuterProductSignStability
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Sharpness

end
end Reg.D5.S3.LinearAlgebra.Matrix.OuterProductSignStability
