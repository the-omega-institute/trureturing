import D5.S3.Arith.CyclotomicFields.GoldenAntiNormSaturation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
noncomputable section
namespace Reg.D5.S3.Arith.CyclotomicFields.GoldenAntiNormSaturation.Saturated
open _root_.D5.S3.Arith.CyclotomicFields.GoldenAntiNormSaturation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature where
  Params := ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance
private def actual : Realization sig :=
  realize sig (fun _ v n => n-v) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ (n v a b d : ℕ), v≤n → a+b+d=n → n-v≤a → v≤d →
    a=V.readout () v n ∧ b=0 ∧ d=v
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := (h 2 1 1 0 1 (by decide) (by decide) (by decide) (by decide)).1
  change 1=0 at hh
  omega
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨1, 1, 2, ?_⟩
  change (1 : ℕ)-1 ≠ 2-1
  decide

def family : Registration arena (type_of% saturated_budget) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨saturated_budget, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim,
      rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@saturated_budget) (Realization sig) Unit Unit where
  unitName := `D5.S3.Arith.CyclotomicFields.GoldenAntiNormSaturation.saturated_budget.__information_unit
  realizationName := `Reg.D5.S3.Arith.CyclotomicFields.GoldenAntiNormSaturation.Saturated.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ v n => n-v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.CyclotomicFields.GoldenAntiNormSaturation
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","fn","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Arith.CyclotomicFields.GoldenAntiNormSaturation.Saturated
