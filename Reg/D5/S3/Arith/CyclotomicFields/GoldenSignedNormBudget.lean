import D5.S3.Arith.CyclotomicFields.GoldenSignedNormBudget
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
noncomputable section
namespace Reg.D5.S3.Arith.CyclotomicFields.GoldenSignedNormBudget.UpperBound
open _root_.D5.S3.Arith.CyclotomicFields.GoldenSignedNormBudget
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
  realize sig (fun _ n v => min n v) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ (n v a b d B : ℕ), a+b+d=n → n-v≤a → B≤b →
    d+B ≤ V.readout () n v
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := h 2 2 0 1 1 1 (by decide) (by decide) (by decide)
  change 2 ≤ 0 at hh
  omega
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨2, 0, 1, ?_⟩
  change min (2 : ℕ) 0 ≠ min 2 1
  decide

def family : Registration arena (type_of% upper_unit_defect_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨upper_unit_defect_bound, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim,
      rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@upper_unit_defect_bound) (Realization sig) Unit Unit where
  unitName := `D5.S3.Arith.CyclotomicFields.GoldenSignedNormBudget.upper_unit_defect_bound.__information_unit
  realizationName := `Reg.D5.S3.Arith.CyclotomicFields.GoldenSignedNormBudget.UpperBound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ n v => min n v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.CyclotomicFields.GoldenSignedNormBudget
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.CyclotomicFields.GoldenSignedNormBudget.UpperBound

namespace Reg.D5.S3.Arith.CyclotomicFields.GoldenSignedNormBudget.FirstMinus
open _root_.D5.S3.Arith.CyclotomicFields.GoldenSignedNormBudget
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance
private def actual : Realization sig :=
  realize sig (fun _ _ n => n-1) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ (n a b d : ℕ), 1≤n → a+b+d=n → n-1≤a → 1≤b →
    a=V.readout () () n ∧ b=1 ∧ d=0
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := (h 2 1 1 0 (by decide) (by decide) (by decide) (by decide)).1
  change 1 = 0 at hh
  omega
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 1, 2, ?_⟩
  change (1 : ℕ)-1 ≠ 2-1
  decide

def family : Registration arena (type_of% first_minus_at_depth_one) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨first_minus_at_depth_one, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim,
      rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@first_minus_at_depth_one) (Realization sig) Unit Unit where
  unitName := `D5.S3.Arith.CyclotomicFields.GoldenSignedNormBudget.first_minus_at_depth_one.__information_unit
  realizationName := `Reg.D5.S3.Arith.CyclotomicFields.GoldenSignedNormBudget.FirstMinus.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ n => n-1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.CyclotomicFields.GoldenSignedNormBudget
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","fn","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Arith.CyclotomicFields.GoldenSignedNormBudget.FirstMinus
