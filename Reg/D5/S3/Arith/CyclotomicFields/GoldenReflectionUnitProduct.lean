import D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.Geom
open _root_.D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.GoldenReflectionTrace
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
  realize sig (fun _ p n => geom p n) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ (p n : ℕ), 1≤p → V.readout () p n * (p-1) + 1 = p^n
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := h 2 1 (by decide)
  change (0 : ℕ)*(2-1)+1=2^1 at hh
  exact (by decide : ¬ ((0 : ℕ)*(2-1)+1=2^1)) hh
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨2, 0, 1, ?_⟩
  change geom 2 0 ≠ geom 2 1
  decide
def family : Registration arena (type_of% geom_identity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨geom_identity, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim,
      rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@geom_identity) (Realization sig) Unit Unit where
  unitName := `D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.GoldenReflectionTrace.geom_identity.__information_unit
  realizationName := `Reg.D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.Geom.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p n => geom p n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","fn","arg","fn","arg","fn","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.Geom

namespace Reg.D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.Different
open _root_.D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.GoldenReflectionTrace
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
  realize sig (fun _ p n => differentSum p n) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law V := ∀ (p n : ℕ), 1≤p → V.readout () p n + geom p n + 1 = (n+1)*p^n
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := h 2 1 (by decide)
  change (0 : ℕ)+geom 2 1+1=(1+1)*2^1 at hh
  exact (by decide : ¬ ((0 : ℕ)+geom 2 1+1=(1+1)*2^1)) hh
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨2, 0, 1, ?_⟩
  change differentSum 2 0 ≠ differentSum 2 1
  decide
def family : Registration arena (type_of% different_identity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨different_identity, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim,
      rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@different_identity) (Realization sig) Unit Unit where
  unitName := `D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.GoldenReflectionTrace.different_identity.__information_unit
  realizationName := `Reg.D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.Different.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p n => differentSum p n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","fn","arg","fn","arg","fn","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Arith.CyclotomicFields.GoldenReflectionUnitProduct.Different
