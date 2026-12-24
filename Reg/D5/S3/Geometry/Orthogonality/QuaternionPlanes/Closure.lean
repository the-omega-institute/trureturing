import D5.S3.Geometry.Orthogonality.QuaternionPlanes.Closure
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift

/-! Source-bound audits for quaternion plane closure and orthogonal dimension. -/

open scoped Quaternion
open _root_.D5.S3.Geometry.Orthogonality.QuaternionPlanes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Module
open Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Orthogonality.QuaternionPlanes.Closure

universe u

noncomputable section

private abbrev Base := Σ K : Type u, Field K
private abbrev Quat (p : Base.{u}) := letI := p.2; ℍ[p.1]
private abbrev Space (p : Base.{u}) := letI := p.2; Submodule p.1 (Quat p)
private abbrev TestField := ULift.{u} ℚ

namespace Ternary

private abbrev Inputs := Σ p : Base.{u}, Quat p × Quat p
private abbrev sig := signature Inputs.{u} (fun p => Quat p.1) (fun p => Quat p.1)

private def actual : Realization sig.{u} :=
  realize sig (fun _ p x => letI := p.1.2; x * star p.2.1 * p.2.2) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ p _ => letI := p.1.2; 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {K : Type u} [F : Field K] (U : Submodule K ℍ[K]) (_hU : finrank K U ≤ 2)
    {x y z : ℍ[K]} (_hx : x ∈ U) (_hy : y ∈ U) (_hz : z ∈ U),
    R.readout () ⟨⟨K, F⟩, y, z⟩ x ∈ U

private theorem bad : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  let U : Submodule TestField.{u} ℍ[TestField.{u}] := ⊥
  have hz : 0 ∈ U := U.zero_mem
  have hU : finrank TestField.{u} U ≤ 2 := by simp [U]
  have hh := h U hU hz hz hz
  change (1 : ℍ[TestField.{u}]) ∈ (⊥ : Submodule TestField.{u} ℍ[TestField.{u}]) at hh
  simp at hh

def source : Registration arena.{u} (type_of% @triple_mem_of_finrank_le_two.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨triple_mem_of_finrank_le_two, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    refine ⟨⟨⟨TestField.{u}, inferInstance⟩, 1, 1⟩, 0, 1, ?_⟩
    change (0 : ℍ[TestField.{u}]) * star 1 * 1 ≠ 1 * star 1 * 1
    simp

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@triple_mem_of_finrank_le_two.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``triple_mem_of_finrank_le_two "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p x => letI := p.1.2; x * star p.2.1 * p.2.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Orthogonality.QuaternionPlanes.Closure
    definition := none
    coordinates := #[0, 1, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := some #["fn", "arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Ternary

namespace Dimension

private abbrev sig := signature Base.{u} Space.{u} (fun _ => ℕ)

private def actual : Realization sig.{u} :=
  realize sig (fun _ p U => letI := p.2; finrank p.1 U) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => 4) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {K : Type u} [F : Field K] (U : Submodule K ℍ[K]),
    finrank K (pairing.orthogonal U) = 4 - R.readout () ⟨K, F⟩ U

private theorem bad : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  let U : Submodule TestField.{u} ℍ[TestField.{u}] := ⊥
  have hh := h U
  change finrank TestField.{u} (pairing.orthogonal U) = 4 - 4 at hh
  rw [finrank_orthogonal, show finrank TestField.{u} U = 0 by simp [U]] at hh
  omega

def source : Registration arena.{u} (type_of% @finrank_orthogonal.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨finrank_orthogonal, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    refine ⟨⟨TestField.{u}, inferInstance⟩, ⊥, ⊤, ?_⟩
    change finrank TestField.{u} (⊥ : Submodule TestField.{u} ℍ[TestField.{u}]) ≠
      finrank TestField.{u} (⊤ : Submodule TestField.{u} ℍ[TestField.{u}])
    rw [finrank_bot, finrank_top]
    have h := (QuaternionAlgebra.linearEquivTuple (-1 : TestField.{u}) 0 (-1)).finrank_eq
    have h4 : finrank TestField.{u} ℍ[TestField.{u}] = 4 := by simpa using h
    omega

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@finrank_orthogonal.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``finrank_orthogonal "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p U => letI := p.2; finrank p.1 U) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Orthogonality.QuaternionPlanes.Closure
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := some #["fn", "fn", "fn", "arg", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Dimension

end

end Reg.D5.S3.Geometry.Orthogonality.QuaternionPlanes.Closure
