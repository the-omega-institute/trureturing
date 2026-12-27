import D5.S3.Geometry.Rotations.RationalAxisProducts.AxisRotations
import D5.S3.Geometry.Rotations.RationalAxisProducts.MissedRotations
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registrations for the products of rational rotations about the coordinate axes. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Geometry.Rotations.RationalAxisProducts.AxisRotations

open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.AxisRotations
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Quaternion
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions (cls axisZ)
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.RotationIsomorphism
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.Denominators
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.MissedRotations
  (denominator_thirteen_detour)

private theorem exists_lcd_ne : ∃ R S : SO3, lcd R ≠ lcd S :=
  ⟨rot (cls (axisZ 0 1 (-2))), rot (cls (axisZ 1 3 2)), by
    rw [denominator_thirteen_detour.2.2.2.2.1, denominator_thirteen_detour.2.2.2.2.2.1]
    norm_num⟩

namespace Products

private abbrev sig : Signature :=
  signature Unit (fun _ => SO3) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ R => lcd (R : Matrix (Fin 3) (Fin 3) ℚ))
    (fun e => nomatch e)

/-- A constant denominator three would exclude the identity. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 3) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r :=
    ∀ R : SO3,
      (R ∈ Subgroup.closure (⋃ b, axisRot b) ↔
          ∀ p : ℕ, p.Prime → p ∣ r.readout () () R → p % 4 = 1) ∧
        ∀ a b : Fin 3, a ≠ b → (R ∈ Subgroup.closure (axisRot a ∪ axisRot b) ↔
          ∀ p : ℕ, p.Prime → p ∣ lcd R → p % 4 = 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 := (h 1).1.mp (Subgroup.one_mem _) 3 (by norm_num) (dvd_refl _)
  norm_num at h1

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  obtain ⟨R, S, h⟩ := exists_lcd_ne
  exact ⟨(), R, S, h⟩

def source : Registration arena (type_of% @mem_closure_axisRot_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_closure_axisRot_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_closure_axisRot_iff) (Realization sig) Unit Unit where
  unitName := .str ``mem_closure_axisRot_iff "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ R => lcd (R : Matrix (Fin 3) (Fin 3) ℚ))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.RationalAxisProducts.AxisRotations
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Products

namespace Bounded

private abbrev sig : Signature :=
  signature Unit (fun _ => SO3) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ R => lcd (R : Matrix (Fin 3) (Fin 3) ℚ))
    (fun e => nomatch e)

/-- A constant denominator three leaves no rotation in the set on the right. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 3) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r :=
    ∀ (X : ℕ) {a b : Fin 3} (_ : a ≠ b),
      (Subgroup.closure {R : SO3 | (R ∈ axisRot a ∨ R ∈ axisRot b) ∧
          ∀ p : ℕ, p.Prime → p ∣ lcd R → p % 4 = 1 ∧ p ≤ X} : Set SO3) =
        {R : SO3 | ∀ p : ℕ, p.Prime → p ∣ r.readout () () R → p % 4 = 1 ∧ p ≤ X}

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 : (1 : SO3) ∈ {R : SO3 | ∀ p : ℕ, p.Prime → p ∣ 3 → p % 4 = 1 ∧ p ≤ 0} :=
    (h 0 (show (0 : Fin 3) ≠ 1 by decide)) ▸ Subgroup.one_mem _
  have h2 := (h1 3 (by norm_num) (dvd_refl _)).1
  norm_num at h2

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  obtain ⟨R, S, h⟩ := exists_lcd_ne
  exact ⟨(), R, S, h⟩

def source : Registration arena (type_of% @closure_axisRot_bounded) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@closure_axisRot_bounded, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@closure_axisRot_bounded) (Realization sig) Unit Unit where
  unitName := .str ``closure_axisRot_bounded "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ R => lcd (R : Matrix (Fin 3) (Fin 3) ℚ))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.RationalAxisProducts.AxisRotations
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "body", "body", "body", "domain",
        "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Bounded

end Reg.D5.S3.Geometry.Rotations.RationalAxisProducts.AxisRotations
