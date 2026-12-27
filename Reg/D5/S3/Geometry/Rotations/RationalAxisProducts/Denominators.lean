import D5.S3.Geometry.Rotations.RationalAxisProducts.Denominators
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registration for the least common denominator of the rotation of a primitive quaternion. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Geometry.Rotations.RationalAxisProducts.Denominators

open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.Denominators
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Quaternion
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.RotationIsomorphism

namespace OddPart

private abbrev sig : Signature :=
  signature Unit (fun _ => ℍ[ℤ]) (fun _ => ℤ)

private def actual : Realization sig :=
  realize sig (fun _ _ q => normSq q)
    (fun e => nomatch e)

/-- A norm that vanishes would make an odd denominator zero. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r :=
    ∀ {q : ℍ[ℤ]} (_ : Primitive q), Odd (lcd (rotOf (toQ q))) ∧
      ∃ k ≤ 2, r.readout () () q = 2 ^ k * lcd (rotOf (toQ q))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨h1, k, -, h2⟩ := h (q := ⟨1, 0, 0, 0⟩) (by norm_num [Primitive])
  have h3 : (0 : ℤ) = 2 ^ k * lcd (rotOf (toQ ⟨1, 0, 0, 0⟩)) := h2
  exact mul_ne_zero (pow_ne_zero k two_ne_zero) (Int.natCast_ne_zero.mpr h1.pos.ne') h3.symm

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), ⟨1, 0, 0, 0⟩, ⟨1, 2, 0, 0⟩, fun e => ?_⟩
  have e' : normSq (⟨1, 0, 0, 0⟩ : ℍ[ℤ]) = normSq (⟨1, 2, 0, 0⟩ : ℍ[ℤ]) := e
  rw [normSq_def', normSq_def'] at e'
  norm_num at e'

def source : Registration arena (type_of% @lcd_rotOf) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@lcd_rotOf, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@lcd_rotOf) (Realization sig) Unit Unit where
  unitName := .str ``lcd_rotOf "__information_unit"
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
  readout := some (realize sig (fun _ _ q => normSq q)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.RationalAxisProducts.Denominators
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OddPart

end Reg.D5.S3.Geometry.Rotations.RationalAxisProducts.Denominators
