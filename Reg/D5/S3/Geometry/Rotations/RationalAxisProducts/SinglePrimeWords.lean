import D5.S3.Geometry.Rotations.RationalAxisProducts.SinglePrimeWords
import D5.S3.Geometry.Rotations.RationalAxisProducts.MissedRotations
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registration for the rotations of prime denominator reached by one prime. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Geometry.Rotations.RationalAxisProducts.SinglePrimeWords

open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.SinglePrimeWords
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Quaternion
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.RotationIsomorphism
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.Denominators
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.MissedRotations
  (denominator_thirteen_detour)

namespace AxisFactor

private abbrev sig : Signature :=
  signature (Σ _ : Fin 3, ℤ) (fun _ => ℤ) (fun _ => ℍ[ℤ])

private def actual : Realization sig :=
  realize sig (fun _ p b => axisZ p.1 p.2 b)
    (fun e => nomatch e)

/-- A trivial right factor exists for every quaternion. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r :=
    ∀ {p : ℕ} (_ : p.Prime) {y : ℍ[ℤ]} (_ : Primitive y)
        (_ : lcd (rot (cls y) : Matrix (Fin 3) (Fin 3) ℚ) = p),
      rot (cls y) ∈ primeAxisGroup p ↔
        ∃ w : ℍ[ℤ], ∃ e : Fin 3, ∃ a b : ℤ, a ^ 2 + b ^ 2 = p ∧ y = w * r.readout () ⟨e, a⟩ b

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hd := denominator_thirteen_detour.2.2.2.2.2.2.2
  exact hd.2 ((h (p := 13) (by norm_num) (y := ⟨1, 2, 2, 2⟩)
    (by norm_num [Primitive]) hd.1).mpr
      ⟨⟨1, 2, 2, 2⟩, 0, 3, 2, by norm_num, (mul_one _).symm⟩)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨0, 1⟩, 0, 1, fun e => ?_⟩
  have e' : axisZ 0 1 0 = axisZ 0 1 1 := e
  have e2 : (0 : ℤ) = 1 := congrArg QuaternionAlgebra.imI e'
  norm_num at e2

def source : Registration arena (type_of% @mem_primeAxisGroup_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_primeAxisGroup_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_primeAxisGroup_iff) (Realization sig) Unit Unit where
  unitName := .str ``mem_primeAxisGroup_iff "__information_unit"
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
  readout := some (realize sig (fun _ p b => axisZ p.1 p.2 b)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.RationalAxisProducts.SinglePrimeWords
    definition := none
    coordinates := #[6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "body", "arg", "body",
        "arg", "body", "arg", "body", "arg", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AxisFactor

end Reg.D5.S3.Geometry.Rotations.RationalAxisProducts.SinglePrimeWords
