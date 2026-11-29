import D5.S3.Midline.Cayley.StationaryJetKernel
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Ring.CharZero

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Midline.Cayley.StationaryJetKernel
open _root_.D5.S3.Midline.Cayley.StationaryJetKernel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)
def actual : Realization signature :=
  realize signature (fun _ _ ell => ell + 1) (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

universe u
abbrev arena : Arena where
  signature := signature
  Law R := ∀ {K : Type u} [Field K] [CharZero K]
    (P H : K[X]) (_ : P ≠ 0) (ell : ℕ),
    X ^ ell ∣ H.derivative * P - H * P.derivative ↔
      ∃ c : K, X ^ (R.readout () () ell - P.rootMultiplicity 0) ∣ H - C c * P

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  letI : CharZero (ULift.{u} ℚ) :=
    (ULift.ringEquiv : ULift.{u} ℚ ≃+* ℚ).toRingHom.charZero
  have hbad := (@h (ULift.{u} ℚ) inferInstance inferInstance 1 X one_ne_zero 1).mpr
    (show ∃ c : ULift.{u} ℚ, (X : (ULift.{u} ℚ)[X]) ^ (0 - (1 : (ULift.{u} ℚ)[X]).rootMultiplicity 0) ∣
      X - C c * 1 from ⟨0, by simp⟩)
  norm_num [derivative_X, derivative_one, X_dvd_iff] at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℕ) + 1 ≠ 1 + 1
  norm_num

def family : Registration arena.{u} (type_of% (@stationary_ideal_iff.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@stationary_ideal_iff.{u}, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@stationary_ideal_iff.{u}) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Midline.Cayley.StationaryJetKernel.stationary_ideal_iff.__information_unit
  realizationName := `Reg.D5.S3.Midline.Cayley.StationaryJetKernel.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ ell => ell + 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Midline.Cayley.StationaryJetKernel
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false}]}
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Midline.Cayley.StationaryJetKernel
