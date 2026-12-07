import D5.S3.Geometry.Lorentz.CausalElasticAngularMoments
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Geometry.Lorentz.CausalElasticAngularMoments
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.CausalElasticAngularMoments

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ cross => cross) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def angularLaw (R : Realization signature) : Prop :=
  ∀ (a b x y longitudinal weight : ℝ),
    weight * (quadrupole a b x y + quadrupole a b (-y) x +
      quadrupole a b (-x) (-y) + quadrupole a b y (-x)) = 0 ∧
    weight * (longitudinal * quadrupole a b x y + longitudinal * quadrupole a b (-y) x +
      longitudinal * quadrupole a b (-x) (-y) + longitudinal * quadrupole a b y (-x)) = 0 ∧
    weight * (x * quadrupole a b x y - y * quadrupole a b (-y) x -
      x * quadrupole a b (-x) (-y) + y * quadrupole a b y (-x)) = 0 ∧
    weight * (y * quadrupole a b x y + x * quadrupole a b (-y) x -
      y * quadrupole a b (-x) (-y) - x * quadrupole a b y (-x)) = 0 ∧
    weight * (x * y * quadrupole a b x y - x * y * quadrupole a b x (-y)) =
      4 * weight * R.readout () () b * x ^ 2 * y ^ 2

private abbrev arena : Arena := ⟨signature, angularLaw⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have cross := (law 0 1 1 1 0 1).2.2.2.2
  change (1 : ℝ) * (1 * 1 * quadrupole 0 1 1 1 - 1 * 1 * quadrupole 0 1 1 (-1)) =
    4 * 1 * 0 * 1 ^ 2 * 1 ^ 2 at cross
  norm_num [quadrupole] at cross

def source : Registration arena (type_of% weighted_moments_and_cross) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨weighted_moments_and_cross, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    exact ⟨(), 0, 1, zero_ne_one⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    weighted_moments_and_cross (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.Lorentz.CausalElasticAngularMoments.weighted_moments_and_cross.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.CausalElasticAngularMoments.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ cross => cross) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.CausalElasticAngularMoments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "arg", "arg",
        "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.CausalElasticAngularMoments
