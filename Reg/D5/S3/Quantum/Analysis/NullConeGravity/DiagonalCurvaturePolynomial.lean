import D5.S3.Quantum.Analysis.NullConeGravity.DiagonalCurvaturePolynomial
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum

/-! Source-equivalent diagonal curvature coefficient registration. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.DiagonalCurvaturePolynomial

open _root_.D5.S3.Quantum.Analysis.NullConeGravity.DiagonalCurvaturePolynomial
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => ℝ × ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ d => energyCoefficient d) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let observe := R.readout () ()
    ∀ moments : ℝ × ℝ,
      let p := moments.1
      let Q := moments.2
      let A := p - Q
      let B := p - 1
      let C := scalarCoefficient moments
      let R2 := -3 * C ^ 2 / 2 + 2 * p * C * (p - 3)
      let Ric2 := -3 * (A ^ 2 + B ^ 2 * Q) / 2 - (p * A - B * Q) * (p - 3)
      observe moments = 2 * R2 + 4 * Ric2 ∧
      observe (p, 2 * p - p ^ 2) = 4 * p * (p - 1) ^ 2 * (3 - 2 * p) ∧
      (0 < p → Q < p ^ 2 →
        (observe moments = 0 ∧ C = 0 ↔ p = 3 / 2 ∧ Q = 3 / 4)) ∧
      (∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
        p = x + y + z → Q = x ^ 2 + y ^ 2 + z ^ 2 →
        (observe moments = 0 ∧ C = 0 ↔ x = 1 / 2 ∧ y = 1 / 2 ∧ z = 1 / 2))

private noncomputable abbrev equalPowers : ℝ × ℝ := (1, 1 / 3)

private noncomputable abbrev unequalPowers : ℝ × ℝ := (1, 1 / 2)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hf := (h equalPowers).1
  change (0 : ℝ) =
    2 * (-3 * scalarCoefficient equalPowers ^ 2 / 2 +
      2 * 1 * scalarCoefficient equalPowers * (1 - 3)) +
    4 * (-3 * ((1 - 1 / 3) ^ 2 + (1 - 1) ^ 2 * (1 / 3)) / 2 -
      (1 * (1 - 1 / 3) - (1 - 1) * (1 / 3)) * (1 - 3)) at hf
  norm_num [scalarCoefficient, equalPowers] at hf

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), equalPowers, unequalPowers, ?_⟩
  change energyCoefficient equalPowers ≠ energyCoefficient unequalPowers
  norm_num [energyCoefficient, equalPowers, unequalPowers]

def source : Registration arena (type_of% @diagonal_curvature_polynomial) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨diagonal_curvature_polynomial, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@diagonal_curvature_polynomial) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.NullConeGravity.DiagonalCurvaturePolynomial.diagonal_curvature_polynomial.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.DiagonalCurvaturePolynomial.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ d => energyCoefficient d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.DiagonalCurvaturePolynomial
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.DiagonalCurvaturePolynomial
