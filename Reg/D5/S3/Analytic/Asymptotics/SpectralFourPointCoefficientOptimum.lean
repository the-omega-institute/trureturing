import D5.S3.Analytic.Asymptotics.SpectralFourPointCoefficientOptimum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source registration for the intersection of the coefficient constraints. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.SpectralFourPointCoefficientOptimum
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Analytic.Asymptotics.SpectralFourPointCoefficientOptimum

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p q => q / (p.1 + p.2)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ h C q : ℝ, 0 < h → 0 < C → 0 < q →
    let K := R.readout () ⟨h, C⟩ q
    let E := h * K
    let score := fun k e : ℝ => e / (8 + 4 * k + 2 * e)
    0 < K ∧ 0 < E ∧ E = q - C * K ∧
    score K E = h * q / (8 * (h + C) + (4 + 2 * h) * q) ∧
    ∀ k e : ℝ, 0 ≤ k → 0 ≤ e → e ≤ h * k → e ≤ q - C * k →
      e ≤ E ∧ score k e ≤ score K E ∧
      (score k e = score K E ↔ k = K ∧ e = E)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := (law 1 1 1 one_pos one_pos one_pos).1
  norm_num [erased, realize] at h

def source : Registration arena (type_of% @spectral_four_point_coefficient_optimum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spectral_four_point_coefficient_optimum, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨⟨1, 1⟩, 1, 2, ?_⟩
    change (1 : ℝ) / (1 + 1) ≠ 2 / (1 + 1)
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@spectral_four_point_coefficient_optimum) (Realization signature) Unit Unit where
  unitName := `SpectralFourPointCoefficientOptimum.spectral_four_point_coefficient_optimum.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Asymptotics.SpectralFourPointCoefficientOptimum.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p q => q / (p.1 + p.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Asymptotics.SpectralFourPointCoefficientOptimum
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Asymptotics.SpectralFourPointCoefficientOptimum
