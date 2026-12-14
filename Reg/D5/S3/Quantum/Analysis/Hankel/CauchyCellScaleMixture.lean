import D5.S3.Quantum.Analysis.Hankel.CauchyCellScaleMixture
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellScaleMixture

open LeanInformationAudit MeasureTheory Real
open _root_.D5.S3.Quantum.Analysis.Hankel.CauchyCell
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ a => a) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), 0, 1, by change (0 : ℝ) ≠ 1; exact zero_ne_one⟩

namespace DensityWeight

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ x : ℝ,
    density b x = (R.readout () () a / b) * density a x +
      (1 - a / b) * (∫ t, density b t * density a (x - t))

private theorem erased_fails : ¬ arena.Law erased := by
  intro hlaw
  have h := hlaw (a := 1) (b := 1) one_pos one_pos 1
  change density 1 1 = ((0 : ℝ) / 1) * density 1 1 +
    (1 - 1 / 1) * (∫ t, density 1 t * density 1 (1 - t)) at h
  have hzero : density 1 1 = 0 := by simpa using h
  have hpositive : 0 < density 1 1 := by
    unfold density
    simp only [one_pos, ite_eq_left, div_one]
    exact exp_pos _
  exact hpositive.ne' hzero

def source : Registration arena (type_of% (@density_scale_mixture)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨density_scale_mixture, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@density_scale_mixture) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.Hankel.CauchyCell.density_scale_mixture.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellScaleMixture.DensityWeight.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.CauchyCellScaleMixture
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg",
        "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end DensityWeight

namespace ProfileWeight
local notation "ν" => (@AddCircle.haarAddCircle phasePeriod positivePhasePeriod)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {a b : ℝ}, 0 < a → a ≤ b →
    profile b ≤ (R.readout () () a / b) * profile a + (1 - a / b) *
      (∫ θ, ‖∫ t, modulatedPhaseSample a (t, θ) ∂exponentialMeasure b‖ ∂ν)

private theorem erased_fails : ¬ arena.Law erased := by
  intro hlaw
  have h := hlaw (a := 1) (b := 1) one_pos le_rfl
  change profile 1 ≤ ((0 : ℝ) / 1) * profile 1 + (1 - 1 / 1) *
    (∫ θ, ‖∫ t, modulatedPhaseSample 1 (t, θ) ∂exponentialMeasure 1‖ ∂ν) at h
  have hnonpos : profile 1 ≤ 0 := by simpa using h
  exact (profile_pos one_pos).not_ge hnonpos

def source : Registration arena (type_of% (@profile_le_scale_average)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨profile_le_scale_average, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@profile_le_scale_average) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.Hankel.CauchyCell.profile_le_scale_average.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellScaleMixture.ProfileWeight.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.CauchyCellScaleMixture
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ProfileWeight

namespace FieldWeight

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ θ : PhaseCircle,
    equalCellCircleField b θ = (R.readout () () a / b) • equalCellCircleField a θ +
      (1 - a / b) • (∫ t, modulatedPhaseSample a (t, θ) ∂exponentialMeasure b)

private theorem erased_fails : ¬ arena.Law erased := by
  intro hlaw
  let θ : PhaseCircle := (0 : ℝ)
  have h := hlaw (a := 1) (b := 1) one_pos one_pos θ
  change equalCellCircleField 1 θ = ((0 : ℝ) / 1) • equalCellCircleField 1 θ +
    (1 - 1 / 1) • (∫ t, modulatedPhaseSample 1 (t, θ) ∂exponentialMeasure 1) at h
  have hzero : equalCellCircleField 1 θ = 0 := by simpa using h
  change equalCellCircleField 1 ((0 : ℝ) : PhaseCircle) = 0 at hzero
  rw [equalCellCircleField_coe] at hzero
  exact equalCellOscillation_ne_zero (b := 1) (φ := 0) one_pos hzero

def source : Registration arena (type_of% (@equalCellCircleField_scale_mixture)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨equalCellCircleField_scale_mixture, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@equalCellCircleField_scale_mixture) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.Hankel.CauchyCell.equalCellCircleField_scale_mixture.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellScaleMixture.FieldWeight.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.CauchyCellScaleMixture
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg",
        "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end FieldWeight

end

end Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellScaleMixture
