import D5.S3.Quantum.Analysis.NullConeGravity.PressureResonanceGrowth
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.PressureResonanceGrowth
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.PressureResonanceGrowth

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ → ℝ → ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ z => dispersion z) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let f : ℂ → ℝ → ℝ → ℂ := R.readout () ()
    ∀ p κ : ℝ, 0 ≤ p → 0 < κ →
      ∃ t : ℝ, 0 < t ∧ p < t^2 ∧ t^3 - p*t = κ ∧
        (∀ z : ℂ, f z p κ = 0 → z.re ≤ growth p t) ∧
        (∃ z : ℂ, f z p κ = 0 ∧ z.re = growth p t) ∧
        (0 < growth p t ↔ 4*p^3 < 27*κ^2)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  obtain ⟨t, _, _, _, bounds, _, _⟩ := h 0 1 le_rfl (by norm_num)
  have hbad := bounds (↑(growth 0 t + 1 : ℝ)) rfl
  change growth 0 t + 1 ≤ growth 0 t at hbad
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have hs : dispersion 0 (0 : ℝ) 1 = dispersion 1 (0 : ℝ) 1 :=
    congrFun (congrFun h 0) 1
  have hr := congrArg Complex.re hs
  norm_num [dispersion, Complex.mul_re] at hr

def source : Registration arena (type_of% @growth_max) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@growth_max, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@growth_max) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.NullConeGravity.PressureResonanceGrowth.growth_max.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.PressureResonanceGrowth.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => dispersion z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.PressureResonanceGrowth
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

end

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.PressureResonanceGrowth
