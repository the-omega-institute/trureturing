import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.BanachFiniteHeightStrictSubFour
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The universal Banach reconstruction coefficient depends on the allowed height. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.BanachFiniteHeightStrictSubFour

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph
open Reg.Support.SingleDependentReadout (signature sensitivity)

noncomputable section

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization sig :=
  realize sig (fun _ _ h => banachFiniteHeightCoefficient h) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 5) (fun e => nomatch e)

private abbrev law (R : Realization sig) : Prop :=
  ∀ h : ℕ, R.readout () () h ≤
    4 - max (1 / (4 * (3 / 2 : ℝ) ^ h - 3))
      (1 / (6 * (3 : ℝ) ^ ((h : ℝ) / 3) - 5))

private abbrev arena : Arena := ⟨sig, law⟩

private theorem rejected_law : ¬ law rejected := by
  intro h
  have hz := h 0
  norm_num [rejected, realize, Real.rpow_zero] at hz

private theorem depends_on_height : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), 0, 36, ?_⟩
  change banachFiniteHeightCoefficient 0 ≠ banachFiniteHeightCoefficient 36
  have h0 : banachFiniteHeightCoefficient 0 ≤ 3 := by
    have h := banach_finite_height_coefficient_le 0
    norm_num [Real.rpow_zero] at h
    exact h
  have h36 := weighted_periodic_band_ratio_le_banach_coefficient
    (w := 6) (q := 5) (h := 36) (by decide) (by decide) (by decide)
  norm_num [FiniteHeightBanach.weightedPeriodicBandRatio] at h36
  linarith

def coefficientFamily : Registration arena (type_of% (@banach_finite_height_coefficient_le)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨banach_finite_height_coefficient_le, rejected, rejected_law⟩
  sensitivity := sensitivity law actual rejected rejected_law
  dependence := depends_on_height

def coefficientRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@banach_finite_height_coefficient_le) (Realization sig) Type Unit where
  unitName := `SimpleGraph.banach_finite_height_coefficient_le.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.BanachFiniteHeightStrictSubFour.coefficientFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨coefficientFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ h => banachFiniteHeightCoefficient h) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.BanachFiniteHeightStrictSubFour
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.BanachFiniteHeightStrictSubFour
