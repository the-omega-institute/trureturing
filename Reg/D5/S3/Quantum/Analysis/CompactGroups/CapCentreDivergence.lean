import D5.S3.Quantum.Analysis.CompactGroups.CapCentreDivergence
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Analysis.Real.Pi.Bounds
import Reg.Support.SingleDependentReadout

/-! Observations of the angular radius of the cap in the partial sums at the centre and at the
antipode. -/

namespace Reg.D5.S3.Quantum.Analysis.CompactGroups.CapCentreDivergence

open _root_.D5.S3.Quantum.Analysis.CompactGroups.CapCentreDivergence
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Real Finset Filter Topology
open LeanInformationAudit

noncomputable section

private abbrev radiusSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℝ) (fun _ => ℝ)

private def radiusActual : Realization radiusSignature :=
  realize radiusSignature (fun _ _ a => a) (fun e => nomatch e)

private def radiusZero : Realization radiusSignature :=
  realize radiusSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def radiusPi : Realization radiusSignature :=
  realize radiusSignature (fun _ _ _ => π) (fun e => nomatch e)

private theorem radius_depends : ObservationalDependence radiusSignature radiusActual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℝ) ≠ 1
  exact zero_ne_one

private theorem centreSum_zero (N : ℕ) : centreSum 0 N = 0 := by
  simp [centreSum, capCoeff]

private abbrev asymptoticArena : Arena where
  signature := radiusSignature
  Law R := ∀ {a : ℝ} (_ : 0 < a) (_ : a ≤ π) (N : ℕ),
    |centreSum (R.readout () () a) N - (1 - (2 / π) * cos (a / 2) * sin ((N + 3 / 2) * a))| ≤
      (2 + 2 / sin (a / 2)) / (π * (N + 1))

private theorem asymptotic_rejected : ¬ asymptoticArena.Law radiusZero := by
  intro law
  have h := law pi_pos le_rfl 1
  change |centreSum 0 1 - _| ≤ _ at h
  rw [centreSum_zero, cos_pi_div_two, sin_pi_div_two, mul_zero, zero_mul, sub_zero, zero_sub,
    abs_neg, abs_one, le_div_iff₀ (by positivity)] at h
  norm_num at h
  linarith [pi_gt_three]

def asymptoticFamily : Registration asymptoticArena (type_of% @centreSum_asymptotic) where
  actual := radiusActual
  bridge := Iff.rfl
  variation := ⟨@centreSum_asymptotic, radiusZero, asymptotic_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ asymptotic_rejected
  dependence := radius_depends

def asymptoticRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@centreSum_asymptotic) (Realization radiusSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.CompactGroups.CapCentreDivergence.centreSum_asymptotic.__information_unit
  realizationName := ``asymptoticFamily
  realizationSource := none
  generated := false
  arena := .source ⟨asymptoticArena⟩
  objectArena := .source ⟨asymptoticArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source asymptoticArena ⟨asymptoticFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize radiusSignature (fun _ _ a => a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.CompactGroups.CapCentreDivergence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "fn",
        "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev divergenceArena : Arena where
  signature := radiusSignature
  Law R := ∀ {a : ℝ} (_ : 0 < a) (_ : a < π),
    ¬ ∃ L, Tendsto (centreSum (R.readout () () a)) atTop (𝓝 L)

private theorem divergence_rejected : ¬ divergenceArena.Law radiusZero := by
  intro law
  refine law one_pos (by linarith [pi_gt_three]) ⟨0, ?_⟩
  change Tendsto (centreSum 0) atTop (𝓝 0)
  exact tendsto_const_nhds.congr fun N => (centreSum_zero N).symm

def divergenceFamily : Registration divergenceArena (type_of% @centreSum_not_tendsto) where
  actual := radiusActual
  bridge := Iff.rfl
  variation := ⟨@centreSum_not_tendsto, radiusZero, divergence_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ divergence_rejected
  dependence := radius_depends

def divergenceRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@centreSum_not_tendsto) (Realization radiusSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.CompactGroups.CapCentreDivergence.centreSum_not_tendsto.__information_unit
  realizationName := ``divergenceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨divergenceArena⟩
  objectArena := .source ⟨divergenceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source divergenceArena ⟨divergenceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize radiusSignature (fun _ _ a => a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.CompactGroups.CapCentreDivergence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body", "fn", "fn",
        "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev antipodeArena : Arena where
  signature := radiusSignature
  Law R := ∀ (a : ℝ) (N : ℕ),
    ∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * (n + 1) * capCoeff a n =
      1 - centreSum (π - R.readout () () a) N

private theorem antipode_rejected : ¬ antipodeArena.Law radiusPi := by
  intro law
  have h := law 0 0
  change _ = 1 - centreSum (π - π) 0 at h
  rw [sub_self, centreSum_zero] at h
  simp [capCoeff] at h

def antipodeFamily : Registration antipodeArena (type_of% @antipodeSum_eq) where
  actual := radiusActual
  bridge := Iff.rfl
  variation := ⟨@antipodeSum_eq, radiusPi, antipode_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ antipode_rejected
  dependence := radius_depends

def antipodeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@antipodeSum_eq) (Realization radiusSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.CompactGroups.CapCentreDivergence.antipodeSum_eq.__information_unit
  realizationName := ``antipodeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨antipodeArena⟩
  objectArena := .source ⟨antipodeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source antipodeArena ⟨antipodeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize radiusSignature (fun _ _ a => a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.CompactGroups.CapCentreDivergence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Analysis.CompactGroups.CapCentreDivergence
