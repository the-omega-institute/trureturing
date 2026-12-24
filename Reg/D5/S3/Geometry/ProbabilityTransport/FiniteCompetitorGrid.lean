import D5.S3.Geometry.ProbabilityTransport.FiniteCompetitorGrid
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum

/-! Comparing only the wrong threshold can miss an interior minimum. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.FiniteCompetitorGrid

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set
open CostTransport.ReciprocalMomentCorrection (correction)
open _root_.CostTransport.FiniteCompetitorGrid

noncomputable section

private def carrier : Measure ℝ := Measure.dirac 2 + Measure.dirac 3
private def profile (w : ℝ) : ℝ := if w = 2 then 4 else -3

private theorem profile_measurable : Measurable profile := by
  exact measurable_const.piecewise (measurableSet_singleton _) measurable_const

private theorem profile_integrable : Integrable profile carrier := by
  apply Integrable.add_measure
  · exact integrable_dirac enorm_lt_top
  · exact integrable_dirac enorm_lt_top

private theorem carrier_pos : ∀ᵐ w ∂carrier, 0 < w := by
  norm_num [carrier, ae_add_measure_iff, ae_dirac_eq]

private theorem carrier_support : ∀ᵐ w ∂carrier, w ∈ ({2,3} : Finset ℝ) := by
  simp [carrier, ae_add_measure_iff, ae_dirac_eq]

private theorem evaluate (t : ℝ) :
    correction carrier profile t = 4*max (1-t/2) 0 - 3*max (1-t/3) 0 := by
  unfold correction carrier
  rw [integral_add_measure]
  · rw [integral_dirac, integral_dirac]
    norm_num [profile]
    ring
  · exact integrable_dirac enorm_lt_top
  · exact integrable_dirac enorm_lt_top

private theorem sample_not_min :
    ¬ IsMinOn (correction carrier profile) (Icc 1 3) 1 := by
  intro h
  have hm := h (show (2:ℝ) ∈ Icc 1 3 by norm_num [mem_Icc])
  change correction carrier profile 1 ≤ correction carrier profile 2 at hm
  norm_num [evaluate] at hm

private abbrev ThresholdSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization ThresholdSignature :=
  realize ThresholdSignature (fun _ _ t => t) (fun a => nomatch a)

private def rejected : Realization ThresholdSignature :=
  realize ThresholdSignature (fun _ _ _ => 1) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := ThresholdSignature
  Law O := ∀ (Q : Measure ℝ) (h : ℝ → ℝ) (_hh : Integrable h Q)
      (_hPos : ∀ᵐ w ∂Q, 0 < w) (S : Finset ℝ) (_hS : ∀ᵐ w ∂Q, w ∈ S)
      {l q r : ℝ} (_hl : 0 ≤ l) (_hq : q ∈ Icc l r),
      IsMinOn (correction Q h) (Icc l r) q ↔
        ∀ t ∈ insert l (insert r (S.filter fun w => w ∈ Ioo l r)),
          correction Q h q ≤ correction Q h (O.readout () () t)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := law carrier profile profile_integrable carrier_pos {2,3} carrier_support
    (l := 1) (q := 1) (r := 3) (by norm_num) (by norm_num [mem_Icc])
  apply sample_not_min (h.mpr ?_)
  intro t _
  exact le_rfl

def family : Registration arena (type_of% @isMinOn_iff_finite_carrier_knots) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isMinOn_iff_finite_carrier_knots, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isMinOn_iff_finite_carrier_knots) (Realization ThresholdSignature) Unit Unit where
  unitName := `CostTransport.FiniteCompetitorGrid.isMinOn_iff_finite_carrier_knots.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.FiniteCompetitorGrid.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ThresholdSignature (fun _ _ t => t) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.FiniteCompetitorGrid
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "body", "body", "arg", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.FiniteCompetitorGrid
