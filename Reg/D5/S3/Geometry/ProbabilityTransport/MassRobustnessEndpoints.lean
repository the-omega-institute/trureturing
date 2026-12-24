import D5.S3.Geometry.ProbabilityTransport.MassRobustnessEndpoints
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum

/-! The pairwise inequalities detect changes in the allowed fitting tolerance. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.MassRobustnessEndpoints

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set
open _root_.CostTransport.MassRobustnessEndpoints

noncomputable section

private theorem two_atoms (pivot : ℝ)
    (h : ∀ᵐ w ∂(Measure.dirac (1 : ℝ) + Measure.dirac 3),
      |max (w-1) 0 - max (w-2) 0 - pivot*w| ≤ 0) : False := by
  rw [ae_add_measure_iff] at h
  obtain ⟨h1, h3⟩ := h
  rw [ae_dirac_eq] at h1 h3
  simp only [Filter.eventually_pure] at h1 h3
  norm_num at h1 h3
  linarith

private theorem test_lower :
    ∀ᵐ w ∂(Measure.dirac (1 : ℝ) + Measure.dirac 3), w ∈ Icc 1 3 := by
  simp [ae_add_measure_iff, ae_dirac_eq]

private theorem test_fit :
    ∀ᵐ w ∂(Measure.dirac (1 : ℝ) + Measure.dirac 3),
      |max (w-1) 0 - max (w-2) 0 - 0*w| ≤ 1 := by
  norm_num [ae_add_measure_iff, ae_dirac_eq]

private abbrev RadiusSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization RadiusSignature :=
  realize RadiusSignature (fun _ _ d => d) (fun a => nomatch a)

private def rejected : Realization RadiusSignature :=
  realize RadiusSignature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := RadiusSignature
  Law O := ∀ (Q : Measure ℝ) {c s : ℝ} (_hc : 0 < c)
      (_hQ : ∀ᵐ w ∂Q, w ∈ Icc c s) (q t : ℝ),
      let F (w : ℝ) := max (w-q) 0 - max (w-t) 0
      ∃ E : Finset ℝ, E.card ≤ 6 ∧ (↑E : Set ℝ) ⊆ Q.support ∧
        ∀ d : ℝ, (∃ pivot : ℝ, ∀ᵐ w ∂Q, |F w-pivot*w| ≤ d) ↔
          ∀ x ∈ E, ∀ y ∈ E, |y * F x - x * F y| ≤ O.readout () () d * (x+y)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let Q : Measure ℝ := Measure.dirac 1 + Measure.dirac 3
  obtain ⟨E, _card, _support, h⟩ := law Q zero_lt_one test_lower 1 2
  have atOne := (h 1).mp ⟨0, test_fit⟩
  have atZero : ∀ x ∈ E, ∀ y ∈ E,
      |y * (max (x-1) 0 - max (x-2) 0) - x * (max (y-1) 0 - max (y-2) 0)| ≤
        rejected.readout () () 0 * (x+y) := atOne
  obtain ⟨pivot, hpivot⟩ := (h 0).mpr atZero
  exact two_atoms pivot hpivot

def family : Registration arena (type_of% @ae_hinge_fit_iff_endpoint_pairs) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ae_hinge_fit_iff_endpoint_pairs, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ae_hinge_fit_iff_endpoint_pairs) (Realization RadiusSignature) Unit Unit where
  unitName := `CostTransport.MassRobustnessEndpoints.ae_hinge_fit_iff_endpoint_pairs.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.MassRobustnessEndpoints.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize RadiusSignature (fun _ _ d => d) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.MassRobustnessEndpoints
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "body", "arg", "body", "body", "body", "body",
        "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.MassRobustnessEndpoints
