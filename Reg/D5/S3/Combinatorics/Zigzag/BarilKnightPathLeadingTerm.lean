import D5.S3.Combinatorics.Zigzag.BarilKnightPathLeadingTerm
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source readout for the mean step count divided by horizontal size. -/

namespace Reg.D5.S3.Combinatorics.Zigzag.BarilKnightPathLeadingTerm

open _root_.D5.S3.Combinatorics.Zigzag.BarilKnightPathLeadingTerm
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit Filter
open scoped Topology

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev signature : Signature :=
  SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => stepExpectation n (fun k => (k : ℝ)) / (n : ℝ))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := Tendsto (fun n : ℕ => R.readout () () n) atTop
    (𝓝 ((1 + Real.sqrt 5) / (2 * Real.sqrt 5)))

private theorem target_pos : 0 < (1 + Real.sqrt 5) / (2 * Real.sqrt 5) := by
  positivity

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have heq := tendsto_nhds_unique
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) h
  exact target_pos.ne' heq.symm

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  have hzero : actual.readout role () 0 = 0 := by simp [actual, realize]
  by_contra! h
  have hall (n : ℕ) : actual.readout role () n = 0 := by
    rw [← hzero]
    exact h () n 0
  have hlim : Tendsto (fun n => actual.readout role () n) atTop
      (𝓝 ((1 + Real.sqrt 5) / (2 * Real.sqrt 5))) := leading_term_limit
  simp only [hall] at hlim
  exact rejected_law hlim

def evidence : Registration arena (type_of% @leading_term_limit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨leading_term_limit, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@leading_term_limit) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Zigzag.BarilKnightPathLeadingTerm.leading_term_limit.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Zigzag.BarilKnightPathLeadingTerm.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Zigzag.BarilKnightPathLeadingTerm
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false
    }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Zigzag.BarilKnightPathLeadingTerm
