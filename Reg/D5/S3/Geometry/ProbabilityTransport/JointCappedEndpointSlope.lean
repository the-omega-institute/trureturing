import D5.S3.Geometry.ProbabilityTransport.JointCappedEndpointSlope
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum

/-! The positive defect witness detects an intervention on the common mass budget. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedEndpointSlope

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.CostTransport.JointCappedEndpointSlope
open _root_.CostTransport.JointCappedCompactDual
open LeanInformationAudit
open Set MeasureTheory
open scoped ENNReal NNReal

noncomputable section

private abbrev BudgetSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization BudgetSignature :=
  realize BudgetSignature (fun _ _ bound => bound) (fun a => nomatch a)

private def rejected : Realization BudgetSignature :=
  realize BudgetSignature (fun _ _ _ => -2) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := BudgetSignature
  Law O := ∀ {K : Set ℝ} (_ : IsCompact K)
    {C : FiniteMeasure ℝ} (_ : ∀ᵐ t ∂(C : Measure ℝ), t ∈ K)
    {rho a z : ℝ} (_ : a ∈ K) (_ : z ∈ K)
    (_ : IsMinOn id K a) (_ : IsMaxOn id K z)
    (F : ℝ → ℝ) (_ : ContinuousOn F K),
    (0 < rho →
      ((∃ p n : FiniteMeasure ℝ, Feasible K C (O.readout () () rho) p n ∧ 0 < momentDefect p n) ↔
        0 < (C : Measure ℝ) (Iio z)) ∧
      ((∃ p n : FiniteMeasure ℝ, Feasible K C rho p n ∧ momentDefect p n < 0) ↔
        0 < (C : Measure ℝ) (Ioi a))) ∧
    ((C = 0 ∨ rho = 0 ∨ K.Subsingleton) → ∀ p n : FiniteMeasure ℝ,
      Feasible K C rho p n → momentDefect p n = 0 ∧ readoutDifference F p n = 0) ∧
    (∀ e : ℝ, ((e = a ∧ (C : Measure ℝ) (Ioi a) = 0) ∨
          (e = z ∧ (C : Measure ℝ) (Iio z) = 0)) →
      0 < rho → 0 < (C : Measure ℝ) univ →
      IsGreatest {y | ∃ p n : FiniteMeasure ℝ, Feasible K C rho p n ∧
        momentDefect p n = 0 ∧ readoutDifference F p n = y} 0 ∧
      ∀ b : ℝ,
        (∀ p n : FiniteMeasure ℝ, Feasible K C rho p n →
          readoutDifference F p n - b * momentDefect p n ≤ 0) ↔
        ∀ t ∈ K, (e < t → (F t - F e) / (t - e) ≤ b) ∧
          (t < e → b ≤ (F t - F e) / (t - e)))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let C : FiniteMeasure ℝ := ⟨Measure.dirac (0 : ℝ), inferInstance⟩
  have supp : ∀ᵐ t ∂(C : Measure ℝ), t ∈ Icc (0 : ℝ) 1 := by
    simp [C, ae_dirac_eq]
  have minA : IsMinOn id (Icc (0 : ℝ) 1) 0 := fun _ ht => ht.1
  have maxZ : IsMaxOn id (Icc (0 : ℝ) 1) 1 := fun _ ht => ht.2
  have sign := (law (K := Icc (0 : ℝ) 1) isCompact_Icc (C := C) supp
    (rho := 2) (a := 0) (z := 1) (by norm_num) (by norm_num)
    minA maxZ (fun _ => 0) continuousOn_const).1 (by norm_num)
  have tail_pos : 0 < (C : Measure ℝ) (Iio (1 : ℝ)) := by
    change 0 < Measure.dirac (0 : ℝ) (Iio 1)
    rw [Measure.dirac_apply_of_mem (by norm_num : (0 : ℝ) ∈ Iio 1)]
    exact zero_lt_one
  obtain ⟨p, _, hFeasible, _⟩ := sign.1.mpr tail_pos
  have hBudget := hFeasible.2.2.2
  change (p.mass : ℝ) ≤ (-2 : ℝ) / 2 at hBudget
  exact (not_le_of_gt (by norm_num : (-2 : ℝ) / 2 < 0))
    (p.mass.coe_nonneg.trans hBudget)

def family : Registration arena (type_of% @classify_compact_slope_attainment) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@classify_compact_slope_attainment, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@classify_compact_slope_attainment) (Realization BudgetSignature) Unit Unit where
  unitName := `CostTransport.JointCappedEndpointSlope.classify_compact_slope_attainment.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedEndpointSlope.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize BudgetSignature (fun _ _ bound => bound) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedEndpointSlope
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
  "body", "fn", "arg", "fn", "arg", "arg", "body", "arg", "body", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedEndpointSlope
