import D5.S3.Geometry.ProbabilityTransport.JointCappedSlope
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The finite cutoff cost detects the budget through a feasible three-site pairing. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedSlope

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.CostTransport.JointCappedCutoff
open _root_.CostTransport.JointCappedSlope
open LeanInformationAudit
open Finset
open scoped BigOperators

noncomputable section

private abbrev BudgetSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization BudgetSignature :=
  realize BudgetSignature (fun _ _ rho => rho) (fun a => nomatch a)

private def rejected : Realization BudgetSignature :=
  realize BudgetSignature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := BudgetSignature
  Law O := ∀ {n : ℕ} (t F h : Fin (n + 1) → ℝ) (rho : ℝ)
    (_ : ∀ i, 0 ≤ h i) (_ : 0 ≤ rho),
    ∃ value : ℝ,
      IsGreatest {p : ℝ | ∃ u : Fin (n + 1) → ℝ, (∑ i, u i) = 0 ∧
        (∑ i, t i * u i) = 0 ∧ (∀ i, 0 ≤ h i + u i) ∧
        (∑ i, |u i|) ≤ rho ∧ (∑ i, F i * u i) = p} value ∧
      IsLeast {v : ℝ | ∃ b : ℝ, ∃ k : Fin (n + 1),
        (b = 0 ∨ ∃ i j, t i ≠ t j ∧ b = (F i - F j) / (t i - t j)) ∧
        v = cost h (deficit t F b) (O.readout () () rho / 2) (deficit t F b k)} value

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let t : Fin 3 → ℝ := ![0, 1, 2]
  let F : Fin 3 → ℝ := ![-1, 1, -1]
  let h : Fin 3 → ℝ := ![1, 0, 1]
  let u : Fin 3 → ℝ := ![-1, 2, -1]
  have hh (i : Fin 3) : 0 ≤ h i := by fin_cases i <;> norm_num [h]
  obtain ⟨v, hp, hd⟩ := law (n := 2) t F h 4 hh (by norm_num)
  have hU : (∑ i : Fin 3, u i) = 0 ∧ (∑ i : Fin 3, t i * u i) = 0 ∧
      (∀ i : Fin 3, 0 ≤ h i + u i) ∧ (∑ i : Fin 3, |u i|) ≤ 4 ∧
      (∑ i : Fin 3, F i * u i) = 4 := by
    norm_num [Fin.sum_univ_three, u, t, F]
    intro i
    fin_cases i <;> norm_num [h]
  have hv : (4 : ℝ) ≤ v := hp.2 ⟨u, hU⟩
  have hm : topResidual t F 0 = 1 := by
    classical
    unfold topResidual
    apply le_antisymm
    · apply max'_le
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      fin_cases i <;> norm_num [F]
    · have himage : (1 : ℝ) ∈ univ.image (fun i : Fin 3 => F i - 0 * t i) := by
        exact mem_image.mpr ⟨1, mem_univ _, by norm_num [F]⟩
      exact le_max' _ _ himage
  have hv0 : v ≤ 0 := by
    apply hd.2
    refine ⟨0, 0, Or.inl rfl, ?_⟩
    change (0 : ℝ) = cost h (deficit t F 0) (0 / 2) (deficit t F 0 0)
    norm_num [cost, deficit, hm, Fin.sum_univ_three, F, h]
  linarith

def family : Registration arena (type_of% @exists_primal_finite_slope_cutoff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_primal_finite_slope_cutoff, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_primal_finite_slope_cutoff) (Realization BudgetSignature) Unit Unit where
  unitName := `CostTransport.JointCappedSlope.exists_primal_finite_slope_cutoff.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedSlope.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize BudgetSignature (fun _ _ budget => budget) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedSlope
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "arg", "fn", "arg", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedSlope
