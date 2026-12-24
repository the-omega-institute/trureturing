import D5.S3.Geometry.ProbabilityTransport.JointCappedCutoff
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The global cutoff cost detects the budget through a feasible three-site pairing. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedCutoff

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.CostTransport.JointCappedCutoff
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
    (∀ b τ : ℝ, 0 ≤ τ →
      (IsLeast {x : ℝ | ∃ a lambda : ℝ, 0 ≤ lambda ∧
        (∀ i, F i - a - b * t i ≤ lambda) ∧
        x = lambda * rho + ∑ i, h i * max 0 (-(F i - a - b * t i) - lambda)}
          (cost h (deficit t F b) (rho / 2) τ) ↔
        above h (deficit t F b) τ ≤ rho / 2 ∧
          (τ = 0 ∨ rho / 2 ≤ atLeast h (deficit t F b) τ))) ∧
    (∀ b : ℝ, ∃ τ : ℝ, 0 ≤ τ ∧
      above h (deficit t F b) τ ≤ rho / 2 ∧
      (τ = 0 ∨ rho / 2 ≤ atLeast h (deficit t F b) τ) ∧
      IsLeast {x : ℝ | ∃ a lambda : ℝ, 0 ≤ lambda ∧
        (∀ i, F i - a - b * t i ≤ lambda) ∧
        x = lambda * rho + ∑ i, h i * max 0 (-(F i - a - b * t i) - lambda)}
          (cost h (deficit t F b) (rho / 2) τ)) ∧
    ∃ value : ℝ,
      IsGreatest {p : ℝ | ∃ u : Fin (n + 1) → ℝ, (∑ i, u i) = 0 ∧
        (∑ i, t i * u i) = 0 ∧ (∀ i, 0 ≤ h i + u i) ∧
        (∑ i, |u i|) ≤ rho ∧ (∑ i, F i * u i) = p} value ∧
      IsLeast {x : ℝ | ∃ b τ : ℝ, 0 ≤ τ ∧
        above h (deficit t F b) τ ≤ rho / 2 ∧
        (τ = 0 ∨ rho / 2 ≤ atLeast h (deficit t F b) τ) ∧
        x = cost h (deficit t F b) (O.readout () () rho / 2) τ} value

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let t : Fin 3 → ℝ := ![0, 1, 2]
  let F : Fin 3 → ℝ := ![-1, 1, -1]
  let h : Fin 3 → ℝ := ![1, 0, 1]
  let u : Fin 3 → ℝ := ![-1, 2, -1]
  have hh (i : Fin 3) : 0 ≤ h i := by fin_cases i <;> norm_num [h]
  obtain ⟨v, hp, hd⟩ := (law (n := 2) t F h 4 hh (by norm_num)).2.2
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
  have hAbove : above h (deficit t F 0) 2 ≤ 4 / 2 := by
    norm_num [above, deficit, hm, Fin.sum_univ_three, F, h]
  have hAtLeast : 4 / 2 ≤ atLeast h (deficit t F 0) 2 := by
    norm_num [atLeast, deficit, hm, Fin.sum_univ_three, F, h]
  have hv0 : v ≤ 0 := by
    apply hd.2
    refine ⟨0, 2, by norm_num, hAbove, Or.inr hAtLeast, ?_⟩
    change (0 : ℝ) = cost h (deficit t F 0) (0 / 2) 2
    norm_num [cost, deficit, hm, Fin.sum_univ_three, F, h]
  linarith

def family : Registration arena (type_of% @exists_primal_cutoff_dual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_primal_cutoff_dual, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_primal_cutoff_dual) (Realization BudgetSignature) Unit Unit where
  unitName := `CostTransport.JointCappedCutoff.exists_primal_cutoff_dual.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedCutoff.family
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
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedCutoff
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "body", "arg", "fn", "arg", "arg", "body",
        "arg", "body", "arg", "body", "arg", "arg", "arg", "arg",
        "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedCutoff
