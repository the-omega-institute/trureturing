import D5.S3.Geometry.ProbabilityTransport.JointCappedDual
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum

/-! The affine certificate and a feasible pairing detect a change in the dual budget. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedDual

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.CostTransport.JointCappedDual
open LeanInformationAudit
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
  Law O := ∀ {n : ℕ} (t F h : Fin n → ℝ) (rho : ℝ) (_ : ∀ i, 0 ≤ h i) (_ : 0 ≤ rho),
    ∃ value : ℝ,
      IsGreatest {p : ℝ | ∃ u : Fin n → ℝ, (∑ i, u i) = 0 ∧ (∑ i, t i * u i) = 0 ∧
        (∀ i, 0 ≤ h i + u i) ∧ (∑ i, |u i|) ≤ rho ∧ (∑ i, F i * u i) = p} value ∧
      IsLeast {d : ℝ | ∃ a b budget : ℝ, 0 ≤ budget ∧
        (∀ i, F i - a - b * t i ≤ budget) ∧
        d = budget * O.readout () () rho + ∑ i, h i * max 0 (-(F i - a - b * t i) - budget)}
        value

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let t : Fin 3 → ℝ := ![0, 1, 2]
  let F : Fin 3 → ℝ := ![-1, 1, -1]
  let h : Fin 3 → ℝ := ![1, 0, 1]
  let u : Fin 3 → ℝ := ![-1, 2, -1]
  have hh (i : Fin 3) : 0 ≤ h i := by fin_cases i <;> norm_num [h]
  obtain ⟨v, hp, hd⟩ := law t F h 4 hh (by norm_num)
  have hv : (4 : ℝ) ≤ v := by
    apply hp.2
    refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num [Fin.sum_univ_three, u]
    · norm_num [Fin.sum_univ_three, t, u]
    · intro i
      fin_cases i <;> norm_num [h, u]
    · norm_num [Fin.sum_univ_three, u]
    · norm_num [Fin.sum_univ_three, F, u]
  have hv0 : v ≤ 0 := by
    apply hd.2
    refine ⟨0, 0, 1, zero_le_one, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [F]
    · change (0 : ℝ) = 1 * 0 + ∑ i, h i * max 0 (-(F i - 0 - 0 * t i) - 1)
      norm_num [Fin.sum_univ_three, h, F]
  linarith

def family : Registration arena (type_of% @exists_primal_affine_dual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_primal_affine_dual, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_primal_affine_dual) (Realization BudgetSignature) Unit Unit where
  unitName := `CostTransport.JointCappedDual.exists_primal_affine_dual.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedDual.family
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
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedDual
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "fn", "arg", "arg", "body",
        "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedDual
