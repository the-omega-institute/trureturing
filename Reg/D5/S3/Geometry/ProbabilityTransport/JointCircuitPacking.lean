import D5.S3.Geometry.ProbabilityTransport.JointCircuitPacking
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The packing budget is detected by a three-site transfer with positive payoff. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.JointCircuitPacking

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.CostTransport.JointCircuitPacking
open LeanInformationAudit
open scoped BigOperators

noncomputable section

private abbrev BudgetSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization BudgetSignature :=
  realize BudgetSignature (fun _ _ budget => budget) (fun a => nomatch a)

private def rejected : Realization BudgetSignature :=
  realize BudgetSignature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := BudgetSignature
  Law O := ∀ {n : ℕ} {t : Fin n → ℝ}, StrictMono t →
    ∀ (h F : Fin n → ℝ), (∀ r, 0 ≤ h r) → ∀ rho y : ℝ,
      (∃ u : Fin n → ℝ, (∑ r, u r) = 0 ∧ (∑ r, t r * u r) = 0 ∧
        (∀ r, 0 ≤ h r + u r) ∧ (∑ r, |u r|) ≤ rho ∧ (∑ r, F r * u r) = y) ↔
      (∃ lam : OrientedTriple n → ℝ, (∀ a, 0 ≤ lam a) ∧
        2 * (∑ a, lam a) ≤ O.readout () () rho ∧
        (∀ r, (∑ a, lam a * max 0 (-transfer t a r)) ≤ h r) ∧
        (∑ a, lam a * ∑ r, F r * transfer t a r) = y)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let t (r : Fin 3) : ℝ := r.val
  let h : Fin 3 → ℝ := ![1, 0, 1]
  let F : Fin 3 → ℝ := ![-1, 1, -1]
  let u : Fin 3 → ℝ := ![-1, 2, -1]
  have ht : StrictMono t := by
    intro i j hij
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast (show i.val < j.val from hij)
  have hh (r : Fin 3) : 0 ≤ h r := by fin_cases r <;> norm_num [h]
  have hx : (∑ r, u r) = 0 ∧ (∑ r, t r * u r) = 0 ∧
      (∀ r, 0 ≤ h r + u r) ∧ (∑ r, |u r|) ≤ 4 ∧ (∑ r, F r * u r) = 4 := by
    norm_num [Fin.sum_univ_three, h, F, u, t]
    intro r
    fin_cases r <;> norm_num
  obtain ⟨lam, hnonneg, htotal, _, hpay⟩ := (law ht h F hh 4 4).mp ⟨u, hx⟩
  change 2 * (∑ a, lam a) ≤ 0 at htotal
  have hzero (a : OrientedTriple 3) : lam a = 0 := by
    have hle : lam a ≤ ∑ b, lam b :=
      Finset.single_le_sum (fun b _ => hnonneg b) (Finset.mem_univ a)
    exact le_antisymm (by linarith) (hnonneg a)
  simp [hzero] at hpay

def family : Registration arena (type_of% @attainable_iff_oriented_triples) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@attainable_iff_oriented_triples, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@attainable_iff_oriented_triples) (Realization BudgetSignature) Unit Unit where
  unitName := `CostTransport.JointCircuitPacking.attainable_iff_oriented_triples.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointCircuitPacking.family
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
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCircuitPacking
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.JointCircuitPacking
