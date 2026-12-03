import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Graph.CayleyGraphs.DoubleStarArithmetic

/-! Source registration for the upper minimum in the double-star equality. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.DoubleStarArithmetic

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.CayleyGraphs.DoubleStarArithmetic
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ a b => upperMin a b) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ a b : ℕ, 0 < a → 0 < b → lowerMin a b = R.readout () a b

private theorem lower_at_one_one : lowerMin 1 1 = 5 := by
  obtain ⟨h, hh, hlt, heq⟩ := Nat.sInf_mem
    (s := {n | ∃ h, 1 ≤ h ∧ h < 1 + 1 ∧ n = lowerTerm 1 1 h})
    ⟨lowerTerm 1 1 1, 1, by decide, by decide, rfl⟩
  have : h = 1 := by omega
  subst h
  exact heq.trans (by decide)

private theorem lower_at_one_two : lowerMin 1 2 = 8 := by
  let values : Set ℕ := {n | ∃ h, 1 ≤ h ∧ h < 1 + 2 ∧ n = lowerTerm 1 2 h}
  obtain ⟨h, hh, hlt, heq⟩ := Nat.sInf_mem (s := values)
    ⟨lowerTerm 1 2 1, 1, by decide, by decide, rfl⟩
  have hle : lowerMin 1 2 ≤ 8 :=
    Nat.sInf_le (s := values) ⟨1, by decide, by decide, by decide⟩
  have hcases : h = 1 ∨ h = 2 := by omega
  rcases hcases with rfl | rfl
  · exact heq.trans (by decide)
  · have hten : lowerMin 1 2 = 10 := heq.trans (by decide)
    omega

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h : lowerMin 1 1 = 0 := law 1 1 (by decide) (by decide)
  rw [lower_at_one_one] at h
  contradiction

def sourceRegistration : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨1, 1, 2, ?_⟩
    change upperMin 1 1 ≠ upperMin 1 2
    rw [← result 1 1 (by decide) (by decide), ← result 1 2 (by decide) (by decide),
      lower_at_one_one, lower_at_one_two]
    decide

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.DoubleStarArithmetic.unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.DoubleStarArithmetic.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ a b => upperMin a b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CayleyGraphs.DoubleStarArithmetic
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.DoubleStarArithmetic
