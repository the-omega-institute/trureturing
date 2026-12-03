import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S1.Recurrence.MetaFibonacci.IsgurCeilingRecurrence

/-! The readout is the left side of the tail substitution identity. -/

set_option autoImplicit false

namespace Reg.D5.S1.Recurrence.MetaFibonacci.IsgurCeilingRecurrence

open LeanInformationAudit
open _root_.D5.S1.Recurrence.MetaFibonacci.IsgurCeilingRecurrence
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped BigOperators

private abbrev signature : Signature where
  Params := ℕ
  State _ := ℤ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ q n => ceilDiv q n) (fun anchor => nomatch anchor)

/-- Replace the left side by the right side for the array of zero lags and shifts. -/
private def replaced : Realization signature :=
  realize signature
    (fun _ q n => ∑ _ : Fin q, ceilDiv q (n - ∑ _ : Fin (q - 1), ceilDiv q n))
    (fun anchor => nomatch anchor)

private abbrev arena : Arena where
  signature := signature
  Law f := ∀ {q : ℕ}, 2 ≤ q → ∀ (s : Fin q → ℤ) (a : Fin q → Fin (q - 1) → ℤ),
    (∃ N : ℤ, ∀ n : ℤ, N ≤ n →
      f.readout () q n = ∑ i : Fin q, ceilDiv q
        (n - s i - ∑ j : Fin (q - 1), ceilDiv q (n - a i j))) →
    (∀ r : ℤ, 0 ≤ r → r < q →
      (Finset.univ.filter (fun p : Fin q × Fin (q - 1) =>
        a p.1 p.2 % (q : ℤ) = r)).card = if r = 0 then 0 else q) ∧
    (∀ i j, ¬ (q : ℤ) ∣ a i j) ∧
    (q : ℤ) * (∑ i : Fin q, s i) = ∑ i : Fin q, ∑ j : Fin (q - 1), a i j

private theorem replaced_fails : ¬ arena.Law replaced := by
  intro law
  have result := law (q := 2) (by decide) (fun _ => 0) (fun _ _ => 0) (by
    refine ⟨0, fun n _ => ?_⟩
    simp only [sub_zero]
    rfl)
  exact result.2.1 0 0 (dvd_zero _)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨2, 0, 1, ?_⟩
  change ceilDiv 2 0 ≠ ceilDiv 2 1
  decide

def evidence : Registration arena (type_of% @conjecture_3_2) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@conjecture_3_2, replaced, replaced_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨replaced, ?_, rfl, replaced_fails⟩
      intro other hne
      exact (hne (Subsingleton.elim other role)).elim
    · intro anchor
      exact nomatch anchor
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    @conjecture_3_2 (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.Recurrence.MetaFibonacci.IsgurCeilingRecurrence.conjecture_3_2.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.MetaFibonacci.IsgurCeilingRecurrence.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ q n => ceilDiv q n) (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.MetaFibonacci.IsgurCeilingRecurrence
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "arg", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S1.Recurrence.MetaFibonacci.IsgurCeilingRecurrence
