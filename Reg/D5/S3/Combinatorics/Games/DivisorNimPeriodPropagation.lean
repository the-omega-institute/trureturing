import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Games.DivisorNimPeriodPropagation
import Reg.Support.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Games.DivisorNimPeriodPropagation

open _root_.D5.S3.Combinatorics.Games.DivisorNimGrundy
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev singletonSignature : Signature where
  Params := Unit
  State := fun _ => ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def singletonActual : Realization singletonSignature :=
  realize singletonSignature (fun _ _ n => grundy ({n} : Position)) (fun e => nomatch e)

def singletonRejected : Realization singletonSignature :=
  realize singletonSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev singletonArena : Arena where
  signature := singletonSignature
  Law R := ∀ n, 0 < n → R.readout () () n = n

private theorem singleton_rejected_law : ¬ singletonArena.Law singletonRejected := by
  intro h
  have he := h 1 (by decide)
  change (0 : ℕ) = 1 at he
  omega

noncomputable def singletonRegistration :
    Registration singletonArena (type_of% (@singleton_grundy)) where
  actual := singletonActual
  bridge := Iff.rfl
  variation := ⟨singleton_grundy, singletonRejected, singleton_rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨singletonRejected, ?_, rfl, singleton_rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro i
      exact nomatch i
  dependence := by
    intro i
    refine ⟨(), 1, 2, ?_⟩
    change grundy ({1} : Position) ≠ grundy ({2} : Position)
    rw [singleton_grundy 1 (by decide), singleton_grundy 2 (by decide)]
    decide

noncomputable def singleton_registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@singleton_grundy)
      (type_of% (realize singletonSignature (fun _ _ n => grundy ({n} : Position))
        (fun e => nomatch e))) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Games.DivisorNimPeriodPropagation.singletonUnit
  realizationName := `Reg.D5.S3.Combinatorics.Games.DivisorNimPeriodPropagation.singletonRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨singletonArena⟩
  objectArena := .source ⟨singletonArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source singletonArena ⟨singletonRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize singletonSignature (fun _ _ n => grundy ({n} : Position))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Games.DivisorNimPeriodPropagation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }] }

abbrev recurrenceSignature : Signature where
  Params := (ℕ → ℕ) × Finset ℕ × (ℕ → Finset ℕ)
  State := fun _ => ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def recurrenceActual : Realization recurrenceSignature :=
  realize recurrenceSignature (fun _ p n => p.1 n) (fun e => nomatch e)

def recurrenceRejected : Realization recurrenceSignature :=
  realize recurrenceSignature (fun _ _ n => n) (fun e => nomatch e)

abbrev recurrenceArena : Arena where
  signature := recurrenceSignature
  Law R := ∀ (f : ℕ → ℕ) (L : Finset ℕ) (S : ℕ → Finset ℕ) (N D B T : ℕ),
    0 < T → (∀ d ∈ L, 0 < d ∧ d ≤ D) →
    (∀ n, N ≤ n → f n ≤ B) →
    (∀ n, N ≤ n → S (n + T) = S n) →
    (∀ n, N + D ≤ n → f n =
      _root_.D5.S0.Certificates.Games.CrimGrundyRefutation.mex
        ((L.image fun d => f (n - d)) ∪ S n)) →
    ∃ p, 0 < p ∧ ∃ M, ∀ n, M ≤ n →
      R.readout () (f, L, S) (n + p) = R.readout () (f, L, S) n

private theorem recurrence_rejected_law : ¬ recurrenceArena.Law recurrenceRejected := by
  intro h
  obtain ⟨p, hp, M, hM⟩ := h (fun _ => 0) ∅ (fun _ => ∅) 0 0 0 1
    (by decide) (by simp) (by simp) (by simp)
    (by intro n hn; simp [_root_.D5.S0.Certificates.Games.CrimGrundyRefutation.mex])
  have he := hM M le_rfl
  change M + p = M at he
  exact (Nat.ne_of_gt hp) (Nat.add_left_cancel he)

noncomputable def recurrenceRegistration :
    Registration recurrenceArena (type_of% (@bounded_mex_recurrence_eventually_periodic)) where
  actual := recurrenceActual
  bridge := Iff.rfl
  variation := ⟨bounded_mex_recurrence_eventually_periodic,
    recurrenceRejected, recurrence_rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨recurrenceRejected, ?_, rfl, recurrence_rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro i
      exact nomatch i
  dependence := by
    intro i
    refine ⟨((fun n => n % 2), {1}, fun _ => ∅), 0, 1, ?_⟩
    change (0 : ℕ) ≠ 1
    decide

noncomputable def recurrence_registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@bounded_mex_recurrence_eventually_periodic)
      (type_of% (realize recurrenceSignature (fun _ p n => p.1 n)
        (fun e => nomatch e))) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Games.DivisorNimPeriodPropagation.recurrenceUnit
  realizationName := `Reg.D5.S3.Combinatorics.Games.DivisorNimPeriodPropagation.recurrenceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨recurrenceArena⟩
  objectArena := .source ⟨recurrenceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source recurrenceArena ⟨recurrenceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize recurrenceSignature (fun _ p n => p.1 n)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Games.DivisorNimPeriodPropagation
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "arg", "body", "body", "body", "arg"]
      stateBinder := 14
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }] }

end Reg.D5.S3.Combinatorics.Games.DivisorNimPeriodPropagation
