import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import D5.S3.Combinatorics.Permutation.PainCubicMaximum

/-! # Escape registration for the cubic displacement maximum -/

namespace Reg.D5.S3.Combinatorics.Permutation.PainCubicMaximum

open _root_.D5.S3.Combinatorics.Permutation.PainCubicMaximum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false

abbrev signature : Signature where
  Params := ℕ
  State n := Equiv.Perm (Fin n)
  Role := Fin 5
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ p => score p) (fun e => nomatch e)

private def replacement (k : Fin 5) : ℤ :=
  if k = 0 then 1 else if k = 1 ∨ k = 4 then 100 else -100

private def intervention (k : Fin 5) : Realization signature :=
  realize signature (fun role _ p => if role = k then replacement k else score p)
    (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ,
    (n = 1 → ∀ p : Equiv.Perm (Fin n), R.readout ⟨0, by decide⟩ n p = 0) ∧
    (2 ≤ n → ∃ s : ℕ, 1 ≤ s ∧ s ≤ n / 2 ∧
      ∃ p : Equiv.Perm (Fin n), IsShiftReverse s p ∧
        ∀ q : Equiv.Perm (Fin n), R.readout ⟨1, by decide⟩ n q ≤ R.readout ⟨2, by decide⟩ n p) ∧
    (3 ≤ n → ∀ p : Equiv.Perm (Fin n),
      (∀ q : Equiv.Perm (Fin n), R.readout ⟨3, by decide⟩ n q ≤ R.readout ⟨4, by decide⟩ n p) →
        ∃ s : ℕ, 1 ≤ s ∧ 3 * s ≤ n + 1 ∧ IsShiftReverse s p)

private theorem small_score {n : ℕ} (hn : n ≤ 3) (p : Equiv.Perm (Fin n)) :
    -24 ≤ score p ∧ score p ≤ 24 := by
  let term (i : Fin n) : ℤ := ((i.val : ℤ) - (p i).val) ^ 3
  have point (i : Fin n) : -8 ≤ term i ∧ term i ≤ 8 := by
    let d : ℤ := (i.val : ℤ) - (p i).val
    have hi := i.isLt
    have hj := (p i).isLt
    have hd : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 := by
      dsimp [d]
      omega
    change -8 ≤ d ^ 3 ∧ d ^ 3 ≤ 8
    rcases hd with h | h | h | h | h <;> norm_num [h]
  have hlo := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => (point i).1)
  have hhi := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => (point i).2)
  change -24 ≤ (∑ i, term i) ∧ (∑ i, term i) ≤ 24
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlo hhi
  omega

private theorem identity_outside (s : ℕ) (hs : 1 ≤ s) (hb : 3 * s ≤ 4) :
    ¬ IsShiftReverse s (Equiv.refl (Fin 3)) := by
  have he : s = 1 := by omega
  subst s
  intro h
  have hzero := h (0 : Fin 3)
  exact (by decide : ¬ ((Equiv.refl (Fin 3) (0 : Fin 3)).val =
    if (0 : Fin 3).val < 3 - 1 then (0 : Fin 3).val + 1 else 3 - 1 - (0 : Fin 3).val)) hzero

private theorem intervention_breaks (k : Fin 5) : ¬ arena.Law (intervention k) := by
  intro h
  fin_cases k
  · have hf := (h 1).1 rfl (Equiv.refl (Fin 1))
    change (1 : ℤ) = 0 at hf
    omega
  · obtain ⟨s, _, _, p, _, hp⟩ := (h 2).2.1 (by decide)
    have he := hp (Equiv.refl (Fin 2))
    change (100 : ℤ) ≤ score p at he
    have hb := (small_score (by decide) p).2
    omega
  · obtain ⟨s, _, _, p, _, hp⟩ := (h 2).2.1 (by decide)
    have he := hp (Equiv.refl (Fin 2))
    change score (Equiv.refl (Fin 2)) ≤ (-100 : ℤ) at he
    have hb := (small_score (by decide) (Equiv.refl (Fin 2))).1
    omega
  · obtain ⟨s, hs, hb, hf⟩ := (h 3).2.2 (by decide) (Equiv.refl (Fin 3)) (by
      intro q
      change (-100 : ℤ) ≤ score (Equiv.refl (Fin 3))
      have hlo := (small_score (by decide) (Equiv.refl (Fin 3))).1
      omega)
    exact identity_outside s hs hb hf
  · obtain ⟨s, hs, hb, hf⟩ := (h 3).2.2 (by decide) (Equiv.refl (Fin 3)) (by
      intro q
      change score q ≤ (100 : ℤ)
      have hhi := (small_score (by decide) q).2
      omega)
    exact identity_outside s hs hb hf

private def cycle : Equiv.Perm (Fin 3) :=
  (Equiv.swap 0 1).trans (Equiv.swap 0 2)

private theorem actual_changes : score (Equiv.refl (Fin 3)) ≠ score cycle := by decide

def family : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, intervention 0, intervention_breaks 0⟩
  sensitivity := by
    constructor
    · intro k
      refine ⟨intervention k, ?_, rfl, intervention_breaks k⟩
      intro role hrole
      funext n p
      simp only [intervention, actual, realize]
      split
      · rename_i h
        exact (hrole h).elim
      · rfl
    · intro e
      exact nomatch e
  dependence := fun _ => ⟨(3 : ℕ), Equiv.refl (Fin 3), cycle, actual_changes⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@result) (Realization signature) Type (Fin 5) where
  unitName := `D5.S3.Combinatorics.Permutation.PainCubicMaximum.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.PainCubicMaximum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => score p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.PainCubicMaximum
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "fn", "arg", "body", "body", "fn", "arg"]
        stateBinder := 2, functionOperand := false, stateOperand := none,
        booleanPredicate := false },
      { path := #["body", "arg", "fn", "arg", "body", "arg", "body", "arg", "arg",
          "arg", "body", "arg", "body", "fn", "arg"]
        stateBinder := 4, functionOperand := false, stateOperand := none,
        booleanPredicate := false },
      { path := #["body", "arg", "fn", "arg", "body", "arg", "body", "arg", "arg",
          "arg", "body", "arg", "body", "arg"]
        stateBinder := 3, functionOperand := false, stateOperand := none,
        booleanPredicate := false },
      { path := #["body", "arg", "arg", "body", "body", "domain", "body", "fn", "arg"]
        stateBinder := 3, functionOperand := false, stateOperand := none,
        booleanPredicate := false },
      { path := #["body", "arg", "arg", "body", "body", "domain", "body", "arg"]
        stateBinder := 2, functionOperand := false, stateOperand := none,
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Permutation.PainCubicMaximum
