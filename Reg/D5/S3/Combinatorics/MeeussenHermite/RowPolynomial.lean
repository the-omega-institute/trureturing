import Reg.D5.S3.Combinatorics.MeeussenHermite.IdealCount
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.MeeussenHermite.RowPolynomial

/-! The literal beta column as a dependent-family observation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.MeeussenHermite.RowPolynomial

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.MeeussenHermite
open _root_.D5.S3.Analytic.Polynomial.HermiteSignedMode (physicistsHermite)
open Polynomial

open _root_.Reg.D5.S3.Combinatorics.MeeussenHermite.IdealCount (zero_axes_count)

noncomputable section

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℚ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ n => beta n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, R.readout () () n = (physicistsHermite n).eval (1 / 2)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := h 0
  norm_num [rejected, realize, physicistsHermite, eval_finsetSum, Finset.sum_range_succ] at hh

def familyRegistration : Registration arena (type_of% (@result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact (hji (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 0, 2, ?_⟩
    change beta 0 ≠ beta 2
    rw [beta_recurrence.2.2 0, beta_recurrence.1, beta_recurrence.2.1]
    norm_num

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@result) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.MeeussenHermite.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.MeeussenHermite.RowPolynomial.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => beta n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.MeeussenHermite.RowPolynomial
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]






private theorem empty_compressed (m : ℕ) :
    (∅ : Finset (Multiset (Fin 0))) ∈ compressedSkeletons m 0 := by
  apply Finset.mem_filter.mpr
  exact ⟨(mem_skeletons m _).mpr ⟨⟨by simp [IsExtraIdeal], by simp [skeleton]⟩, by simp⟩,
    by simp [activeAxes]⟩

namespace beta_recurrenceAudit

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℚ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena where
  signature := signature
  Law R := beta 0 = 1 ∧ beta 1 = 1 ∧
    ∀ n : ℕ, R.readout () () n = beta (n + 1) - 2 * (n + 1 : ℕ) * beta n

def actual : Realization signature :=
  realize signature (fun _ _ n => beta (n + 2)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h₀ := h.2.2 0
  change (0 : ℚ) = beta 1 - 2 * (0 + 1 : ℕ) * beta 0 at h₀
  norm_num [beta_recurrence.1, beta_recurrence.2.1] at h₀

def familyRegistration : Registration arena (type_of% (@beta_recurrence)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨beta_recurrence, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact (hji (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change beta 2 ≠ beta 3
    rw [show beta 3 = beta 2 - 2 * (1 + 1 : ℕ) * beta 1 from beta_recurrence.2.2 1]
    have h₂ : beta 2 = -1 := by
      rw [show beta 2 = beta 1 - 2 * (0 + 1 : ℕ) * beta 0 from beta_recurrence.2.2 0]
      norm_num [beta_recurrence.1, beta_recurrence.2.1]
    norm_num [h₂, beta_recurrence.2.1]

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@beta_recurrence) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.MeeussenHermite.beta_recurrence.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.MeeussenHermite.RowPolynomial.beta_recurrenceAudit.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => beta (n + 2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.MeeussenHermite.RowPolynomial
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end beta_recurrenceAudit

namespace rowPolynomial_degreeAudit

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena where
  signature := signature
  Law R := ∀ m : ℕ, R.readout () () m ≤ 2 * m

def actual : Realization signature :=
  realize signature (fun _ _ m => (rowPolynomial m).natDegree) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ m => 2 * m + 1) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h₀ := h 0
  change 1 ≤ 0 at h₀
  norm_num at h₀

def familyRegistration : Registration arena (type_of% (@rowPolynomial_degree)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rowPolynomial_degree, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact (hji (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change (rowPolynomial 0).natDegree ≠ (rowPolynomial 1).natDegree
    have h₀ := rowPolynomial_degree 0
    have h₁ : (rowPolynomial 1).coeff 2 = 1 := by
      simpa [alpha] using (alpha_boundaries 1).1
    have h₂ : 2 ≤ (rowPolynomial 1).natDegree :=
      le_natDegree_of_ne_zero (h₁.symm ▸ one_ne_zero)
    omega

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rowPolynomial_degree) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.MeeussenHermite.rowPolynomial_degree.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.MeeussenHermite.RowPolynomial.rowPolynomial_degreeAudit.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ m => (rowPolynomial m).natDegree) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.MeeussenHermite.RowPolynomial
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end rowPolynomial_degreeAudit

namespace alpha_boundariesAudit

abbrev signature : Signature where
  Params := ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℚ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena where
  signature := signature
  Law R := ∀ m : ℕ, R.readout () m 0 = 1 ∧ (∀ z > 2 * m, alpha m z = 0) ∧
    (0 < m → alpha m (2 * m) = 0)

def actual : Realization signature :=
  realize signature (fun _ m z => alpha m z) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h₀ := (h 0).1
  change (0 : ℚ) = 1 at h₀
  norm_num at h₀

def familyRegistration : Registration arena (type_of% (@alpha_boundaries)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨alpha_boundaries, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact (hji (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨1, 0, 2, ?_⟩
    change alpha 1 0 ≠ alpha 1 2
    rw [(alpha_boundaries 1).1, (alpha_boundaries 1).2.2 (by omega)]
    norm_num

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@alpha_boundaries) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.MeeussenHermite.alpha_boundaries.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.MeeussenHermite.RowPolynomial.alpha_boundariesAudit.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ m z => alpha m z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.MeeussenHermite.RowPolynomial
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some (#["arg"])
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end alpha_boundariesAudit

namespace rowTerm_evalAudit

abbrev signature : Signature where
  Params := Σ m : ℕ, Σ t : ℕ, Finset (Multiset (Fin t))
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℚ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {m t : ℕ} (r : ℕ) (K : Finset (Multiset (Fin t))),
      K ∈ compressedSkeletons m t →
        R.readout () ⟨m, ⟨t, K⟩⟩ r =
          2 ^ m * (m.factorial : ℚ) * (r.choose t : ℚ) *
            (((r + 1).choose 2 - (forcedQuadratics K).card).choose (m - K.card) : ℚ)

def actual : Realization signature :=
  realize signature (fun _ p r => (rowTerm p.1 p.2.1 p.2.2).eval (r : ℚ)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h₁ := h (m := 1) (t := 0) 1 ∅ (empty_compressed 1)
  norm_num [rejected, realize, forcedQuadratics] at h₁

def familyRegistration : Registration arena (type_of% (@rowTerm_eval)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rowTerm_eval, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact (hji (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨1, ⟨0, ∅⟩⟩, 0, 1, ?_⟩
    change (rowTerm 1 0 ∅).eval 0 ≠ (rowTerm 1 0 ∅).eval 1
    rw [show (0 : ℚ) = ((0 : ℕ) : ℚ) by rfl, show (1 : ℚ) = ((1 : ℕ) : ℚ) by rfl,
      rowTerm_eval 0 ∅ (empty_compressed 1), rowTerm_eval 1 ∅ (empty_compressed 1)]
    norm_num [forcedQuadratics]

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rowTerm_eval) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.MeeussenHermite.rowTerm_eval.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.MeeussenHermite.RowPolynomial.rowTerm_evalAudit.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p r => (rowTerm p.1 p.2.1 p.2.2).eval (r : ℚ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.MeeussenHermite.RowPolynomial
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end rowTerm_evalAudit

namespace rowPolynomial_evalAudit

abbrev signature : Signature where
  Params := ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena where
  signature := signature
  Law R := ∀ m r : ℕ, (rowPolynomial m).eval (r : ℚ) = 2 ^ m * (m.factorial : ℚ) * R.readout () r m

def actual : Realization signature :=
  realize signature (fun _ r m => idealCount r m) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h₀ := h 0 0
  change (rowPolynomial 0).eval 0 = (2 : ℚ) ^ 0 * ((0 : ℕ).factorial : ℚ) * (0 : ℕ) at h₀
  have hOne : (rowPolynomial 0).eval 0 = 1 := by
    simpa [alpha, coeff_zero_eq_eval_zero] using (alpha_boundaries 0).1
  rw [hOne] at h₀
  norm_num at h₀

def familyRegistration : Registration arena (type_of% (@rowPolynomial_eval)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rowPolynomial_eval, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact (hji (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨0, 0, 1, ?_⟩
    change idealCount 0 0 ≠ idealCount 0 1
    simp [zero_axes_count]

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rowPolynomial_eval) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.MeeussenHermite.rowPolynomial_eval.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.MeeussenHermite.RowPolynomial.rowPolynomial_evalAudit.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ r m => idealCount r m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.MeeussenHermite.RowPolynomial
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some (#["arg"])
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end rowPolynomial_evalAudit

end

end Reg.D5.S3.Combinatorics.MeeussenHermite.RowPolynomial
