import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.MeeussenHermite.CoefficientDifferences

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.MeeussenHermite.CoefficientDifferences

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.MeeussenHermite
open _root_.D5.S3.Analytic.Polynomial.HermiteSignedMode (physicistsHermite)
open Polynomial
noncomputable section

open scoped fwdDiff

private theorem top_zero (b : ℕ) : topDifference b 0 = 1 := by
  rw [topDifference_hermite]
  norm_num [physicistsHermite, eval_finsetSum, Finset.sum_range_succ]

private theorem top_one (b : ℕ) : topDifference b 1 = 1 := by
  rw [topDifference_hermite]
  norm_num [physicistsHermite, eval_finsetSum, Finset.sum_range_succ]

private theorem top_two (b : ℕ) : topDifference b 2 = -1 := by
  rw [topDifference_step, top_zero, top_one]
  norm_num

private theorem top_three (b : ℕ) : topDifference b 3 = -5 := by
  rw [topDifference_step, top_one, top_two]
  norm_num

namespace topDifference_hermiteAudit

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
  Law R := ∀ b n : ℕ, R.readout () b n = (physicistsHermite n).eval (1 / 2)

def actual : Realization signature :=
  realize signature (fun _ b n => topDifference b n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h₀ := h 0 0
  norm_num [rejected, realize, physicistsHermite, eval_finsetSum, Finset.sum_range_succ] at h₀

def familyRegistration : Registration arena (type_of% (@topDifference_hermite)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨topDifference_hermite, rejected, rejected_law⟩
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
    refine ⟨0, 0, 2, ?_⟩
    change topDifference 0 0 ≠ topDifference 0 2
    rw [top_zero, top_two]
    norm_num

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@topDifference_hermite) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.MeeussenHermite.topDifference_hermite.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.MeeussenHermite.CoefficientDifferences.topDifference_hermiteAudit.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ b n => topDifference b n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.MeeussenHermite.CoefficientDifferences
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end topDifference_hermiteAudit

namespace topDifference_stepAudit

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
  Law R := ∀ b d : ℕ, R.readout () b d = topDifference b (d + 1) - 2 * (d + 1 : ℕ) * topDifference b d

def actual : Realization signature :=
  realize signature (fun _ b d => topDifference b (d + 2)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h₀ := h 0 0
  change (0 : ℚ) = topDifference 0 1 - 2 * (0 + 1 : ℕ) * topDifference 0 0 at h₀
  norm_num [top_zero, top_one] at h₀

def familyRegistration : Registration arena (type_of% (@topDifference_step)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨topDifference_step, rejected, rejected_law⟩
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
    change topDifference 0 2 ≠ topDifference 0 3
    norm_num [top_two, top_three]

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@topDifference_step) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.MeeussenHermite.topDifference_step.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.MeeussenHermite.CoefficientDifferences.topDifference_stepAudit.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ b d => topDifference b (d + 2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.MeeussenHermite.CoefficientDifferences
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end topDifference_stepAudit

namespace deficit_zeroAudit

abbrev signature : Signature where
  Params := Σ _ : ℕ, ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℚ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena where
  signature := signature
  Law R := ∀ b q : ℕ, R.readout () ⟨b, q⟩ 0 = 1

def actual : Realization signature :=
  realize signature (fun _ p d => deficit p.1 d p.2) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h₀ := h 0 0
  change (0 : ℚ) = 1 at h₀
  norm_num at h₀

def familyRegistration : Registration arena (type_of% (@deficit_zero)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨deficit_zero, rejected, rejected_law⟩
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
    refine ⟨⟨0, 0⟩, 0, 3, ?_⟩
    change deficit 0 0 0 ≠ deficit 0 3 0
    rw [deficit_zero]
    simp [deficit, reciprocalProduct, coeff_one, coeff_add, coeff_X]

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@deficit_zero) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.MeeussenHermite.deficit_zero.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.MeeussenHermite.CoefficientDifferences.deficit_zeroAudit.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p d => deficit p.1 d p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.MeeussenHermite.CoefficientDifferences
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some (#["fn", "arg"])
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end deficit_zeroAudit

namespace deficit_diff_zeroAudit

abbrev signature : Signature where
  Params := Σ _ : ℕ, ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℚ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (b d k x : ℕ), d < k →
    (fwdDiff 1)^[k] (R.readout () ⟨b, d⟩) x = 0

def actual : Realization signature :=
  realize signature (fun _ p q => deficit p.1 p.2 q) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ q => q) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h₀ := h 0 0 1 0 (by omega)
  norm_num [rejected, realize, fwdDiff] at h₀

def familyRegistration : Registration arena (type_of% (@deficit_diff_zero)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨deficit_diff_zero, rejected, rejected_law⟩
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
    refine ⟨⟨0, 1⟩, 0, 1, ?_⟩
    change deficit 0 1 0 ≠ deficit 0 1 1
    simp [deficit, reciprocalProduct, coeff_one, coeff_add, coeff_X]

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@deficit_diff_zero) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.MeeussenHermite.deficit_diff_zero.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.MeeussenHermite.CoefficientDifferences.deficit_diff_zeroAudit.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p q => deficit p.1 p.2 q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.MeeussenHermite.CoefficientDifferences
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end deficit_diff_zeroAudit

namespace shifted_deficit_diff_zeroAudit

abbrev signature : Signature where
  Params := Σ _ : ℕ, Σ _ : ℕ, ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℚ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (b d p n : ℕ), p + d < n →
    (fwdDiff 1)^[n] (R.readout () ⟨b, ⟨d, p⟩⟩) 0 = 0

def actual : Realization signature :=
  realize signature (fun _ v m => (m.descFactorial v.2.2 : ℚ) * deficit v.1 v.2.1 (m - v.2.2)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ m => m) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h₀ := h 0 0 0 1 (by omega)
  norm_num [rejected, realize, fwdDiff] at h₀

def familyRegistration : Registration arena (type_of% (@shifted_deficit_diff_zero)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨shifted_deficit_diff_zero, rejected, rejected_law⟩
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
    refine ⟨⟨0, ⟨0, 1⟩⟩, 0, 1, ?_⟩
    change (0 : ℕ).descFactorial 1 * deficit 0 0 (0 - 1) ≠
      (1 : ℕ).descFactorial 1 * deficit 0 0 (1 - 1)
    norm_num [deficit_zero, Nat.descFactorial]

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@shifted_deficit_diff_zero) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.MeeussenHermite.shifted_deficit_diff_zero.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.MeeussenHermite.CoefficientDifferences.shifted_deficit_diff_zeroAudit.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ v m => (m.descFactorial v.2.2 : ℚ) * deficit v.1 v.2.1 (m - v.2.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.MeeussenHermite.CoefficientDifferences
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end shifted_deficit_diff_zeroAudit

end

end Reg.D5.S3.Combinatorics.MeeussenHermite.CoefficientDifferences
