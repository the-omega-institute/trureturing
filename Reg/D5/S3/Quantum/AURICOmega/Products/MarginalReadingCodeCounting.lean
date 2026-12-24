import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting
import Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.LinearCodes
import Reg.Support.DependentFamily

/-! Source-bound audits of the comparison weights and of the budget of a law near the rank bound.

The audited observations are: the bounds on the comparison weights, as a function of the number
of cells or of the size; the comparison weight itself, as a function of the size, in the
description of the tight sizes and in its sign above `N / 2`; the excess of a set, as a function
of the set; and the budget `β * c ∅` or the excess `β`, as a function of `β`, in the last five
statements. Each rejected law replaces the observation by a constant and fails on one or two
cells. The six counting statements for linear codes are audited in the imported module
`MarginalReadingCodeCounting.LinearCodes`. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting

open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Quaternion InnerProductSpace symmDiff Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-- Integers as a function of a natural number. -/
abbrev integerSignature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

/-- Budgets as a function of the excess `β`; the parameters are the number of cells and the
weights. -/
abbrev budgetSignature : Signature where
  Params := Σ N : ℕ, (Finset (Fin N) → ℝ)
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

/-- The uniform weights on all sets of `N` cells. -/
private abbrev uniform (N : ℕ) : Finset (Fin N) → ℝ := codeLaw Finset.univ

/-- The uniform weights form a fair law, are positive, give every set the weight of the empty set
and have a nonnegative flip value at the set of all cells. -/
private theorem uniform_facts (N : ℕ) : IsFairLaw (uniform N) ∧ (∀ S, 0 < uniform N S) ∧
    (∀ S, uniform N S = uniform N ∅) ∧ 0 ≤ mixture (uniform N) 1 (signFlip Finset.univ) := by
  have hcl : ∀ S ∈ (Finset.univ : Finset (Finset (Fin N))), ∀ T ∈ Finset.univ, S ∆ T ∈ Finset.univ :=
    fun _ _ _ _ => Finset.mem_univ _
  refine ⟨(isFairLaw_codeLaw_iff hcl).2 fun a => ⟨{a}, Finset.mem_univ _, Finset.mem_singleton_self a⟩,
    fun S => ?_, fun S => ?_, ?_⟩
  · simp [uniform, codeLaw]
  · simp [uniform, codeLaw]
  · rw [mixture_one_flip_codeLaw (Finset.mem_univ _) hcl]
    split_ifs <;> norm_num

/-- For one cell the rank of the uniform weights equals the bound. -/
private theorem uniform_rank_one :
    ∑ S with 0 < uniform 1 S, 4 ^ #S ≤ 1 + 2 ^ (1 - 1) * rankFactor 1 + 0 := by
  rw [rank_codeLaw]
  decide

/-- For two cells the rank of the uniform weights exceeds the bound by `8`. -/
private theorem uniform_rank_two :
    ∑ S with 0 < uniform 2 S, 4 ^ #S ≤ 1 + 2 ^ (2 - 1) * rankFactor 2 + 8 := by
  rw [rank_codeLaw]
  decide

/-- The budget `β * c ∅` depends on `β`. -/
private theorem budget_dependence : ObservationalDependence budgetSignature
    (realize budgetSignature (fun _ p β => β * p.2 ∅) (fun e => nomatch e)) := by
  intro i
  cases i
  refine ⟨⟨0, fun _ => 1⟩, 0, 1, ?_⟩
  change ((0 : ℕ) : ℝ) * 1 ≠ ((1 : ℕ) : ℝ) * 1
  norm_num

/-! The comparison weight of the empty set, as a function of the number of cells. -/
namespace WeightZero

abbrev signature : Signature := integerSignature

def actual : Realization signature :=
  realize signature (fun _ _ N => -(2 ^ (N - 1) * (rankFactor N : ℤ))) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 1 ≤ N → dualWeight N 0 = r.readout () () N

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : dualWeight 1 0 = 0 := h le_rfl
  exact absurd h0 (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 1, 2, ?_⟩
  change -(2 ^ (1 - 1) * (rankFactor 1 : ℤ)) ≠ -(2 ^ (2 - 1) * (rankFactor 2 : ℤ))
  decide

def source_registration : Registration arena (type_of% @dualWeight_zero) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dualWeight_zero, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end WeightZero

def dualWeight_zero_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@dualWeight_zero) (Realization WeightZero.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.dualWeight_zero_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.WeightZero.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨WeightZero.arena⟩, objectArena := .source ⟨WeightZero.arena⟩
  realization := .source WeightZero.arena ⟨WeightZero.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize WeightZero.signature (fun _ _ N => -(2 ^ (N - 1) * (rankFactor N : ℤ))) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting, definition := none, coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

/-! The bound `-4 ^ (N / 2 + 1)` below `N / 2`, as a function of the number of cells. -/
namespace LowSizes

abbrev signature : Signature := integerSignature

def actual : Realization signature :=
  realize signature (fun _ _ N => -4 ^ (N / 2 + 1)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => -5) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N k : ℕ}, 2 * k < N → dualWeight N k ≤ r.readout () () N

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : dualWeight 1 0 ≤ -5 := h (by norm_num)
  exact absurd h0 (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 0, 2, ?_⟩
  change -4 ^ (0 / 2 + 1) ≠ (-4 ^ (2 / 2 + 1) : ℤ)
  decide

def source_registration : Registration arena (type_of% @dualWeight_le_neg) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dualWeight_le_neg, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end LowSizes

def dualWeight_le_neg_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@dualWeight_le_neg) (Realization LowSizes.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.dualWeight_le_neg_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.LowSizes.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨LowSizes.arena⟩, objectArena := .source ⟨LowSizes.arena⟩
  realization := .source LowSizes.arena ⟨LowSizes.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize LowSizes.signature (fun _ _ N => -4 ^ (N / 2 + 1)) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting, definition := none, coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

/-! The bound `4 ^ k`, as a function of the size. -/
namespace WeightBound

abbrev signature : Signature := integerSignature

def actual : Realization signature :=
  realize signature (fun _ _ k => 4 ^ k) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 1 ≤ N → ∀ k : ℕ, dualWeight N k ≤ r.readout () () k

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : dualWeight 1 1 ≤ 0 := h le_rfl 1
  exact absurd h0 (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 0, 1, ?_⟩
  change (4 ^ 0 : ℤ) ≠ 4 ^ 1
  decide

def source_registration : Registration arena (type_of% @dualWeight_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dualWeight_le, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end WeightBound

def dualWeight_le_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@dualWeight_le) (Realization WeightBound.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.dualWeight_le_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.WeightBound.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨WeightBound.arena⟩, objectArena := .source ⟨WeightBound.arena⟩
  realization := .source WeightBound.arena ⟨WeightBound.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize WeightBound.signature (fun _ _ k => 4 ^ k) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting, definition := none, coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 2, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

/-! The comparison weight that is compared with `4 ^ k`, as a function of the size. -/
namespace TightSizes

abbrev signature : Signature where
  Params := ℕ
  State _ := ℕ
  Role := Unit
  Output _ _ := ℤ
  Anchor := Empty
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ N k => dualWeight N k) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 1 ≤ N → ∀ k : ℕ, r.readout () N k = 4 ^ k ↔
    k = N / 2 + 1 ∨ N % 4 = 0 ∧ k = N / 2 ∨ N % 4 = 1 ∧ k = N / 2 + 2

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (0 : ℤ) = 4 ^ 1 := (h (N := 1) le_rfl 1).mpr (by decide)
  exact absurd h0 (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨1, 0, 1, ?_⟩
  change dualWeight 1 0 ≠ dualWeight 1 1
  decide

def source_registration : Registration arena (type_of% @dualWeight_eq_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dualWeight_eq_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end TightSizes

def dualWeight_eq_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@dualWeight_eq_iff) (Realization TightSizes.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.dualWeight_eq_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.TightSizes.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨TightSizes.arena⟩, objectArena := .source ⟨TightSizes.arena⟩
  realization := .source TightSizes.arena ⟨TightSizes.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize TightSizes.signature (fun _ N k => dualWeight N k) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting, definition := none, coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

/-! The power `4 ^ k` above the gap, as a function of the size. -/
namespace HighGap

abbrev signature : Signature := integerSignature

def actual : Realization signature :=
  realize signature (fun _ _ k => 4 ^ k) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 1 ≤ N → ∀ {k : ℕ}, N < 2 * k → dualWeight N k ≠ 4 ^ k →
    dualWeight N k + 4 ^ (N / 2 + 1) ≤ r.readout () () k

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : dualWeight 1 3 + 4 ^ (1 / 2 + 1) ≤ 0 := h le_rfl (by norm_num) (by decide)
  exact absurd h0 (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 0, 1, ?_⟩
  change (4 ^ 0 : ℤ) ≠ 4 ^ 1
  decide

def source_registration : Registration arena (type_of% @dualWeight_add_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dualWeight_add_le, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end HighGap

def dualWeight_add_le_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@dualWeight_add_le) (Realization HighGap.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.dualWeight_add_le_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.HighGap.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨HighGap.arena⟩, objectArena := .source ⟨HighGap.arena⟩
  realization := .source HighGap.arena ⟨HighGap.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize HighGap.signature (fun _ _ k => 4 ^ k) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting, definition := none, coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 2, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

/-! The comparison weight above `N / 2`, as a function of the size. -/
namespace HighSizes

abbrev signature : Signature where
  Params := ℕ
  State _ := ℕ
  Role := Unit
  Output _ _ := ℤ
  Anchor := Empty
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ N k => dualWeight N k) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N k : ℕ}, N < 2 * k → 0 ≤ r.readout () N k

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (0 : ℤ) ≤ -1 := h (N := 1) (k := 1) (by norm_num)
  exact absurd h0 (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨1, 0, 1, ?_⟩
  change dualWeight 1 0 ≠ dualWeight 1 1
  decide

def source_registration : Registration arena (type_of% @dualWeight_nonneg) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dualWeight_nonneg, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end HighSizes

def dualWeight_nonneg_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@dualWeight_nonneg) (Realization HighSizes.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.dualWeight_nonneg_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.HighSizes.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨HighSizes.arena⟩, objectArena := .source ⟨HighSizes.arena⟩
  realization := .source HighSizes.arena ⟨HighSizes.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize HighSizes.signature (fun _ N k => dualWeight N k) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting, definition := none, coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 1, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

/-! The excess of a set of cells, as a function of the set. -/
namespace Excess

abbrev signature : Signature where
  Params := Σ N : ℕ, (Finset (Fin N) → ℝ)
  State p := Finset (Fin p.1)
  Role := Unit
  Output _ _ := ℝ
  Anchor := Empty
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p S => 4 ^ #S * p.2 ∅ - dualWeight p.1 #S * p.2 S) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (-1 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 1 ≤ N → ∀ {c : Finset (Fin N) → ℝ} {S : Finset (Fin N)}, 0 ≤ c S → c S ≤ c ∅ →
    0 ≤ r.readout () ⟨N, c⟩ S

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (0 : ℝ) ≤ -1 := h (N := 1) le_rfl (c := fun _ => 0) (S := ∅) le_rfl le_rfl
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨1, fun _ => 1⟩, ∅, {0}, ?_⟩
  have h0 : dualWeight 1 0 = -4 := by decide
  have h1 : dualWeight 1 1 = 4 := by decide
  change (4 : ℝ) ^ #(∅ : Finset (Fin 1)) * 1 - dualWeight 1 #(∅ : Finset (Fin 1)) * 1 ≠
    4 ^ #({0} : Finset (Fin 1)) * 1 - dualWeight 1 #({0} : Finset (Fin 1)) * 1
  rw [Finset.card_empty, Finset.card_singleton, h0, h1]
  norm_num

def source_registration : Registration arena (type_of% @excess_nonneg) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@excess_nonneg, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Excess

def excess_nonneg_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@excess_nonneg) (Realization Excess.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.excess_nonneg_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.Excess.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨Excess.arena⟩, objectArena := .source ⟨Excess.arena⟩
  realization := .source Excess.arena ⟨Excess.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize Excess.signature (fun _ p S => 4 ^ #S * p.2 ∅ - dualWeight p.1 #S * p.2 S) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting, definition := none, coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 3, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

/-! The budget for the parity term and the total excess, as a function of `β`. -/
namespace ParityBudget

abbrev signature : Signature := budgetSignature

def actual : Realization signature :=
  realize signature (fun _ p β => β * p.2 ∅) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (-1 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 1 ≤ N → ∀ {c : Finset (Fin N) → ℝ}, IsFairLaw c → (∀ S, c S ≤ c ∅) →
    ∀ {β : ℕ}, ∑ S with 0 < c S, 4 ^ #S ≤ 1 + 2 ^ (N - 1) * rankFactor N + β →
    ∀ {F : Finset (Finset (Fin N))}, (∀ S ∈ F, 0 < c S ∧ S ≠ ∅) →
      2 ^ (N - 1) * parityWeight N * mixture c 1 (signFlip Finset.univ) +
        ∑ S ∈ F, (4 ^ #S * c ∅ - dualWeight N #S * c S) ≤ r.readout () ⟨N, c⟩ β

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨hc, -, he, hp⟩ := uniform_facts 1
  have h0 := h le_rfl hc (fun S => (he S).le) uniform_rank_one (F := ∅) (by simp)
  have h1 : (0 : ℝ) ≤ parityWeight 1 := by norm_num [parityWeight]
  have h2 := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (1 - 1)) h1) hp
  rw [Finset.sum_empty] at h0
  change _ ≤ (-1 : ℝ) at h0
  linarith

theorem dependence : ObservationalDependence signature actual := budget_dependence

def source_registration : Registration arena (type_of% @parity_add_sum_excess_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@parity_add_sum_excess_le, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end ParityBudget

def parity_add_sum_excess_le_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@parity_add_sum_excess_le) (Realization ParityBudget.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.parity_add_sum_excess_le_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.ParityBudget.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨ParityBudget.arena⟩, objectArena := .source ⟨ParityBudget.arena⟩
  realization := .source ParityBudget.arena ⟨ParityBudget.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize ParityBudget.signature (fun _ p β => β * p.2 ∅) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting, definition := none, coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

/-! The budget for the total excess, as a function of `β`. -/
namespace Budget

abbrev signature : Signature := budgetSignature

def actual : Realization signature :=
  realize signature (fun _ p β => β * p.2 ∅) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (-1 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 1 ≤ N → ∀ {c : Finset (Fin N) → ℝ}, IsFairLaw c → (∀ S, c S ≤ c ∅) →
    0 ≤ mixture c 1 (signFlip Finset.univ) → ∀ {β : ℕ},
    ∑ S with 0 < c S, 4 ^ #S ≤ 1 + 2 ^ (N - 1) * rankFactor N + β →
    ∀ {F : Finset (Finset (Fin N))}, (∀ S ∈ F, 0 < c S ∧ S ≠ ∅) →
      ∑ S ∈ F, (4 ^ #S * c ∅ - dualWeight N #S * c S) ≤ r.readout () ⟨N, c⟩ β

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨hc, -, he, hp⟩ := uniform_facts 1
  have h0 := h le_rfl hc (fun S => (he S).le) hp uniform_rank_one (F := ∅) (by simp)
  rw [Finset.sum_empty] at h0
  change (0 : ℝ) ≤ -1 at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := budget_dependence

def source_registration : Registration arena (type_of% @sum_excess_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sum_excess_le, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Budget

def sum_excess_le_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sum_excess_le) (Realization Budget.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.sum_excess_le_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.Budget.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨Budget.arena⟩, objectArena := .source ⟨Budget.arena⟩
  realization := .source Budget.arena ⟨Budget.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize Budget.signature (fun _ p β => β * p.2 ∅) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting, definition := none, coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 6, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

/-! The budget for the excess of one set, as a function of `β`. -/
namespace SetBudget

abbrev signature : Signature := budgetSignature

def actual : Realization signature :=
  realize signature (fun _ p β => β * p.2 ∅) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (-1 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 1 ≤ N → ∀ {c : Finset (Fin N) → ℝ}, IsFairLaw c → (∀ S, c S ≤ c ∅) →
    0 ≤ mixture c 1 (signFlip Finset.univ) → ∀ {β : ℕ},
    ∑ S with 0 < c S, 4 ^ #S ≤ 1 + 2 ^ (N - 1) * rankFactor N + β →
    ∀ {S : Finset (Fin N)}, 0 < c S → S ≠ ∅ →
      4 ^ #S * c ∅ - dualWeight N #S * c S ≤ r.readout () ⟨N, c⟩ β

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨hc, h0, he, hp⟩ := uniform_facts 1
  have h1 := h le_rfl hc (fun S => (he S).le) hp uniform_rank_one (h0 {0}) (by decide)
  have h2 := excess_nonneg le_rfl (h0 {0}).le (he {0}).le
  change _ ≤ (-1 : ℝ) at h1
  linarith

theorem dependence : ObservationalDependence signature actual := budget_dependence

def source_registration : Registration arena (type_of% @excess_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@excess_le, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end SetBudget

def excess_le_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@excess_le) (Realization SetBudget.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.excess_le_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.SetBudget.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨SetBudget.arena⟩, objectArena := .source ⟨SetBudget.arena⟩
  realization := .source SetBudget.arena ⟨SetBudget.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize SetBudget.signature (fun _ p β => β * p.2 ∅) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting, definition := none, coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 6, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

/-! The excess `β` in the first exclusion rule. -/
namespace FirstRule

abbrev signature : Signature := integerSignature

def actual : Realization signature :=
  realize signature (fun _ _ β => (β : ℤ)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 1 ≤ N → ∀ {c : Finset (Fin N) → ℝ}, IsFairLaw c → (∀ S, c S ≤ c ∅) →
    0 ≤ mixture c 1 (signFlip Finset.univ) → ∀ {β : ℕ},
    ∑ S with 0 < c S, 4 ^ #S ≤ 1 + 2 ^ (N - 1) * rankFactor N + β →
    ∀ {S : Finset (Fin N)}, 0 < c S → S ≠ ∅ → 0 ≤ dualWeight N #S →
      4 ^ #S - dualWeight N #S ≤ r.readout () () β

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨hc, h0, he, hp⟩ := uniform_facts 1
  have h1 : 4 ^ #({0} : Finset (Fin 1)) - dualWeight 1 #({0} : Finset (Fin 1)) ≤ -1 :=
    h le_rfl hc (fun S => (he S).le) hp uniform_rank_one (h0 {0}) (by decide) (by decide)
  exact absurd h1 (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 0, 1, ?_⟩
  change ((0 : ℕ) : ℤ) ≠ (1 : ℕ)
  decide

def source_registration : Registration arena (type_of% @four_pow_sub_dualWeight_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@four_pow_sub_dualWeight_le, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end FirstRule

def four_pow_sub_dualWeight_le_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@four_pow_sub_dualWeight_le) (Realization FirstRule.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.four_pow_sub_dualWeight_le_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.FirstRule.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨FirstRule.arena⟩, objectArena := .source ⟨FirstRule.arena⟩
  realization := .source FirstRule.arena ⟨FirstRule.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize FirstRule.signature (fun _ _ β => (β : ℤ)) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting, definition := none, coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 6, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

/-! The excess `β` in the second exclusion rule. -/
namespace SecondRule

abbrev signature : Signature := integerSignature

def actual : Realization signature :=
  realize signature (fun _ _ β => (β : ℤ)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 1 ≤ N → ∀ {c : Finset (Fin N) → ℝ}, IsFairLaw c → (∀ S, c S ≤ c ∅) →
    0 ≤ mixture c 1 (signFlip Finset.univ) → ∀ {β u : ℕ},
    ∑ S with 0 < c S, 4 ^ #S ≤ 1 + 2 ^ (N - 1) * rankFactor N + β →
    ∀ {F : Finset (Finset (Fin N))},
      (∀ T ∈ F, 0 < c T ∧ dualWeight N #T = 4 ^ #T ∧ u ≤ 4 ^ #T) →
      ∀ {S : Finset (Fin N)}, 0 < c S → S ≠ ∅ → dualWeight N #S ≤ 0 →
        c ∅ - c S ≤ ∑ T ∈ F, (c ∅ - c T) → 4 ^ #S + min (-dualWeight N #S) u ≤ r.readout () () β

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨hc, h0, he, hp⟩ := uniform_facts 2
  have h1 : 4 ^ #({0} : Finset (Fin 2)) + min (-dualWeight 2 #({0} : Finset (Fin 2))) (0 : ℕ) ≤ 0 :=
    h (by norm_num) hc (fun S => (he S).le) hp uniform_rank_two (F := ∅) (by simp) (h0 {0}) (by decide)
      (by decide) (by rw [he {0}, sub_self, Finset.sum_empty])
  exact absurd h1 (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 0, 1, ?_⟩
  change ((0 : ℕ) : ℤ) ≠ (1 : ℕ)
  decide

def source_registration : Registration arena (type_of% @four_pow_add_min_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@four_pow_add_min_le, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end SecondRule

def four_pow_add_min_le_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@four_pow_add_min_le) (Realization SecondRule.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.four_pow_add_min_le_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting.SecondRule.source_registration
  realizationSource := none, generated := false, catalog := Lean.Name.anonymous, localNames := false
  arena := .source ⟨SecondRule.arena⟩, objectArena := .source ⟨SecondRule.arena⟩
  realization := .source SecondRule.arena ⟨SecondRule.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent, variation := .absent, sensitivity := .absent
  readout := some (realize SecondRule.signature (fun _ _ β => (β : ℤ)) (fun e => nomatch e))
  partialSensitivity := none, escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting, definition := none, coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 6, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown, familyRecord := none, options := #[] }

end

end Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting
