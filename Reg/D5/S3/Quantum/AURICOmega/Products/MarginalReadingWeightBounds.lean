import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds
import Reg.Support.DependentFamily

/-! Source-bound audits of the bounds on the weights of a law with nonnegative flip values.

The audited observations are: the weight of the empty set, as a function of the weights, in the
bound `c S ≤ c ∅`, in its equality case, in the statement `0 < c ∅` and in the condition
`2 ^ N * c ∅ = 1` that characterizes uniform weights; the total weight of a fair law, as a
function of the weights; the value `N / 2` of the weighted size, as a function of `N`; the
right side of the flip value of a pair, as a function of the second cell; and the threshold `N` that
some set of positive weight exceeds in twice its size. Each rejected law replaces the observation
by a constant and fails on zero, one or two cells. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds

open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Quaternion InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-- For zero cells the mixture is the weight of the empty set. -/
private theorem mixture_zero (c : Finset (Fin 0) → ℝ) (x y : Fin 0 → unitary ℍ[ℝ]) :
    mixture c x y = c ∅ := by
  rw [mixture, Fintype.sum_subsingleton _ ∅, Finset.prod_empty, mul_one]

/-- The two sets of one cell. -/
private theorem univ_fin_one : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide

/-- Weight one half on both sets of one cell is a fair law. -/
private theorem fair_half : IsFairLaw (fun _ : Finset (Fin 1) => (1 / 2 : ℝ)) where
  nonneg _ := by norm_num
  sum_mem a := by
    fin_cases a
    rw [Finset.sum_filter, univ_fin_one]
    simp
  sum_notMem a := by
    fin_cases a
    rw [Finset.sum_filter, univ_fin_one]
    simp

/-- Weight one half on both sets of one cell has nonnegative flip values. -/
private theorem flip_half_nonneg (A : Finset (Fin 1)) :
    0 ≤ mixture (fun _ : Finset (Fin 1) => (1 / 2 : ℝ)) 1 (signFlip A) := by
  have hA : A ∈ ({∅, {0}} : Finset (Finset (Fin 1))) := univ_fin_one ▸ Finset.mem_univ A
  rw [mixture_one_flip, univ_fin_one]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA with rfl | rfl <;> simp

/-! The weight of the empty set as the bound on every weight. -/
namespace EmptyBound

abbrev signature : Signature where
  Params := ℕ
  State N := Finset (Fin N) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ c => c ∅) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, (∀ A, 0 ≤ mixture c 1 (signFlip A)) →
    ∀ S : Finset (Fin N), c S ≤ r.readout () N c

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := h (N := 0) (c := fun _ => 1) (fun A => by rw [mixture_zero]; norm_num) ∅
  norm_num [constant, realize] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨0, fun _ => 1, fun _ => 0, ?_⟩
  change (1 : ℝ) ≠ 0
  norm_num

def source_registration : Registration arena (type_of% @le_empty) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@le_empty, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end EmptyBound

def le_empty_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@le_empty) (Realization EmptyBound.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds.le_empty_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds.EmptyBound.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨EmptyBound.arena⟩
  objectArena := .source ⟨EmptyBound.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source EmptyBound.arena ⟨EmptyBound.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize EmptyBound.signature (fun _ _ c => c ∅) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds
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
  options := #[] }

/-! The weight of the empty set in the equality case of the bound on every weight. -/
namespace EmptyEquality

abbrev signature : Signature where
  Params := ℕ
  State N := Finset (Fin N) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ c => c ∅) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, (∀ A, 0 ≤ mixture c 1 (signFlip A)) →
    ∀ S : Finset (Fin N),
      c S = r.readout () N c ↔ ∀ A, Odd (S ∩ A).card → mixture c 1 (signFlip A) = 0

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := (h (N := 0) (c := fun _ => 1) (fun A => by rw [mixture_zero]; norm_num) ∅).2
    (fun A hA => by simp at hA)
  norm_num [constant, realize] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨0, fun _ => 1, fun _ => 0, ?_⟩
  change (1 : ℝ) ≠ 0
  norm_num

def source_registration : Registration arena (type_of% @eq_empty_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eq_empty_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end EmptyEquality

def eq_empty_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@eq_empty_iff) (Realization EmptyEquality.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds.eq_empty_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds.EmptyEquality.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨EmptyEquality.arena⟩
  objectArena := .source ⟨EmptyEquality.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source EmptyEquality.arena ⟨EmptyEquality.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize EmptyEquality.signature (fun _ _ c => c ∅) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The weight of the empty set in the equality case `2 ^ N * c ∅ = 1`, as a function of the
weights. -/
namespace Uniform

abbrev signature : Signature where
  Params := ℕ
  State N := Finset (Fin N) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ c => c ∅) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, ∑ S, c S = 1 →
    (∀ A, 0 ≤ mixture c 1 (signFlip A)) →
      1 ≤ 2 ^ N * c ∅ ∧ (2 ^ N * r.readout () N c = 1 ↔ ∀ S, c S = 1 / 2 ^ N)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := (h (N := 0) (c := fun _ => 1) (by rw [Fintype.sum_subsingleton _ ∅])
    (fun A => by rw [mixture_zero]; norm_num)).2.2 fun _ => by norm_num
  norm_num [constant, realize] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨0, fun _ => 1, fun _ => 0, ?_⟩
  change (1 : ℝ) ≠ 0
  norm_num

def source_registration : Registration arena (type_of% @one_le_two_pow_mul_empty) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@one_le_two_pow_mul_empty, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Uniform

def one_le_two_pow_mul_empty_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@one_le_two_pow_mul_empty) (Realization Uniform.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds.one_le_two_pow_mul_empty_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds.Uniform.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Uniform.arena⟩
  objectArena := .source ⟨Uniform.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Uniform.arena ⟨Uniform.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Uniform.signature (fun _ _ c => c ∅) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The weighted size `N / 2`, as a function of the number of cells. -/
namespace MeanSize

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ N => (N : ℝ) / 2) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (1 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, (∀ a, ∑ S with a ∈ S, c S = 1 / 2) →
    ∑ S, c S * S.card = r.readout () () N

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := h (N := 0) (c := fun _ => 0) (fun a => a.elim0)
  norm_num [constant, realize] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 0, 1, ?_⟩
  change ((0 : ℕ) : ℝ) / 2 ≠ ((1 : ℕ) : ℝ) / 2
  norm_num

def source_registration : Registration arena (type_of% @sum_mul_card) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sum_mul_card, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end MeanSize

def sum_mul_card_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sum_mul_card) (Realization MeanSize.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds.sum_mul_card_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds.MeanSize.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨MeanSize.arena⟩
  objectArena := .source ⟨MeanSize.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source MeanSize.arena ⟨MeanSize.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize MeanSize.signature (fun _ _ N => (N : ℝ) / 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The right side of the flip value of a pair, as a function of the second cell. -/
namespace PairFlip

abbrev signature : Signature where
  Params := Σ N : ℕ, Σ _ : Finset (Fin N) → ℝ, Fin N
  State p := Fin p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p b => ∑ S, p.2.1 S - 2 * ∑ S with p.2.2 ∈ S, p.2.1 S -
    2 * ∑ S with b ∈ S, p.2.1 S + 4 * ∑ S with p.2.2 ∈ S ∧ b ∈ S, p.2.1 S) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (c : Finset (Fin N) → ℝ) {a b : Fin N}, a ≠ b →
    mixture c 1 (signFlip {a, b}) = r.readout () ⟨N, c, a⟩ b

/-- The weight one on the empty set has the value one everywhere. -/
private theorem mixture_empty (x y : Fin 2 → unitary ℍ[ℝ]) :
    mixture (fun S : Finset (Fin 2) => if S = ∅ then (1 : ℝ) else 0) x y = 1 := by
  simp [mixture]

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := h (fun S : Finset (Fin 2) => if S = ∅ then (1 : ℝ) else 0)
    (show (0 : Fin 2) ≠ 1 by decide)
  rw [mixture_empty] at h0
  norm_num [constant, realize] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨2, fun S => if S = {1} then 1 else 0, 0⟩, 0, 1, fun h => ?_⟩
  change ∑ S : Finset (Fin 2), (if S = {1} then (1 : ℝ) else 0) -
      2 * ∑ S : Finset (Fin 2) with 0 ∈ S, (if S = {1} then (1 : ℝ) else 0) -
      2 * ∑ S : Finset (Fin 2) with 0 ∈ S, (if S = {1} then (1 : ℝ) else 0) +
      4 * ∑ S : Finset (Fin 2) with 0 ∈ S ∧ 0 ∈ S, (if S = {1} then (1 : ℝ) else 0) =
    ∑ S : Finset (Fin 2), (if S = {1} then (1 : ℝ) else 0) -
      2 * ∑ S : Finset (Fin 2) with 0 ∈ S, (if S = {1} then (1 : ℝ) else 0) -
      2 * ∑ S : Finset (Fin 2) with 1 ∈ S, (if S = {1} then (1 : ℝ) else 0) +
      4 * ∑ S : Finset (Fin 2) with 0 ∈ S ∧ 1 ∈ S, (if S = {1} then (1 : ℝ) else 0) at h
  norm_num [Finset.sum_ite_eq'] at h

def source_registration : Registration arena (type_of% @mixture_one_flip_pair) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mixture_one_flip_pair, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end PairFlip

def mixture_one_flip_pair_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@mixture_one_flip_pair) (Realization PairFlip.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds.mixture_one_flip_pair_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds.PairFlip.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨PairFlip.arena⟩
  objectArena := .source ⟨PairFlip.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source PairFlip.arena ⟨PairFlip.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize PairFlip.signature (fun _ p b => ∑ S, p.2.1 S - 2 * ∑ S with p.2.2 ∈ S, p.2.1 S -
    2 * ∑ S with b ∈ S, p.2.1 S + 4 * ∑ S with p.2.2 ∈ S ∧ b ∈ S, p.2.1 S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The number of cells that twice the size of some set of positive weight exceeds. -/
namespace LargeSet

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ N => N) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 4) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, IsFairLaw c → 0 < N →
    (∀ A, 0 ≤ mixture c 1 (signFlip A)) → ∃ S, 0 < c S ∧ r.readout () () N < 2 * S.card

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨S, -, hS⟩ := h fair_half (by norm_num) flip_half_nonneg
  have hS1 : S.card ≤ 1 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 1)
  change 4 < 2 * S.card at hS
  omega

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨(), 0, 1, by decide⟩

def source_registration : Registration arena (type_of% @exists_lt_two_mul_card) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_lt_two_mul_card, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end LargeSet

def exists_lt_two_mul_card_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_lt_two_mul_card) (Realization LargeSet.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds.exists_lt_two_mul_card_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds.LargeSet.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨LargeSet.arena⟩
  objectArena := .source ⟨LargeSet.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source LargeSet.arena ⟨LargeSet.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize LargeSet.signature (fun _ _ N => N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The total weight of a fair law, as a function of the weights. -/
namespace TotalWeight

abbrev signature : Signature where
  Params := ℕ
  State N := Finset (Fin N) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ c => ∑ S, c S) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, IsFairLaw c → ∀ _a : Fin N, r.readout () N c = 1

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := h fair_half 0
  norm_num [constant, realize] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨0, fun _ => 1, fun _ => 0, ?_⟩
  change ∑ _S : Finset (Fin 0), (1 : ℝ) ≠ ∑ _S : Finset (Fin 0), (0 : ℝ)
  rw [Fintype.sum_subsingleton _ ∅, Fintype.sum_subsingleton _ ∅]
  norm_num

def source_registration : Registration arena (type_of% @sum_eq_one) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sum_eq_one, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end TotalWeight

def sum_eq_one_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sum_eq_one) (Realization TotalWeight.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds.sum_eq_one_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds.TotalWeight.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨TotalWeight.arena⟩
  objectArena := .source ⟨TotalWeight.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source TotalWeight.arena ⟨TotalWeight.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize TotalWeight.signature (fun _ _ c => ∑ S, c S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The positive weight of the empty set, as a function of the weights. -/
namespace EmptyPositive

abbrev signature : Signature where
  Params := ℕ
  State N := Finset (Fin N) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ c => c ∅) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, ∑ S, c S = 1 →
    (∀ A, 0 ≤ mixture c 1 (signFlip A)) → 0 < r.readout () N c

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (0 : ℝ) < 0 := h (sum_eq_one fair_half 0) flip_half_nonneg
  exact lt_irrefl _ h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨0, fun _ => 1, fun _ => 0, ?_⟩
  change (1 : ℝ) ≠ 0
  norm_num

def source_registration : Registration arena (type_of% @empty_pos) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@empty_pos, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end EmptyPositive

def empty_pos_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@empty_pos) (Realization EmptyPositive.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds.empty_pos_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds.EmptyPositive.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨EmptyPositive.arena⟩
  objectArena := .source ⟨EmptyPositive.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source EmptyPositive.arena ⟨EmptyPositive.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize EmptyPositive.signature (fun _ _ c => c ∅) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds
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
  options := #[] }

end

end Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds
