import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank
import Reg.Support.DependentFamily

/-! Source-bound audits of the least feature rank of nonnegative marginal readings.

The audited observations are: the weight of the empty set, as a function of the weights, in the
bound `c S ≤ c ∅` and in its equality case; the condition that all weights equal `2 ^ (-N)`, as a
function of the weights; the value `N / 2` of the weighted size, as a function of `N`; the
right side of the flip value of a pair, as a function of the weights; the threshold `N` that
some set of positive weight exceeds in twice its size; the least feature rank
`∑ S with 0 < c S, 4 ^ |S|`, as a function of the weights, in the bound by a set of positive
weight and in the two-cell and three-cell characterizations; the condition `N = 2 ∨ N = 3`, as a
function of `N`, in the equality case of the general bound and in the characterization of the
cell numbers where the bound is the least dimension; the bound `1 + 16 * C(N, 2)`, as a function
of `N`, on the dimension of a feature map; and the statement that the reading is the tensor
reading, respectively the even reading, as a function of the reading. Each rejected law replaces
the observation by a constant and fails on zero, one, two or three cells. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank

open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank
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

/-- For two or three cells there is a fair law with nonnegative flip values whose least feature
rank is `1 + 16 * C(N, 2)`. -/
private theorem exists_law {N : ℕ} (hN : N = 2 ∨ N = 3) :
    ∃ c : Finset (Fin N) → ℝ, IsFairLaw c ∧ (∀ A, 0 ≤ mixture c 1 (signFlip A)) ∧
      ∑ S with 0 < c S, 4 ^ S.card = 1 + 16 * N.choose 2 := by
  have hN0 : 0 < N := by omega
  obtain ⟨⟨κ, hκ, h0, φ, hφ⟩, -⟩ := (isLeast_feature_dim_iff hN0).2 hN
  obtain ⟨c, ⟨hc, rfl⟩, -⟩ := (isMarginalReading_iff κ).mp hκ
  have hf : ∀ A, 0 ≤ mixture c 1 (signFlip A) := fun A => h0 1 (signFlip A)
  exact ⟨c, hc, hf, le_antisymm ((least_feature_rank hc.nonneg).2 ⟨φ, hφ⟩)
    (one_add_sixteen_mul_choose_le hc hN0 hf).1⟩

/-- The value of the tensor reading of two cells at the configuration of ones and itself. -/
private theorem tensorReading_two_one : tensorReading 2 1 1 = 1 := by
  simp [tensorReading]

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
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.le_empty_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.EmptyBound.source_registration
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
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank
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
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.eq_empty_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.EmptyEquality.source_registration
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
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank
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

/-! The condition that every weight is `2 ^ (-N)`, as a function of the weights. -/
namespace Uniform

abbrev signature : Signature where
  Params := ℕ
  State N := Finset (Fin N) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ N c => ∀ S, c S = 1 / 2 ^ N) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, ∑ S, c S = 1 →
    (∀ A, 0 ≤ mixture c 1 (signFlip A)) →
      1 ≤ 2 ^ N * c ∅ ∧ (2 ^ N * c ∅ = 1 ↔ r.readout () N c)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := ((h (N := 0) (c := fun _ => 1) (by rw [Fintype.sum_subsingleton _ ∅])
    (fun A => by rw [mixture_zero]; norm_num)).2).1 (by norm_num)
  exact h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨0, fun _ => 1, fun _ => 0, fun h => ?_⟩
  have h' : (∀ S : Finset (Fin 0), (1 : ℝ) = 1 / 2 ^ 0) =
      (∀ S : Finset (Fin 0), (0 : ℝ) = 1 / 2 ^ 0) := h
  have h0 := cast h' (fun _ => by norm_num) ∅
  norm_num at h0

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
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.one_le_two_pow_mul_empty_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.Uniform.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Uniform.arena⟩
  objectArena := .source ⟨Uniform.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Uniform.arena ⟨Uniform.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Uniform.signature (fun _ N c => ∀ S, c S = 1 / 2 ^ N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg"]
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
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.sum_mul_card_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.MeanSize.source_registration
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
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank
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

/-! The right side of the flip value of a pair, as a function of the weights. -/
namespace PairFlip

/-- The number of cells and the two cells. -/
abbrev Params := Σ N : ℕ, Fin N × Fin N

abbrev signature : Signature where
  Params := Params
  State p := Finset (Fin p.1) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p c => ∑ S, c S - 2 * ∑ S with p.2.1 ∈ S, c S -
    2 * ∑ S with p.2.2 ∈ S, c S + 4 * ∑ S with p.2.1 ∈ S ∧ p.2.2 ∈ S, c S) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (c : Finset (Fin N) → ℝ) {a b : Fin N}, a ≠ b →
    mixture c 1 (signFlip {a, b}) = r.readout () ⟨N, a, b⟩ c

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
  refine ⟨⟨2, 0, 1⟩, fun S => if S = ∅ then 1 else 0, fun _ => 0, fun h => ?_⟩
  have hab : (0 : Fin 2) ≠ 1 := by decide
  have h1 := mixture_one_flip_pair (fun S : Finset (Fin 2) => if S = ∅ then (1 : ℝ) else 0) hab
  have h2 := mixture_one_flip_pair (fun _ : Finset (Fin 2) => (0 : ℝ)) hab
  rw [mixture_empty] at h1
  have h3 : mixture (fun _ : Finset (Fin 2) => (0 : ℝ)) 1 (signFlip {0, 1}) = 0 := by
    simp [mixture]
  have h4 : (1 : ℝ) = 0 := h1.trans (h.trans (h2.symm.trans h3))
  norm_num at h4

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
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.mixture_one_flip_pair_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.PairFlip.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨PairFlip.arena⟩
  objectArena := .source ⟨PairFlip.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source PairFlip.arena ⟨PairFlip.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize PairFlip.signature (fun _ p c => ∑ S, c S - 2 * ∑ S with p.2.1 ∈ S, c S -
    2 * ∑ S with p.2.2 ∈ S, c S + 4 * ∑ S with p.2.1 ∈ S ∧ p.2.2 ∈ S, c S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank
    definition := none
    coordinates := #[0,2,3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 1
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
  obtain ⟨c, hc, hf, -⟩ := exists_law (N := 2) (Or.inl rfl)
  obtain ⟨S, -, hS⟩ := h hc (by norm_num) hf
  have hS2 : S.card ≤ 2 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 2)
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
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.exists_lt_two_mul_card_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.LargeSet.source_registration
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
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank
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

/-! The least feature rank, as a function of the weights, in the bound by a set of positive
weight. -/
namespace RankBySet

abbrev signature : Signature where
  Params := ℕ
  State N := Finset (Fin N) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ c => ∑ S with 0 < c S, 4 ^ S.card) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, IsFairLaw c →
    (∀ A, 0 ≤ mixture c 1 (signFlip A)) → ∀ {T : Finset (Fin N)}, T.Nonempty → 0 < c T →
      1 + 4 ^ T.card + 16 * (N.choose 2 - T.card.choose 2) ≤ r.readout () N c

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨c, hc, hf, -⟩ := exists_law (N := 2) (Or.inl rfl)
  obtain ⟨T, hcT, hT⟩ := exists_lt_two_mul_card hc (by norm_num) hf
  have h0 := h hc hf (Finset.card_pos.mp (by omega)) hcT
  change _ ≤ 0 at h0
  simp at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨1, fun _ => 1, fun _ => 0, fun h => ?_⟩
  have h' : (∑ S : Finset (Fin 1) with (0 : ℝ) < 1, 4 ^ S.card) =
      ∑ S : Finset (Fin 1) with (0 : ℝ) < 0, 4 ^ S.card := h
  simp only [zero_lt_one, Finset.filter_true, lt_self_iff_false, Finset.filter_false,
    Finset.sum_empty] at h'
  exact absurd h' (by decide)

def source_registration : Registration arena (type_of% @add_sixteen_mul_choose_sub_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@add_sixteen_mul_choose_sub_le, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end RankBySet

def add_sixteen_mul_choose_sub_le_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@add_sixteen_mul_choose_sub_le) (Realization RankBySet.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.add_sixteen_mul_choose_sub_le_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.RankBySet.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨RankBySet.arena⟩
  objectArena := .source ⟨RankBySet.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source RankBySet.arena ⟨RankBySet.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize RankBySet.signature (fun _ _ c => ∑ S with 0 < c S, 4 ^ S.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The cell numbers allowed by equality in the general bound, as a function of `N`. -/
namespace EqualityCells

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ N => N = 2 ∨ N = 3) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, IsFairLaw c → 0 < N →
    (∀ A, 0 ≤ mixture c 1 (signFlip A)) →
      1 + 16 * N.choose 2 ≤ ∑ S with 0 < c S, 4 ^ S.card ∧
        (∑ S with 0 < c S, 4 ^ S.card = 1 + 16 * N.choose 2 → r.readout () () N)

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨c, hc, hf, hr⟩ := exists_law (N := 2) (Or.inl rfl)
  exact (h hc (by norm_num) hf).2 hr

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 2, 1, fun h => ?_⟩
  have h' : (2 = 2 ∨ 2 = 3) = (1 = 2 ∨ 1 = 3) := h
  have h1 := cast h' (Or.inl rfl)
  omega

def source_registration : Registration arena (type_of% @one_add_sixteen_mul_choose_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@one_add_sixteen_mul_choose_le, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end EqualityCells

def one_add_sixteen_mul_choose_le_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@one_add_sixteen_mul_choose_le) (Realization EqualityCells.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.one_add_sixteen_mul_choose_le_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.EqualityCells.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨EqualityCells.arena⟩
  objectArena := .source ⟨EqualityCells.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source EqualityCells.arena ⟨EqualityCells.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize EqualityCells.signature (fun _ _ N => N = 2 ∨ N = 3) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The least feature rank of a law on two cells, as a function of the weights. -/
namespace RankTwo

abbrev signature : Signature where
  Params := Unit
  State _ := Finset (Fin 2) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ c => ∑ S with 0 < c S, 4 ^ S.card) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {c : Finset (Fin 2) → ℝ}, IsFairLaw c → (∀ A, 0 ≤ mixture c 1 (signFlip A)) →
    (r.readout () () c = 17 ↔ c = fun S => if Even S.card then 1 / 2 else 0)

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨c, hc, hf, hr⟩ := exists_law (N := 2) (Or.inl rfl)
  have h0 := (h hc hf).2 ((rank_eq_seventeen_iff hc hf).1 (hr.trans (by decide)))
  change 0 = 17 at h0
  exact absurd h0 (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), fun _ => 1, fun _ => 0, fun h => ?_⟩
  have h' : (∑ S : Finset (Fin 2) with (0 : ℝ) < 1, 4 ^ S.card) =
      ∑ S : Finset (Fin 2) with (0 : ℝ) < 0, 4 ^ S.card := h
  simp only [zero_lt_one, Finset.filter_true, lt_self_iff_false, Finset.filter_false,
    Finset.sum_empty] at h'
  exact absurd h' (by decide)

def source_registration : Registration arena (type_of% @rank_eq_seventeen_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_eq_seventeen_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end RankTwo

def rank_eq_seventeen_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rank_eq_seventeen_iff) (Realization RankTwo.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.rank_eq_seventeen_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.RankTwo.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨RankTwo.arena⟩
  objectArena := .source ⟨RankTwo.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source RankTwo.arena ⟨RankTwo.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize RankTwo.signature (fun _ _ c => ∑ S with 0 < c S, 4 ^ S.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The least feature rank of a law on three cells, as a function of the weights. -/
namespace RankThree

abbrev signature : Signature where
  Params := Unit
  State _ := Finset (Fin 3) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ c => ∑ S with 0 < c S, 4 ^ S.card) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {c : Finset (Fin 3) → ℝ}, IsFairLaw c → (∀ A, 0 ≤ mixture c 1 (signFlip A)) →
    (r.readout () () c = 49 ↔ c = fun S => if Even S.card then 1 / 4 else 0)

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨c, hc, hf, hr⟩ := exists_law (N := 3) (Or.inr rfl)
  have h0 := (h hc hf).2 ((rank_eq_fortyNine_iff hc hf).1 (hr.trans (by decide)))
  change 0 = 49 at h0
  exact absurd h0 (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), fun _ => 1, fun _ => 0, fun h => ?_⟩
  have h' : (∑ S : Finset (Fin 3) with (0 : ℝ) < 1, 4 ^ S.card) =
      ∑ S : Finset (Fin 3) with (0 : ℝ) < 0, 4 ^ S.card := h
  simp only [zero_lt_one, Finset.filter_true, lt_self_iff_false, Finset.filter_false,
    Finset.sum_empty] at h'
  exact absurd h' (by decide)

def source_registration : Registration arena (type_of% @rank_eq_fortyNine_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_eq_fortyNine_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end RankThree

def rank_eq_fortyNine_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rank_eq_fortyNine_iff) (Realization RankThree.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.rank_eq_fortyNine_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.RankThree.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨RankThree.arena⟩
  objectArena := .source ⟨RankThree.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source RankThree.arena ⟨RankThree.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize RankThree.signature (fun _ _ c => ∑ S with 0 < c S, 4 ^ S.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The bound on the dimension of a feature map, as a function of the number of cells. -/
namespace DimensionBound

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
  realize signature (fun _ _ N => 1 + 16 * N.choose 2) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 18) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 0 < N →
    ∀ {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ}, IsMarginalReading κ →
      (∀ x y, 0 ≤ κ x y) → ∀ {d : ℕ} {φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin d)},
        (∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ) → r.readout () () N ≤ d

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨⟨κ, hκ, h0, φ, hφ⟩, -⟩ := (isLeast_feature_dim_iff (N := 2) (by norm_num)).2
    (Or.inl rfl)
  have h1 := h (by norm_num) hκ h0 hφ
  change 18 ≤ 1 + 16 * Nat.choose 2 2 at h1
  exact absurd h1 (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨(), 1, 2, by decide⟩

def source_registration : Registration arena (type_of% @one_add_sixteen_mul_choose_le_dim) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@one_add_sixteen_mul_choose_le_dim, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end DimensionBound

def one_add_sixteen_mul_choose_le_dim_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@one_add_sixteen_mul_choose_le_dim) (Realization DimensionBound.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.one_add_sixteen_mul_choose_le_dim_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.DimensionBound.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨DimensionBound.arena⟩
  objectArena := .source ⟨DimensionBound.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source DimensionBound.arena ⟨DimensionBound.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize DimensionBound.signature (fun _ _ N => 1 + 16 * N.choose 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The cell numbers where the bound is the least dimension, as a function of `N`. -/
namespace LeastCells

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ N => N = 2 ∨ N = 3) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => True) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 0 < N →
    (IsLeast {d : ℕ | ∃ κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ,
      IsMarginalReading κ ∧ (∀ x y, 0 ≤ κ x y) ∧
        ∃ φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin d), ∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ}
      (1 + 16 * N.choose 2) ↔ r.readout () () N)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h1 := (isLeast_feature_dim_iff (N := 1) (by norm_num)).1
    ((h (N := 1) (by norm_num)).2 trivial)
  omega

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 2, 1, fun h => ?_⟩
  have h' : (2 = 2 ∨ 2 = 3) = (1 = 2 ∨ 1 = 3) := h
  have h1 := cast h' (Or.inl rfl)
  omega

def source_registration : Registration arena (type_of% @isLeast_feature_dim_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isLeast_feature_dim_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end LeastCells

def isLeast_feature_dim_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@isLeast_feature_dim_iff) (Realization LeastCells.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.isLeast_feature_dim_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.LeastCells.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨LeastCells.arena⟩
  objectArena := .source ⟨LeastCells.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source LeastCells.arena ⟨LeastCells.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize LeastCells.signature (fun _ _ N => N = 2 ∨ N = 3) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The statement that a reading of two cells is the tensor reading, as a function of the
reading. -/
namespace TensorTwo

abbrev signature : Signature where
  Params := Unit
  State _ := (Fin 2 → unitary ℍ[ℝ]) → (Fin 2 → unitary ℍ[ℝ]) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ κ => κ = tensorReading 2) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {κ : (Fin 2 → unitary ℍ[ℝ]) → (Fin 2 → unitary ℍ[ℝ]) → ℝ}, IsMarginalReading κ →
    (∀ x y, 0 ≤ κ x y) →
      ((∃ φ : (Fin 2 → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin 17), ∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ) ↔
        r.readout () () κ)

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨⟨κ, hκ, h0, φ, hφ⟩, -⟩ := (isLeast_feature_dim_iff (N := 2) (by norm_num)).2
    (Or.inl rfl)
  exact (h hκ h0).1 ⟨φ, hφ⟩

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), tensorReading 2, fun _ _ => 0, fun h => ?_⟩
  have h' : (tensorReading 2 = tensorReading 2) = ((fun _ _ => (0 : ℝ)) = tensorReading 2) := h
  have h1 := congrFun (congrFun (cast h' rfl) 1) 1
  rw [tensorReading_two_one] at h1
  norm_num at h1

def source_registration : Registration arena (type_of% @exists_feature_seventeen_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_feature_seventeen_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end TensorTwo

def exists_feature_seventeen_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_feature_seventeen_iff) (Realization TensorTwo.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.exists_feature_seventeen_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.TensorTwo.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨TensorTwo.arena⟩
  objectArena := .source ⟨TensorTwo.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source TensorTwo.arena ⟨TensorTwo.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize TensorTwo.signature (fun _ _ κ => κ = tensorReading 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank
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

/-! The statement that a reading of three cells is the even reading, as a function of the
reading. -/
namespace EvenThree

abbrev signature : Signature where
  Params := Unit
  State _ := (Fin 3 → unitary ℍ[ℝ]) → (Fin 3 → unitary ℍ[ℝ]) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ κ => κ = fun x y =>
    (1 + ⟪(x 0 : ℍ[ℝ]), (y 0 : ℍ[ℝ])⟫_ℝ * ⟪(x 1 : ℍ[ℝ]), (y 1 : ℍ[ℝ])⟫_ℝ +
      ⟪(x 0 : ℍ[ℝ]), (y 0 : ℍ[ℝ])⟫_ℝ * ⟪(x 2 : ℍ[ℝ]), (y 2 : ℍ[ℝ])⟫_ℝ +
      ⟪(x 1 : ℍ[ℝ]), (y 1 : ℍ[ℝ])⟫_ℝ * ⟪(x 2 : ℍ[ℝ]), (y 2 : ℍ[ℝ])⟫_ℝ) / 4) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {κ : (Fin 3 → unitary ℍ[ℝ]) → (Fin 3 → unitary ℍ[ℝ]) → ℝ}, IsMarginalReading κ →
    (∀ x y, 0 ≤ κ x y) →
      ((∃ φ : (Fin 3 → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin 49), ∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ) ↔
        r.readout () () κ)

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨⟨κ, hκ, h0, φ, hφ⟩, -⟩ := (isLeast_feature_dim_iff (N := 3) (by norm_num)).2
    (Or.inr rfl)
  exact (h hκ h0).1 ⟨φ, hφ⟩

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), fun x y =>
    (1 + ⟪(x 0 : ℍ[ℝ]), (y 0 : ℍ[ℝ])⟫_ℝ * ⟪(x 1 : ℍ[ℝ]), (y 1 : ℍ[ℝ])⟫_ℝ +
      ⟪(x 0 : ℍ[ℝ]), (y 0 : ℍ[ℝ])⟫_ℝ * ⟪(x 2 : ℍ[ℝ]), (y 2 : ℍ[ℝ])⟫_ℝ +
      ⟪(x 1 : ℍ[ℝ]), (y 1 : ℍ[ℝ])⟫_ℝ * ⟪(x 2 : ℍ[ℝ]), (y 2 : ℍ[ℝ])⟫_ℝ) / 4,
    fun _ _ => 0, fun h => ?_⟩
  have h1 := congrFun (congrFun (cast h rfl).symm (1 : Fin 3 → unitary ℍ[ℝ]))
    (1 : Fin 3 → unitary ℍ[ℝ])
  simp at h1
  norm_num at h1

def source_registration : Registration arena (type_of% @exists_feature_fortyNine_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_feature_fortyNine_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end EvenThree

def exists_feature_fortyNine_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_feature_fortyNine_iff) (Realization EvenThree.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.exists_feature_fortyNine_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank.EvenThree.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨EvenThree.arena⟩
  objectArena := .source ⟨EvenThree.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source EvenThree.arena ⟨EvenThree.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize EvenThree.signature (fun _ _ κ => κ = fun x y =>
    (1 + ⟪(x 0 : ℍ[ℝ]), (y 0 : ℍ[ℝ])⟫_ℝ * ⟪(x 1 : ℍ[ℝ]), (y 1 : ℍ[ℝ])⟫_ℝ +
      ⟪(x 0 : ℍ[ℝ]), (y 0 : ℍ[ℝ])⟫_ℝ * ⟪(x 2 : ℍ[ℝ]), (y 2 : ℍ[ℝ])⟫_ℝ +
      ⟪(x 1 : ℍ[ℝ]), (y 1 : ℍ[ℝ])⟫_ℝ * ⟪(x 2 : ℍ[ℝ]), (y 2 : ℍ[ℝ])⟫_ℝ) / 4) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank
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

end

end Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank
