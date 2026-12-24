import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection
import Reg.Support.DependentFamily

/-! Source-bound audits of the lower bound on the rank of a fair law and of its equality case.

The audited observation is the bound `1 + 2 ^ (N - 1) * rankFactor N`, as a function of the
number `N` of cells, in the bound on the rank of a fair law, in the bound on the dimension of a
feature map of a nonnegative marginal reading and in the equality case of the rank bound. In the
two bounds the rejected law replaces the observation by the constant `6` and fails on the product
reading of one cell, whose least feature rank is `5`. In the equality case it replaces the
observation by the constant `25` and fails on the uniform law on all four sets of two cells,
whose rank is `25`, whose code has `4` members and for which `N + 2 = 4` is not `2 * 4`.

Two further statements are audited with the constant `0`, which fails for one cell: the value
`-rankFactor N` of the comparison polynomial at zero, and the bound inside the exact formula for
the excess of the rank, both as a function of `N`. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound

open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection
open _root_.D5.S3.Quantum.AURICOmega.Products.QuaternionProductFeatureRank (productReading)
open _root_.D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws
open scoped Quaternion InnerProductSpace symmDiff

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-- The product reading of one cell is a nonnegative marginal reading. -/
private theorem product_facts :
    IsMarginalReading (productReading 1) ∧ ∀ x y, 0 ≤ productReading 1 x y :=
  ⟨isMarginalReading_productReading 1,
    fun _ _ => Finset.prod_nonneg fun _ _ => quaternionModel.kappa_nonneg _ _⟩

/-! The bound, as a function of the number of cells, in the bound on the rank of a fair law. -/
namespace RankBound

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
  realize signature (fun _ _ N => 1 + 2 ^ (N - 1) * rankFactor N) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 6) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 1 ≤ N → ∀ {c : Finset (Fin N) → ℝ}, IsFairLaw c → (∀ S, c S ≤ c ∅) →
    0 ≤ mixture c 1 (signFlip Finset.univ) → r.readout () () N ≤ ∑ S with 0 < c S, 4 ^ S.card

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨c, ⟨hc, hm⟩, -⟩ := (isMarginalReading_iff _).mp product_facts.1
  have hf : ∀ A, 0 ≤ mixture c 1 (signFlip A) := fun A => hm ▸ product_facts.2 1 (signFlip A)
  have h6 := h le_rfl hc (le_empty hf) (hf _)
  obtain ⟨φ, hφ⟩ := (_root_.D5.S3.Quantum.AURICOmega.Products.QuaternionProductFeatureRank.least_feature_rank 1).1
  have h5 := (least_feature_rank hc.nonneg).2 ⟨φ, fun x y => hm ▸ hφ x y⟩
  change (6 : ℕ) ≤ ∑ S with 0 < c S, 4 ^ S.card at h6
  omega

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨(), 1, 2, by decide⟩

def source_registration : Registration arena (type_of% @rank_lower_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_lower_bound, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end RankBound

def rank_lower_bound_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rank_lower_bound) (Realization RankBound.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound.rank_lower_bound_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound.RankBound.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨RankBound.arena⟩
  objectArena := .source ⟨RankBound.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source RankBound.arena ⟨RankBound.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize RankBound.signature (fun _ _ N => 1 + 2 ^ (N - 1) * rankFactor N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The bound, as a function of the number of cells, on the dimension of a feature map. -/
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
  realize signature (fun _ _ N => 1 + 2 ^ (N - 1) * rankFactor N) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 6) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 1 ≤ N →
    ∀ {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ}, IsMarginalReading κ →
      (∀ x y, 0 ≤ κ x y) → ∀ {d : ℕ} {φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin d)},
        (∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ) → r.readout () () N ≤ d

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨φ, hφ⟩ := (_root_.D5.S3.Quantum.AURICOmega.Products.QuaternionProductFeatureRank.least_feature_rank 1).1
  have h6 := h le_rfl product_facts.1 product_facts.2 hφ
  change 6 ≤ 5 ^ 1 at h6
  exact absurd h6 (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨(), 1, 2, by decide⟩

def source_registration : Registration arena (type_of% @rank_lower_bound_dim) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_lower_bound_dim, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end DimensionBound

def rank_lower_bound_dim_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rank_lower_bound_dim) (Realization DimensionBound.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound.rank_lower_bound_dim_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound.DimensionBound.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨DimensionBound.arena⟩
  objectArena := .source ⟨DimensionBound.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source DimensionBound.arena ⟨DimensionBound.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize DimensionBound.signature (fun _ _ N => 1 + 2 ^ (N - 1) * rankFactor N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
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

/-! The bound, as a function of the number of cells, in the equality case of the rank bound. -/
namespace EqualityBound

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
  realize signature (fun _ _ N => 1 + 2 ^ (N - 1) * rankFactor N) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 25) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 1 ≤ N → ∀ {c : Finset (Fin N) → ℝ}, IsFairLaw c →
    (∀ A, 0 ≤ mixture c 1 (signFlip A)) → ∑ S with 0 < c S, 4 ^ S.card = r.readout () () N →
    ∃ K : Finset (Finset (Fin N)), ∃ k, ∅ ∈ K ∧ (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) ∧
      c = codeLaw K ∧ K.card = 2 ^ k ∧
      (N % 4 = 0 ∨ N % 4 = 1 → mixture c 1 (signFlip Finset.univ) = 0) ∧
      ((N % 4 = 0 → N = 2 ^ k) ∧ (N % 4 = 1 → N + 3 = 2 ^ (k + 1)) ∧
        (N % 4 = 2 → N + 2 = 2 ^ (k + 1)) ∧ (N % 4 = 3 → N + 1 = 2 ^ k)) ∧
      ∀ S ∈ K, S ≠ ∅ →
        (N % 4 = 0 → 2 * (S.card : ℤ) = N + 1 - (-1) ^ S.card) ∧
        (N % 4 = 1 → 2 * (S.card : ℤ) = N + 2 + (-1) ^ S.card) ∧
        (N % 4 = 2 → 2 * S.card = N + 2) ∧ (N % 4 = 3 → 2 * S.card = N + 1)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have hcl : ∀ S ∈ (Finset.univ : Finset (Finset (Fin 2))), ∀ T ∈ Finset.univ, S ∆ T ∈ Finset.univ :=
    fun _ _ _ _ => Finset.mem_univ _
  have hc : IsFairLaw (codeLaw (Finset.univ : Finset (Finset (Fin 2)))) :=
    (isFairLaw_codeLaw_iff hcl).2 fun a => ⟨{a}, Finset.mem_univ _, Finset.mem_singleton_self a⟩
  have hf : ∀ A, 0 ≤ mixture (codeLaw (Finset.univ : Finset (Finset (Fin 2)))) 1 (signFlip A) := by
    intro A
    rw [mixture_one_flip_codeLaw (Finset.mem_univ _) hcl]
    split_ifs <;> norm_num
  have hr : ∑ S with 0 < codeLaw (Finset.univ : Finset (Finset (Fin 2))) S, 4 ^ S.card = 25 := by
    rw [rank_codeLaw]
    decide
  obtain ⟨K, k, hK0, -, hcK, hk, -, ⟨-, -, h2, -⟩, -⟩ := h (N := 2) (by norm_num) hc hf hr
  have h0 := congrFun hcK ∅
  simp only [codeLaw, Finset.mem_univ, hK0, ↓reduceIte, Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin] at h0
  have hcard : K.card = 4 := by
    have hpos : (0 : ℝ) < K.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨∅, hK0⟩)
    field_simp at h0
    have h4 : K.card = 2 ^ 2 := by exact_mod_cast h0
    simpa using h4
  have e := h2 (by norm_num)
  rw [pow_succ, ← hk, hcard] at e
  omega

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨(), 1, 2, by decide⟩

def source_registration : Registration arena (type_of% @eq_rank_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eq_rank_bound, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end EqualityBound

def eq_rank_bound_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@eq_rank_bound) (Realization EqualityBound.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound.eq_rank_bound_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound.EqualityBound.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨EqualityBound.arena⟩
  objectArena := .source ⟨EqualityBound.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source EqualityBound.arena ⟨EqualityBound.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize EqualityBound.signature (fun _ _ N => 1 + 2 ^ (N - 1) * rankFactor N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The value `-rankFactor N` of the comparison polynomial at zero, as a function of `N`. -/
namespace PolynomialZero

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ N => -(rankFactor N : ℤ)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 1 ≤ N → dualPoly N 0 = r.readout () () N

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : dualPoly 1 0 = 0 := h le_rfl
  exact absurd h0 (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 0, 1, ?_⟩
  change -(rankFactor 0 : ℤ) ≠ -(rankFactor 1 : ℤ)
  decide

def source_registration : Registration arena (type_of% @dualPoly_zero) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dualPoly_zero, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end PolynomialZero

def dualPoly_zero_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@dualPoly_zero) (Realization PolynomialZero.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound.dualPoly_zero_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound.PolynomialZero.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨PolynomialZero.arena⟩
  objectArena := .source ⟨PolynomialZero.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source PolynomialZero.arena ⟨PolynomialZero.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize PolynomialZero.signature (fun _ _ N => -(rankFactor N : ℤ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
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

/-! The bound in the exact formula for the excess of the rank, as a function of `N`. -/
namespace ExcessIdentity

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
  realize signature (fun _ _ N => 1 + 2 ^ (N - 1) * rankFactor N) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 1 ≤ N → ∀ {c : Finset (Fin N) → ℝ}, IsFairLaw c →
    c ∅ * ((∑ S with 0 < c S, 4 ^ S.card : ℕ) : ℝ) =
      c ∅ * ((r.readout () () N : ℕ) : ℝ) +
        2 ^ (N - 1) * parityWeight N * mixture c 1 (signFlip Finset.univ) +
        ∑ S with 0 < c S ∧ S ≠ ∅,
          (4 ^ S.card * c ∅ - 2 ^ (N - 1) * dualPoly N S.card * c S)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have hcl : ∀ S ∈ (Finset.univ : Finset (Finset (Fin 1))), ∀ T ∈ Finset.univ, S ∆ T ∈ Finset.univ :=
    fun _ _ _ _ => Finset.mem_univ _
  have hc : IsFairLaw (codeLaw (Finset.univ : Finset (Finset (Fin 1)))) :=
    (isFairLaw_codeLaw_iff hcl).2 fun a => ⟨{a}, Finset.mem_univ _, Finset.mem_singleton_self a⟩
  have h0 : 0 < codeLaw (Finset.univ : Finset (Finset (Fin 1))) ∅ := by simp [codeLaw]
  have h1 := (h le_rfl hc).symm.trans (empty_mul_rank_eq le_rfl hc)
  have h2 := mul_left_cancel₀ h0.ne' (add_right_cancel (add_right_cancel h1))
  have h3 : (0 : ℕ) = 1 + 2 ^ (1 - 1) * rankFactor 1 := Nat.cast_injective h2
  exact absurd h3 (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨(), 1, 2, by decide⟩

def source_registration : Registration arena (type_of% @empty_mul_rank_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@empty_mul_rank_eq, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end ExcessIdentity

def empty_mul_rank_eq_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@empty_mul_rank_eq) (Realization ExcessIdentity.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound.empty_mul_rank_eq_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound.ExcessIdentity.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨ExcessIdentity.arena⟩
  objectArena := .source ⟨ExcessIdentity.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ExcessIdentity.arena ⟨ExcessIdentity.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ExcessIdentity.signature (fun _ _ N => 1 + 2 ^ (N - 1) * rankFactor N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
