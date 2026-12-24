import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingWindowGap
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection
import Reg.Support.DependentFamily

/-! Source-bound audits of the gap above the rank bound outside the windows `2 ^ k - 3 ≤ N ≤ 2 ^ k`.

The audited observation is the improved bound
`1 + 2 ^ (N - 1) * rankFactor N + 4 ^ (N / 2 + 1)`, as a function of the number `N` of cells, in
the bound on the rank of a fair law and in the bound on the dimension of a feature map. Each
rejected law replaces it by the constant `5 ^ 9 + 1` and fails on the product reading of nine
cells, whose least feature rank is `5 ^ 9`. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWindowGap

open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWindowGap
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection
open _root_.D5.S3.Quantum.AURICOmega.Products.QuaternionProductFeatureRank (productReading)
open _root_.D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Quaternion InnerProductSpace symmDiff Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-- The product reading of nine cells is a nonnegative marginal reading. -/
private theorem product_facts :
    IsMarginalReading (productReading 9) ∧ ∀ x y, 0 ≤ productReading 9 x y :=
  ⟨isMarginalReading_productReading 9,
    fun _ _ => Finset.prod_nonneg fun _ _ => quaternionModel.kappa_nonneg _ _⟩

/-- Nine cells lie outside all windows. -/
private theorem outside_nine : ¬ ∃ k, 2 ≤ k ∧ 2 ^ k ≤ 9 + 3 ∧ 9 ≤ 2 ^ k := by
  rintro ⟨k, -, h1, h2⟩
  rcases le_or_gt k 3 with hk | hk
  · have := Nat.pow_le_pow_right (n := 2) (by norm_num) hk
    omega
  · have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 4 ≤ k from hk)
    omega

/-! The improved bound, as a function of the number of cells, on the rank of a fair law. -/
namespace RankGap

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
  realize signature (fun _ _ N => 1 + 2 ^ (N - 1) * rankFactor N + 4 ^ (N / 2 + 1)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 5 ^ 9 + 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 1 ≤ N → ¬ (∃ k, 2 ≤ k ∧ 2 ^ k ≤ N + 3 ∧ N ≤ 2 ^ k) →
    ∀ {c : Finset (Fin N) → ℝ}, IsFairLaw c → (∀ A, 0 ≤ mixture c 1 (signFlip A)) →
      r.readout () () N ≤ ∑ S with 0 < c S, 4 ^ S.card

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨c, ⟨hc, hm⟩, -⟩ := (isMarginalReading_iff _).mp product_facts.1
  have hf : ∀ A, 0 ≤ mixture c 1 (signFlip A) := fun A => hm ▸ product_facts.2 1 (signFlip A)
  have h1 := h (by norm_num) outside_nine hc hf
  obtain ⟨φ, hφ⟩ := (_root_.D5.S3.Quantum.AURICOmega.Products.QuaternionProductFeatureRank.least_feature_rank 9).1
  have h2 := (least_feature_rank hc.nonneg).2 ⟨φ, fun x y => hm ▸ hφ x y⟩
  exact absurd ((show 5 ^ 9 + 1 ≤ _ from h1).trans h2) (by norm_num)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨(), 1, 2, by decide⟩

def source_registration : Registration arena (type_of% @rank_add_gap_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_add_gap_le, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end RankGap

def rank_add_gap_le_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rank_add_gap_le) (Realization RankGap.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWindowGap.rank_add_gap_le_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWindowGap.RankGap.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨RankGap.arena⟩
  objectArena := .source ⟨RankGap.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source RankGap.arena ⟨RankGap.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize RankGap.signature (fun _ _ N => 1 + 2 ^ (N - 1) * rankFactor N + 4 ^ (N / 2 + 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingWindowGap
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

/-! The improved bound, as a function of the number of cells, on the dimension of a feature map. -/
namespace DimensionGap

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
  realize signature (fun _ _ N => 1 + 2 ^ (N - 1) * rankFactor N + 4 ^ (N / 2 + 1)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 5 ^ 9 + 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 1 ≤ N → ¬ (∃ k, 2 ≤ k ∧ 2 ^ k ≤ N + 3 ∧ N ≤ 2 ^ k) →
    ∀ {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ}, IsMarginalReading κ →
      (∀ x y, 0 ≤ κ x y) → ∀ {d : ℕ} {φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin d)},
        (∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ) → r.readout () () N ≤ d

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨φ, hφ⟩ := (_root_.D5.S3.Quantum.AURICOmega.Products.QuaternionProductFeatureRank.least_feature_rank 9).1
  have h1 := h (by norm_num) outside_nine product_facts.1 product_facts.2 hφ
  exact absurd (show 5 ^ 9 + 1 ≤ 5 ^ 9 from h1) (by norm_num)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨(), 1, 2, by decide⟩

def source_registration : Registration arena (type_of% @rank_add_gap_le_dim) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_add_gap_le_dim, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end DimensionGap

def rank_add_gap_le_dim_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rank_add_gap_le_dim) (Realization DimensionGap.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWindowGap.rank_add_gap_le_dim_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWindowGap.DimensionGap.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨DimensionGap.arena⟩
  objectArena := .source ⟨DimensionGap.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source DimensionGap.arena ⟨DimensionGap.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize DimensionGap.signature (fun _ _ N => 1 + 2 ^ (N - 1) * rankFactor N + 4 ^ (N / 2 + 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingWindowGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWindowGap
