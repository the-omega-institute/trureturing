import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection
import Reg.Support.DependentFamily

/-! Source-bound audits of the lower bound on the rank of a fair law.

The audited observation is the bound `1 + 2 ^ (N - 1) * rankFactor N`, as a function of the
number `N` of cells, in the bound on the rank of a fair law and in the bound on the dimension of
a feature map of a nonnegative marginal reading. Each rejected law replaces the observation by
the constant `6` and fails on the product reading of one cell, whose least feature rank is `5`. -/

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
open scoped Quaternion InnerProductSpace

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

end

end Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
