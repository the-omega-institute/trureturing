import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingTripleBound
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection
import Reg.Support.DependentFamily

/-! Source-bound audits of the gap above the rank bound for `N = 3 * 2 ^ p - 3` cells, `p ≥ 2`.

The audited observation is the improved bound
`1 + 2 ^ (N - 1) * rankFactor N + 2 ^ p * 2 ^ (N - 1)`, as a function of `p` for a given number `N`
of cells, in the bound on the rank of a fair law and in the bound on the dimension of a feature
map. Each rejected law replaces it by the constant `5 ^ 9 + 1` and fails for `p = 2` on the product
reading of nine cells, whose least feature rank is `5 ^ 9`. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingTripleBound

open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingTripleBound
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection
open _root_.D5.S3.Quantum.AURICOmega.Products.QuaternionProductFeatureRank (productReading)
open _root_.D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Quaternion InnerProductSpace Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-- The product reading of nine cells is a nonnegative marginal reading. -/
private theorem product_facts :
    IsMarginalReading (productReading 9) ∧ ∀ x y, 0 ≤ productReading 9 x y :=
  ⟨isMarginalReading_productReading 9,
    fun _ _ => Finset.prod_nonneg fun _ _ => quaternionModel.kappa_nonneg _ _⟩

/-! The improved bound, as a function of `p`, on the rank of a fair law. -/
namespace RankTriple

abbrev signature : Signature where
  Params := ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ N p => 1 + 2 ^ (N - 1) * rankFactor N + 2 ^ p * 2 ^ (N - 1))
    (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 5 ^ 9 + 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N p : ℕ}, 2 ≤ p → N = 3 * 2 ^ p - 3 → ∀ {c : Finset (Fin N) → ℝ},
    IsFairLaw c → (∀ A, 0 ≤ mixture c 1 (signFlip A)) →
      r.readout () N p ≤ ∑ S with 0 < c S, 4 ^ #S

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨c, ⟨hc, hm⟩, -⟩ := (isMarginalReading_iff _).mp product_facts.1
  have hf : ∀ A, 0 ≤ mixture c 1 (signFlip A) := fun A => hm ▸ product_facts.2 1 (signFlip A)
  have h1 := h (p := 2) le_rfl (by norm_num) hc hf
  obtain ⟨φ, hφ⟩ :=
    (_root_.D5.S3.Quantum.AURICOmega.Products.QuaternionProductFeatureRank.least_feature_rank 9).1
  have h2 := (least_feature_rank hc.nonneg).2 ⟨φ, fun x y => hm ▸ hφ x y⟩
  exact absurd ((show 5 ^ 9 + 1 ≤ _ from h1).trans h2) (by norm_num)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨1, 0, 1, by decide⟩

def source_registration : Registration arena (type_of% @rank_add_two_pow_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_add_two_pow_le, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end RankTriple

def rank_add_two_pow_le_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rank_add_two_pow_le) (Realization RankTriple.signature) Unit Unit := {
  unitName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingTripleBound.rank_add_two_pow_le_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingTripleBound.RankTriple.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨RankTriple.arena⟩
  objectArena := .source ⟨RankTriple.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source RankTriple.arena ⟨RankTriple.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize RankTriple.signature
    (fun _ N p => 1 + 2 ^ (N - 1) * rankFactor N + 2 ^ p * 2 ^ (N - 1))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingTripleBound
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The improved bound, as a function of `p`, on the dimension of a feature map. -/
namespace Dimension

abbrev signature : Signature where
  Params := ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ N p => 1 + 2 ^ (N - 1) * rankFactor N + 2 ^ p * 2 ^ (N - 1))
    (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 5 ^ 9 + 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N p : ℕ}, 2 ≤ p → N = 3 * 2 ^ p - 3 →
    ∀ {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ},
      IsMarginalReading κ → (∀ x y, 0 ≤ κ x y) →
      ∀ {d : ℕ} {φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin d)},
        (∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ) → r.readout () N p ≤ d

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨φ, hφ⟩ :=
    (_root_.D5.S3.Quantum.AURICOmega.Products.QuaternionProductFeatureRank.least_feature_rank 9).1
  have h1 := h (p := 2) le_rfl (by norm_num) product_facts.1 product_facts.2 hφ
  exact absurd (show 5 ^ 9 + 1 ≤ 5 ^ 9 from h1) (by norm_num)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨1, 0, 1, by decide⟩

def source_registration : Registration arena (type_of% @rank_add_two_pow_le_dim) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_add_two_pow_le_dim, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Dimension

def rank_add_two_pow_le_dim_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rank_add_two_pow_le_dim) (Realization Dimension.signature) Unit Unit := {
  unitName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingTripleBound.rank_add_two_pow_le_dim_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingTripleBound.Dimension.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Dimension.arena⟩
  objectArena := .source ⟨Dimension.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Dimension.arena ⟨Dimension.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Dimension.signature
    (fun _ N p => 1 + 2 ^ (N - 1) * rankFactor N + 2 ^ p * 2 ^ (N - 1))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingTripleBound
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingTripleBound
