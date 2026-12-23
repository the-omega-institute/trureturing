import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection
import Reg.Support.DependentFamily

/-! Source-bound audits of the least feature rank of nonnegative marginal readings of two and
three cells.

The audited observations are: the least feature rank `∑ S with 0 < c S, 4 ^ |S|`, as a function
of the weights, in the bound by a set of positive weight and in the two-cell and three-cell
characterizations; and the statement that the reading is the tensor reading, respectively the
even reading, as a function of the reading. Each rejected law replaces the observation by a
constant and fails on the product reading of one, two or three cells. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank

open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMinimalRank
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSelection
open _root_.D5.S3.Quantum.AURICOmega.Products.QuaternionProductFeatureRank (productReading)
open _root_.D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Quaternion InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-- The product reading of `N` cells is a nonnegative marginal reading. -/
private theorem product_facts (N : ℕ) :
    IsMarginalReading (productReading N) ∧ ∀ x y, 0 ≤ productReading N x y :=
  ⟨isMarginalReading_productReading N,
    fun _ _ => Finset.prod_nonneg fun _ _ => quaternionModel.kappa_nonneg _ _⟩

/-- The law of the product reading of `N` cells is a fair law with nonnegative flip values whose
least feature rank is at least `5 ^ N`. -/
private theorem product_law (N : ℕ) :
    ∃ c : Finset (Fin N) → ℝ, IsFairLaw c ∧ (∀ A, 0 ≤ mixture c 1 (signFlip A)) ∧
      5 ^ N ≤ ∑ S with 0 < c S, 4 ^ S.card := by
  obtain ⟨hκ, h0⟩ := product_facts N
  obtain ⟨c, ⟨hc, hm⟩, -⟩ := (isMarginalReading_iff _).mp hκ
  refine ⟨c, hc, fun A => hm ▸ h0 1 (signFlip A), ?_⟩
  obtain ⟨φ, hφ⟩ := (least_feature_rank hc.nonneg).1
  exact (_root_.D5.S3.Quantum.AURICOmega.Products.QuaternionProductFeatureRank.least_feature_rank N).2 ⟨φ, fun x y => hm ▸ hφ x y⟩

/-- The value of the tensor reading of two cells at the configuration of ones and itself. -/
private theorem tensorReading_two_one : tensorReading 2 1 1 = 1 := by
  simp [tensorReading]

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
  obtain ⟨c, hc, hf, -⟩ := product_law 1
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
  realize signature (fun _ _ _ => 17) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {c : Finset (Fin 2) → ℝ}, IsFairLaw c → (∀ A, 0 ≤ mixture c 1 (signFlip A)) →
    (r.readout () () c = 17 ↔ c = fun S => if Even S.card then 1 / 2 else 0)

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨c, hc, hf, hr⟩ := product_law 2
  have h17 := (rank_eq_seventeen_iff hc hf).2 ((h hc hf).1 rfl)
  omega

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
  realize signature (fun _ _ _ => 49) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {c : Finset (Fin 3) → ℝ}, IsFairLaw c → (∀ A, 0 ≤ mixture c 1 (signFlip A)) →
    (r.readout () () c = 49 ↔ c = fun S => if Even S.card then 1 / 4 else 0)

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨c, hc, hf, hr⟩ := product_law 3
  have h49 := (rank_eq_fortyNine_iff hc hf).2 ((h hc hf).1 rfl)
  omega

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
  realize signature (fun _ _ _ => True) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {κ : (Fin 2 → unitary ℍ[ℝ]) → (Fin 2 → unitary ℍ[ℝ]) → ℝ}, IsMarginalReading κ →
    (∀ x y, 0 ≤ κ x y) →
      ((∃ φ : (Fin 2 → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin 17), ∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ) ↔
        r.readout () () κ)

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨φ, hφ⟩ := (h (product_facts 2).1 (product_facts 2).2).2 trivial
  have h25 := (_root_.D5.S3.Quantum.AURICOmega.Products.QuaternionProductFeatureRank.least_feature_rank 2).2 ⟨φ, hφ⟩
  norm_num at h25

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
  realize signature (fun _ _ _ => True) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {κ : (Fin 3 → unitary ℍ[ℝ]) → (Fin 3 → unitary ℍ[ℝ]) → ℝ}, IsMarginalReading κ →
    (∀ x y, 0 ≤ κ x y) →
      ((∃ φ : (Fin 3 → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin 49), ∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ) ↔
        r.readout () () κ)

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨φ, hφ⟩ := (h (product_facts 3).1 (product_facts 3).2).2 trivial
  have h125 := (_root_.D5.S3.Quantum.AURICOmega.Products.QuaternionProductFeatureRank.least_feature_rank 3).2 ⟨φ, hφ⟩
  norm_num at h125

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
