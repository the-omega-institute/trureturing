import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers
import Reg.Support.DependentFamily

/-! Source-bound audits of the feature rank, product, tensor and two-point members of the
mixtures of independent-cell readings.

The audited observations are the mass `μ (-1, 1)` in the hypothesis for positive integrals, as a
function of the measure; the least feature dimension
`if μ (-1, 1) = 0 then 1 + 4 ^ N else 5 ^ N`; the mass `μ (-1, 1)` in the condition for the
tensor reading, as a function of the measure; the reading that is compared with the product
reading, as a function of the measure; the two-point law, as a function of its parameter, in the
condition to be carried by `[-1, 1]`; and the parameter `ε` of the iterated two-cell rule given
by the two-point law. Each rejected law replaces the observation by a constant. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers

open _root_.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings
open _root_.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers
open _root_.D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading
open _root_.D5.S3.Quantum.AURICOmega.Products.TensorReadingFeatureRank (tensorReading)
open _root_.D5.S3.Quantum.AURICOmega.Products.QuaternionProductFeatureRank (productReading)
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open _root_.D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open MeasureTheory
open scoped Quaternion InnerProductSpace NNReal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-- The single-cell reading of the unit quaternions `1` and `-1` is zero. -/
private theorem kappa_one_neg_one : quaternionModel.kappa 1 (-1) = 0 := by
  change (1 + ⟪((1 : unitary ℍ[ℝ]) : ℍ[ℝ]), ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ])⟫_ℝ) / 2 = 0
  rw [Unitary.coe_neg, inner_neg_right, OneMemClass.coe_one, real_inner_self_eq_norm_sq, norm_one]
  norm_num

/-- The two-point law has mean zero. -/
private theorem integral_id_twoPointLaw (ε : ℝ≥0) : ∫ q, q ∂twoPointLaw ε = 0 := by
  have h := exchangeableReading_one_signFlip (twoPointLaw ε) (N := 1) {0}
  simp only [Finset.card_singleton, pow_one] at h
  rw [← h, exchangeableReading_twoPointLaw]
  simp [iteratedReading, twoCellRule, signFlip, kappa_one_neg_one]

/-! The mass of the open interval in the hypothesis for positive integrals, as a function of the
measure. -/
namespace WeightPos

abbrev signature : Signature where
  Params := Unit
  State _ := Measure ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ENNReal
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ μ => μ (Set.Ioo (-1) 1)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {μ : Measure ℝ} [IsFiniteMeasure μ], (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) →
    0 < r.readout () () μ → ∀ a b : ℕ, 0 < ∫ q, ((1 + q) / 2) ^ a * ((1 - q) / 2) ^ b ∂μ

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : 0 < ∫ q, ((1 + q) / 2) ^ 0 * ((1 - q) / 2) ^ 1 ∂Measure.dirac (1 : ℝ) :=
    h ((ae_dirac_iff measurableSet_Icc).2 (by norm_num)) one_pos 0 1
  norm_num [integral_dirac] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), Measure.dirac 0, Measure.dirac 1, ?_⟩
  change Measure.dirac (0 : ℝ) (Set.Ioo (-1) 1) ≠ Measure.dirac (1 : ℝ) (Set.Ioo (-1) 1)
  rw [Measure.dirac_apply_of_mem (by norm_num),
    Measure.dirac_apply' _ measurableSet_Ioo, Set.indicator_of_notMem (by norm_num)]
  exact one_ne_zero

def source : Registration arena (type_of% @integral_weight_pos) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@integral_weight_pos, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end WeightPos

def integral_weight_pos_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@integral_weight_pos) (Realization WeightPos.signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers.WeightPos.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers.WeightPos.source
  realizationSource := none
  generated := false
  arena := .source ⟨WeightPos.arena⟩
  objectArena := .source ⟨WeightPos.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source WeightPos.arena ⟨WeightPos.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize WeightPos.signature
    (fun _ _ μ => μ (Set.Ioo (-1) 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The least feature dimension, as a function of the measure. -/
namespace Rank

abbrev signature : Signature where
  Params := ℕ
  State _ := Measure ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ N μ => if μ (Set.Ioo (-1) 1) = 0 then 1 + 4 ^ N else 5 ^ N) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ], (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) →
    ∫ q, q ∂μ = 0 → 1 ≤ N →
      IsLeast {r : ℕ | ∃ φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r),
        ∀ x y, exchangeableReading μ N x y = ⟪φ x, φ y⟫_ℝ} (r.readout () N μ)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have hs : ∀ᵐ q ∂Measure.dirac (0 : ℝ), q ∈ Set.Icc (-1 : ℝ) 1 :=
    (ae_dirac_iff measurableSet_Icc).2 (by norm_num)
  have hm : ∫ q, q ∂Measure.dirac (0 : ℝ) = 0 := by simp [integral_dirac]
  have h1 := (exchangeableReading_least_feature_rank (N := 1) hs hm le_rfl).unique
    (h hs hm le_rfl)
  rw [Measure.dirac_apply_of_mem (by norm_num)] at h1
  norm_num [constant, realize] at h1

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨2, Measure.dirac 0, Measure.dirac 1, fun h => ?_⟩
  have h' : (if Measure.dirac (0 : ℝ) (Set.Ioo (-1) 1) = 0 then 1 + 4 ^ 2 else 5 ^ 2) =
      (if Measure.dirac (1 : ℝ) (Set.Ioo (-1) 1) = 0 then 1 + 4 ^ 2 else 5 ^ 2) := h
  rw [Measure.dirac_apply_of_mem (by norm_num),
    Measure.dirac_apply' _ measurableSet_Ioo, Set.indicator_of_notMem (by norm_num)] at h'
  norm_num at h'

def source_registration : Registration arena (type_of% @exchangeableReading_least_feature_rank) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exchangeableReading_least_feature_rank, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Rank

def exchangeableReading_least_feature_rank_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exchangeableReading_least_feature_rank) (Realization Rank.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers.exchangeableReading_least_feature_rank_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers.Rank.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Rank.arena⟩
  objectArena := .source ⟨Rank.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Rank.arena ⟨Rank.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Rank.signature (fun _ N μ => if μ (Set.Ioo (-1) 1) = 0 then 1 + 4 ^ N else 5 ^ N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The mass of the open interval in the condition for the tensor reading, as a function of the
measure. -/
namespace Tensor

abbrev signature : Signature where
  Params := Unit
  State _ := Measure ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ENNReal
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ μ => μ (Set.Ioo (-1) 1)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ], (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) →
    ∫ q, q ∂μ = 0 → (exchangeableReading μ N = tensorReading N ↔ N ≤ 1 ∨ r.readout () () μ = 0)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have hs : ∀ᵐ q ∂Measure.dirac (0 : ℝ), q ∈ Set.Icc (-1 : ℝ) 1 :=
    (ae_dirac_iff measurableSet_Icc).2 (by norm_num)
  have hm : ∫ q, q ∂Measure.dirac (0 : ℝ) = 0 := by simp [integral_dirac]
  have h0 := (exchangeableReading_eq_tensorReading_iff (N := 2) hs hm).1
    ((h hs hm).2 (Or.inr rfl))
  rw [Measure.dirac_apply_of_mem (by norm_num)] at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), Measure.dirac 0, Measure.dirac 1, ?_⟩
  change Measure.dirac (0 : ℝ) (Set.Ioo (-1) 1) ≠ Measure.dirac (1 : ℝ) (Set.Ioo (-1) 1)
  rw [Measure.dirac_apply_of_mem (by norm_num),
    Measure.dirac_apply' _ measurableSet_Ioo, Set.indicator_of_notMem (by norm_num)]
  exact one_ne_zero

def source_registration : Registration arena (type_of% @exchangeableReading_eq_tensorReading_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exchangeableReading_eq_tensorReading_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Tensor

def exchangeableReading_eq_tensorReading_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exchangeableReading_eq_tensorReading_iff) (Realization Tensor.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers.exchangeableReading_eq_tensorReading_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers.Tensor.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Tensor.arena⟩
  objectArena := .source ⟨Tensor.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Tensor.arena ⟨Tensor.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Tensor.signature (fun _ _ μ => μ (Set.Ioo (-1) 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }


/-! The reading that is compared with the product reading, as a function of the measure. -/
namespace Product

abbrev signature : Signature where
  Params := ℕ
  State _ := Measure ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ N := (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ N μ => exchangeableReading μ N) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ], (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) →
    ∫ q, q ∂μ = 0 → (r.readout () N μ = productReading N ↔ N ≤ 1 ∨ ∀ᵐ q ∂μ, q = 0)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have hs := (ae_mem_Icc_twoPointLaw_iff 1).2 le_rfl
  have h0 := (h (N := 0) hs (integral_id_twoPointLaw 1)).2 (Or.inl zero_le_one)
  have h1 : (0 : ℝ) = productReading 0 1 1 := congrFun (congrFun h0 1) 1
  simp [productReading] at h1

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨1, Measure.dirac 0, Measure.dirac 1, fun h => ?_⟩
  have h' : exchangeableReading (Measure.dirac 0) 1 1 (signFlip {0}) =
      exchangeableReading (Measure.dirac 1) 1 1 (signFlip {0}) := congrFun (congrFun h 1) _
  rw [exchangeableReading_one_signFlip, exchangeableReading_one_signFlip] at h'
  simp [integral_dirac] at h'

def source_registration : Registration arena (type_of% @exchangeableReading_eq_productReading_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exchangeableReading_eq_productReading_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Product

def exchangeableReading_eq_productReading_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exchangeableReading_eq_productReading_iff) (Realization Product.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers.exchangeableReading_eq_productReading_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers.Product.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Product.arena⟩
  objectArena := .source ⟨Product.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Product.arena ⟨Product.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Product.signature (fun _ N μ => exchangeableReading μ N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }


/-! The two-point law, as a function of its parameter. -/
namespace Support

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ≥0
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Measure ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ ε => twoPointLaw ε) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ ε : ℝ≥0, (∀ᵐ q ∂(r.readout () () ε), q ∈ Set.Icc (-1 : ℝ) 1) ↔ ε ≤ 1

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (2 : ℝ≥0) ≤ 1 := (h 2).1 (by simp [constant, realize])
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 0, 2, fun h => ?_⟩
  have h' : twoPointLaw 0 = twoPointLaw 2 := h
  have h0 := (ae_mem_Icc_twoPointLaw_iff 2).1 (h' ▸ (ae_mem_Icc_twoPointLaw_iff 0).2 zero_le_one)
  norm_num at h0

def source_registration : Registration arena (type_of% @ae_mem_Icc_twoPointLaw_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ae_mem_Icc_twoPointLaw_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Support

def ae_mem_Icc_twoPointLaw_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@ae_mem_Icc_twoPointLaw_iff) (Realization Support.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers.ae_mem_Icc_twoPointLaw_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers.Support.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Support.arena⟩
  objectArena := .source ⟨Support.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Support.arena ⟨Support.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Support.signature (fun _ _ ε => twoPointLaw ε) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }


/-! The parameter of the iterated two-cell rule given by the two-point law. -/
namespace TwoPoint

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ≥0
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ ε => (ε : ℝ)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (ε : ℝ≥0) (N : ℕ), exchangeableReading (twoPointLaw ε) N = iteratedReading (r.readout () () ε) N

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : exchangeableReading (twoPointLaw 1) 2 = iteratedReading 0 2 := h 1 2
  rw [exchangeableReading_twoPointLaw] at h0
  have h1 := congrFun (congrFun h0 1) (signFlip Finset.univ)
  simp [iteratedReading, twoCellRule, signFlip, kappa_one_neg_one] at h1

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 0, 1, fun h => ?_⟩
  have h' : ((0 : ℝ≥0) : ℝ) = ((1 : ℝ≥0) : ℝ) := h
  norm_num at h'

def source_registration : Registration arena (type_of% @exchangeableReading_twoPointLaw) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exchangeableReading_twoPointLaw, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end TwoPoint

def exchangeableReading_twoPointLaw_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exchangeableReading_twoPointLaw) (Realization TwoPoint.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers.exchangeableReading_twoPointLaw_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers.TwoPoint.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨TwoPoint.arena⟩
  objectArena := .source ⟨TwoPoint.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source TwoPoint.arena ⟨TwoPoint.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize TwoPoint.signature (fun _ _ ε => (ε : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers
