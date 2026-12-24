import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers
import Reg.Support.UniverseSingleReadout

/-! Source-bound audits of what the two-cell member of a consistent family of marginal readings
decides.

Each audited observation is a term of the source statement, as a function of one of its
variables, and each rejected law replaces it by a constant. The observations are the value at two
flipped cells in the bounds, in the comparisons with the product reading and the tensor reading,
in the rigidity statement and in the comparison of least dimensions, the least feature dimension
of a member, and the feature dimension of the code law. The counterexamples use the readings of
the point mass at `0` and the iterated two-cell rules with parameters `1 / 2` and `1`, whose
values at two flipped cells are `0`, `1 / 2` and `1`. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers

open _root_.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers
open _root_.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
open _root_.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingMembers
open _root_.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings
open _root_.D5.S3.Quantum.AURICOmega.Products.IteratedTwoCellReading
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
  (rankFactor rank_lower_bound_dim)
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
noncomputable section

/-- A family of functions of two configurations, one for every number of cells. -/
abbrev Family := (N : ℕ) → (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ

/-- The readings of the point mass at `0`. -/
def zeroFamily : Family := exchangeableReading (Measure.dirac 0)

/-- The readings of the point mass at `0` form a consistent family. -/
private theorem zero_consistent : IsConsistentFamily zeroFamily :=
  (isConsistentFamily_exchangeableReading_iff
    ((ae_dirac_iff measurableSet_Icc).2 (by norm_num))).2 ⟨by simp, by simp [integral_dirac]⟩

/-- The readings of the point mass at `0` have the value zero at two flipped cells. -/
private theorem zero_two : flipValue zeroFamily 2 = 0 := by
  rw [flipValue, zeroFamily, exchangeableReading_one_signFlip, integral_dirac, Finset.card_univ,
    Fintype.card_fin]
  norm_num

/-- The iterated two-cell rule with parameter `ε ≤ 1` is a consistent family. -/
private theorem iterated_consistent (ε : ℝ≥0) (h1 : ε ≤ 1) :
    IsConsistentFamily (iteratedReading ε) := by
  have hμ := (ae_mem_Icc_twoPointLaw_iff ε).2 h1
  have h : iteratedReading ε = exchangeableReading (twoPointLaw ε) :=
    funext fun N => (exchangeableReading_twoPointLaw ε N).symm
  have hM := (forall_isMarginalReading_iteratedReading_iff ε).2
    ⟨ε.coe_nonneg, by exact_mod_cast h1⟩ 1
  rw [h, isConsistentFamily_exchangeableReading_iff hμ]
  rw [h, isMarginalReading_exchangeableReading_iff hμ] at hM
  exact hM.resolve_left one_ne_zero

/-- The iterated two-cell rule with parameter `ε` has the value `ε` at two flipped cells. -/
private theorem iterated_two (ε : ℝ≥0) : flipValue (iteratedReading ε) 2 = ε := by
  have hk : quaternionModel.kappa (1 : unitary ℍ[ℝ]) (-1) = 0 := by
    change (1 + ⟪((1 : unitary ℍ[ℝ]) : ℍ[ℝ]), ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ])⟫_ℝ) / 2 = 0
    norm_num [Unitary.coe_neg, inner_neg_right, real_inner_self_eq_norm_sq]
  have hε : (1 : ℝ) + ε ≠ 0 := by positivity
  rw [flipValue, iteratedReading_eq_div (by linarith [ε.coe_nonneg])]
  simp only [signFlip, Finset.mem_univ, ite_true, Pi.one_apply, hk, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, div_eq_iff hε]
  ring

/-! The value at two flipped cells in the lower bound, as a function of the family. -/
namespace Bounds

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => Family) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ f => flipValue f 2) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {f : Family}, IsConsistentFamily f →
    0 ≤ r.readout () () f ∧ flipValue f 2 ≤ 1

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (0 : ℝ) ≤ -1 := (h zero_consistent).1
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), zeroFamily, iteratedReading (1 : ℝ≥0), fun h => ?_⟩
  have h' : flipValue zeroFamily 2 = flipValue (iteratedReading (1 : ℝ≥0)) 2 := h
  rw [zero_two, iterated_two] at h'
  norm_num at h'

def source : Registration arena (type_of% @flipValue_two_bounds) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@flipValue_two_bounds, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end Bounds

def flipValue_two_bounds_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@flipValue_two_bounds)
      (Realization Bounds.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers.Bounds.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers.Bounds.source
  realizationSource := none
  generated := false
  arena := .source ⟨Bounds.arena⟩
  objectArena := .source ⟨Bounds.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Bounds.arena ⟨Bounds.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Bounds.signature (fun _ _ f => flipValue f 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The value at two flipped cells in the comparison with the product reading. -/
namespace Product

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => Family) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ f => flipValue f 2) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {f : Family}, IsConsistentFamily f →
    (f N = productReading N ↔ N ≤ 1 ∨ r.readout () () f = 0)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have hf := iterated_consistent 1 le_rfl
  have h0 := (member_eq_productReading_iff (N := 2) hf).1 ((h hf).2 (Or.inr rfl))
  rw [iterated_two] at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), zeroFamily, iteratedReading (1 : ℝ≥0), fun h => ?_⟩
  have h' : flipValue zeroFamily 2 = flipValue (iteratedReading (1 : ℝ≥0)) 2 := h
  rw [zero_two, iterated_two] at h'
  norm_num at h'

def source : Registration arena (type_of% @member_eq_productReading_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@member_eq_productReading_iff, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end Product

def member_eq_productReading_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@member_eq_productReading_iff)
      (Realization Product.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers.Product.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers.Product.source
  realizationSource := none
  generated := false
  arena := .source ⟨Product.arena⟩
  objectArena := .source ⟨Product.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Product.arena ⟨Product.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Product.signature (fun _ _ f => flipValue f 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The value at two flipped cells in the comparison with the tensor reading. -/
namespace Tensor

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => Family) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ f => flipValue f 2) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {f : Family}, IsConsistentFamily f →
    (f N = tensorReading N ↔ N ≤ 1 ∨ r.readout () () f = 1)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := (member_eq_tensorReading_iff (N := 2) zero_consistent).1
    ((h zero_consistent).2 (Or.inr rfl))
  rw [zero_two] at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), zeroFamily, iteratedReading (1 : ℝ≥0), fun h => ?_⟩
  have h' : flipValue zeroFamily 2 = flipValue (iteratedReading (1 : ℝ≥0)) 2 := h
  rw [zero_two, iterated_two] at h'
  norm_num at h'

def source : Registration arena (type_of% @member_eq_tensorReading_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@member_eq_tensorReading_iff, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end Tensor

def member_eq_tensorReading_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@member_eq_tensorReading_iff)
      (Realization Tensor.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers.Tensor.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers.Tensor.source
  realizationSource := none
  generated := false
  arena := .source ⟨Tensor.arena⟩
  objectArena := .source ⟨Tensor.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Tensor.arena ⟨Tensor.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Tensor.signature (fun _ _ f => flipValue f 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The value at two flipped cells in the rigidity statement. -/
namespace Rigidity

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => Family) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ f => flipValue f 2) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {f : Family}, IsConsistentFamily f → List.TFAE [
    ∀ g, IsConsistentFamily g → g 2 = f 2 → g N = f N,
    ∀ g, IsConsistentFamily g → (∀ (M : ℕ) (x y : Fin M → unitary ℍ[ℝ]), 0 ≤ g M x y) →
      g 2 = f 2 → g N = f N,
    N ≤ 2 ∨ r.readout () () f = 0 ∨ flipValue f 2 = 1]

theorem rejected : ¬ arena.Law constant := by
  intro h
  have hf := iterated_consistent (1 / 2) (by norm_num)
  have h0 := ((tfae_determined_by_two (N := 3) hf).out 1 3).1
    (((h hf).out 1 3).2 (Or.inr (Or.inl rfl)))
  rw [iterated_two] at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), zeroFamily, iteratedReading (1 : ℝ≥0), fun h => ?_⟩
  have h' : flipValue zeroFamily 2 = flipValue (iteratedReading (1 : ℝ≥0)) 2 := h
  rw [zero_two, iterated_two] at h'
  norm_num at h'

def source : Registration arena (type_of% @tfae_determined_by_two) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tfae_determined_by_two, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end Rigidity

def tfae_determined_by_two_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@tfae_determined_by_two)
      (Realization Rigidity.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers.Rigidity.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers.Rigidity.source
  realizationSource := none
  generated := false
  arena := .source ⟨Rigidity.arena⟩
  objectArena := .source ⟨Rigidity.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Rigidity.arena ⟨Rigidity.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Rigidity.signature (fun _ _ f => flipValue f 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "fn", "arg", "arg",
        "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The least feature dimension of a member, as a function of the family. -/
namespace LeastRank

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature ℕ
    (fun _ => Family) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ N f => if flipValue f 2 = 1 then 1 + 4 ^ N else 5 ^ N)
    (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {f : Family}, IsConsistentFamily f → 1 ≤ N →
    IsLeast {d : ℕ | ∃ φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin d),
      ∀ x y, f N x y = ⟪φ x, φ y⟫_ℝ} (r.readout () N f)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (if flipValue zeroFamily 2 = 1 then 1 + 4 ^ 1 else 5 ^ 1) = 0 :=
    (member_least_feature_rank zero_consistent le_rfl).unique (h zero_consistent le_rfl)
  split_ifs at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨2, zeroFamily, iteratedReading (1 : ℝ≥0), fun h => ?_⟩
  have h' : (if flipValue zeroFamily 2 = 1 then 1 + 4 ^ 2 else 5 ^ 2) =
      if flipValue (iteratedReading (1 : ℝ≥0)) 2 = 1 then 1 + 4 ^ 2 else 5 ^ 2 := h
  rw [zero_two, iterated_two] at h'
  norm_num at h'

def source : Registration arena (type_of% @member_least_feature_rank) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@member_least_feature_rank, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end LeastRank

def member_least_feature_rank_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@member_least_feature_rank)
      (Realization LeastRank.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers.LeastRank.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers.LeastRank.source
  realizationSource := none
  generated := false
  arena := .source ⟨LeastRank.arena⟩
  objectArena := .source ⟨LeastRank.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source LeastRank.arena ⟨LeastRank.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize LeastRank.signature
    (fun _ N f => if flipValue f 2 = 1 then 1 + 4 ^ N else 5 ^ N)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers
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
  options := #[]

/-! The feature dimension of the code law, as a function of the number of cells. -/
namespace CodeRank

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ N => 17 + 2 * 4 ^ (N - 1)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 3 ≤ N →
    ∃ κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ,
      IsMarginalReading κ ∧ (∀ x y, 0 ≤ κ x y) ∧
      IsLeast {d : ℕ | ∃ φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin d),
        ∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ} (r.readout () () N) ∧
      ∀ f, IsConsistentFamily f → ∀ (d : ℕ)
        (φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin d)),
        (∀ x y, f N x y = ⟪φ x, φ y⟫_ℝ) → 17 + 2 * 4 ^ (N - 1) < d

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨κ, hκ, h0, ⟨⟨φ, hφ⟩, -⟩, -⟩ := h (N := 3) le_rfl
  have hr : 1 + 2 ^ (3 - 1) * rankFactor 3 ≤ 0 :=
    rank_lower_bound_dim (by norm_num) hκ h0 hφ
  omega

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), 1, 2, fun h => ?_⟩
  have h' : 17 + 2 * 4 ^ (1 - 1) = 17 + 2 * 4 ^ (2 - 1) := h
  norm_num at h'

def source : Registration arena (type_of% @exists_marginalReading_rank_lt) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_marginalReading_rank_lt, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end CodeRank

def exists_marginalReading_rank_lt_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_marginalReading_rank_lt)
      (Realization CodeRank.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers.CodeRank.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers.CodeRank.source
  realizationSource := none
  generated := false
  arena := .source ⟨CodeRank.arena⟩
  objectArena := .source ⟨CodeRank.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source CodeRank.arena ⟨CodeRank.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize CodeRank.signature
    (fun _ _ N => 17 + 2 * 4 ^ (N - 1))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The value at two flipped cells in the comparison of least dimensions. -/
namespace Optimal

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => Family) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ f => flipValue f 2) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {f : Family}, IsConsistentFamily f →
    (N ≤ 2 → ∀ x y, 0 ≤ f N x y) ∧
      ((∀ κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ,
        IsMarginalReading κ → (∀ x y, 0 ≤ κ x y) →
          ∀ (d : ℕ) (φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin d)),
            (∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ) →
              ∃ d' ≤ d, ∃ ψ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin d'),
                ∀ x y, f N x y = ⟪ψ x, ψ y⟫_ℝ) ↔
        N = 1 ∨ N = 2 ∧ r.readout () () f = 1)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := (member_least_rank_iff (N := 2) zero_consistent).2.1
    ((h zero_consistent).2.2 (Or.inr ⟨rfl, rfl⟩))
  rw [zero_two] at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), zeroFamily, iteratedReading (1 : ℝ≥0), fun h => ?_⟩
  have h' : flipValue zeroFamily 2 = flipValue (iteratedReading (1 : ℝ≥0)) 2 := h
  rw [zero_two, iterated_two] at h'
  norm_num at h'

def source : Registration arena (type_of% @member_least_rank_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@member_least_rank_iff, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end Optimal

def member_least_rank_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@member_least_rank_iff)
      (Realization Optimal.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers.Optimal.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers.Optimal.source
  realizationSource := none
  generated := false
  arena := .source ⟨Optimal.arena⟩
  objectArena := .source ⟨Optimal.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Optimal.arena ⟨Optimal.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Optimal.signature (fun _ _ f => flipValue f 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyMembers
