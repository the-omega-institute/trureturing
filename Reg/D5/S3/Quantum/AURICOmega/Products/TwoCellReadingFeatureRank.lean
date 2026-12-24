import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.TwoCellReadingFeatureRank
import Reg.Support.DependentFamily

/-! Source-bound audits of the positive semidefiniteness range, the
twenty-five-dimensional feature map and the least feature rank of the two-cell reading.

The audited observations are the range condition `-1 ≤ ε ∧ ε ≤ 1` of the Gram criterion, the
lower range hypothesis `-1 ≤ ε` of the feature map, and the least rank as a function of `ε`.
Each rejected law replaces the observation by a constant, which fails at one parameter. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReadingFeatureRank

open _root_.D5.S3.Quantum.AURICOmega.Products.TwoCellReadingFeatureRank
open _root_.D5.S3.Quantum.AURICOmega.Products.TwoCellReading
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Quaternion InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-- A feature map makes every finite Gram form of the reading nonnegative. -/
private theorem gram_nonneg_of_feature {ε : ℝ} {r : ℕ}
    (φ : unitary ℍ[ℝ] × unitary ℍ[ℝ] → EuclideanSpace ℝ (Fin r)) (hφ : ∀ x y, reading ε x y = ⟪φ x, φ y⟫_ℝ)
    (n : ℕ) (x : Fin n → unitary ℍ[ℝ] × unitary ℍ[ℝ]) (c : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * reading ε (x i) (x j) := by
  have h := real_inner_self_nonneg (x := ∑ i, c i • φ (x i))
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [hφ, real_inner_comm (φ (x i))]
  ring

/-! The range condition of the Gram criterion. -/
namespace GramRange

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ ε => -1 ≤ ε ∧ ε ≤ 1) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => True) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ ε : ℝ,
    (∀ (n : ℕ) (x : Fin n → unitary ℍ[ℝ] × unitary ℍ[ℝ]) (c : Fin n → ℝ),
      0 ≤ ∑ i, ∑ j, c i * c j * reading ε (x i) (x j)) ↔ r.readout () () ε

theorem rejected : ¬ arena.Law constant := by
  intro h
  have hp := (h 2).2 trivial
  have h2 := (gram_nonneg_iff 2).1 hp
  norm_num at h2

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 0, 2, fun h => ?_⟩
  have h' : (-1 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1) = (-1 ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ 1) := h
  have h2 := cast h' (by norm_num)
  norm_num at h2

def source_registration : Registration arena (type_of% @gram_nonneg_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@gram_nonneg_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end GramRange

def gram_nonneg_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@gram_nonneg_iff) (Realization GramRange.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReadingFeatureRank.gram_nonneg_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReadingFeatureRank.GramRange.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨GramRange.arena⟩
  objectArena := .source ⟨GramRange.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source GramRange.arena ⟨GramRange.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize GramRange.signature (fun _ _ ε => -1 ≤ ε ∧ ε ≤ 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.TwoCellReadingFeatureRank
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The lower range hypothesis of the twenty-five-dimensional feature map. -/
namespace FeatureRange

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ ε => -1 ≤ ε) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => True) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {ε : ℝ}, r.readout () () ε → ε ≤ 1 →
    ∃ φ : unitary ℍ[ℝ] × unitary ℍ[ℝ] → EuclideanSpace ℝ (Fin 25), ∀ x y, reading ε x y = ⟪φ x, φ y⟫_ℝ

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨φ, hφ⟩ := h (ε := -2) trivial (by norm_num)
  have h2 := (gram_nonneg_iff (-2)).1 (gram_nonneg_of_feature φ hφ)
  norm_num at h2

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 0, -2, fun h => ?_⟩
  have h' : (-1 ≤ (0 : ℝ)) = (-1 ≤ (-2 : ℝ)) := h
  have h2 := cast h' (by norm_num)
  norm_num at h2

def source_registration : Registration arena (type_of% @exists_feature_twentyFive) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_feature_twentyFive, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end FeatureRange

def exists_feature_twentyFive_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_feature_twentyFive) (Realization FeatureRange.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReadingFeatureRank.exists_feature_twentyFive_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReadingFeatureRank.FeatureRange.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨FeatureRange.arena⟩
  objectArena := .source ⟨FeatureRange.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FeatureRange.arena ⟨FeatureRange.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FeatureRange.signature (fun _ _ ε => -1 ≤ ε) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.TwoCellReadingFeatureRank
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "domain"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The least feature rank as a function of the weight. -/
namespace LeastRank

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ ε => if ε = -1 then 8 else if ε = 1 then 17 else 25) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 25) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {ε : ℝ}, -1 ≤ ε → ε ≤ 1 →
    IsLeast {d : ℕ | ∃ φ : unitary ℍ[ℝ] × unitary ℍ[ℝ] → EuclideanSpace ℝ (Fin d), ∀ x y, reading ε x y = ⟪φ x, φ y⟫_ℝ} (r.readout () () ε)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h1 := least_feature_rank (ε := 1) (by norm_num) le_rfl
  have h2 : (if (1 : ℝ) = -1 then 8 else if (1 : ℝ) = 1 then 17 else 25 : ℕ) = 25 :=
    h1.unique (h (ε := 1) (by norm_num) le_rfl)
  norm_num at h2

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), (0 : ℝ), 1, fun h => ?_⟩
  have h' : (if (0 : ℝ) = -1 then 8 else if (0 : ℝ) = 1 then 17 else 25 : ℕ) =
      (if (1 : ℝ) = -1 then 8 else if (1 : ℝ) = 1 then 17 else 25 : ℕ) := h
  norm_num at h'

def source_registration : Registration arena (type_of% @least_feature_rank) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@least_feature_rank, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end LeastRank

def least_feature_rank_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@least_feature_rank) (Realization LeastRank.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReadingFeatureRank.least_feature_rank_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReadingFeatureRank.LeastRank.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨LeastRank.arena⟩
  objectArena := .source ⟨LeastRank.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source LeastRank.arena ⟨LeastRank.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize LeastRank.signature (fun _ _ ε => if ε = -1 then 8 else if ε = 1 then 17 else 25) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.TwoCellReadingFeatureRank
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

end Reg.D5.S3.Quantum.AURICOmega.Products.TwoCellReadingFeatureRank
