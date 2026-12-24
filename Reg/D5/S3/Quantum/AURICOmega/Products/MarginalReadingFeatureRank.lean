import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank
import Reg.Support.DependentFamily

/-! Source-bound audit of the least feature dimension of a mixture of products of cell overlaps.

The audited observation is the least dimension `∑ S with 0 < c S, 4 ^ |S|`, as a function of the
number of cells and the nonnegative weights. The rejected law replaces it by the constant `1`,
which fails for one cell with both weights equal to one, where the least dimension is `5`. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank

open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Quaternion InnerProductSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-! The least feature dimension as a function of the weights. -/
namespace LeastRank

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
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, (∀ S, 0 ≤ c S) →
    IsLeast {d : ℕ | ∃ φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin d),
      ∀ x y, mixture c x y = ⟪φ x, φ y⟫_ℝ} (r.readout () N c)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h1 := least_feature_rank (N := 1) (c := fun _ => 1) fun _ => zero_le_one
  have h2 : (∑ S : Finset (Fin 1) with (0 : ℝ) < 1, 4 ^ S.card) = 1 :=
    h1.unique (h (N := 1) (c := fun _ => 1) fun _ => zero_le_one)
  simp only [zero_lt_one, Finset.filter_true] at h2
  exact absurd h2 (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨1, fun _ => 1, fun _ => 0, fun h => ?_⟩
  have h' : (∑ S : Finset (Fin 1) with (0 : ℝ) < 1, 4 ^ S.card) =
      ∑ S : Finset (Fin 1) with (0 : ℝ) < 0, 4 ^ S.card := h
  simp only [zero_lt_one, Finset.filter_true, lt_self_iff_false, Finset.filter_false,
    Finset.sum_empty] at h'
  exact absurd h' (by decide)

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
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank.least_feature_rank_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank.LeastRank.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨LeastRank.arena⟩
  objectArena := .source ⟨LeastRank.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source LeastRank.arena ⟨LeastRank.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize LeastRank.signature (fun _ _ c => ∑ S with 0 < c S, 4 ^ S.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank
