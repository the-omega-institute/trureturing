import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingSimplexCodes
import Reg.Support.DependentFamily

/-! Source-bound audits of the simplex-type codes and the least rank for `2 ^ k - 3 ≤ N ≤ 2 ^ k`.

The audited observations are the bound `1 + 2 ^ (N - 1) * rankFactor N`, as a function of `N`,
in the existence of a covering linear code attaining it and in the criterion for it to be the
least feature dimension of a nonnegative marginal reading. Each rejected law replaces the
observation by a constant and fails for `k = 2` and one cell. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSimplexCodes

open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSimplexCodes
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Quaternion InnerProductSpace symmDiff

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-! The bound attained by a code, as a function of `N`. -/
namespace CodeBound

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
  Law r := ∀ {k N : ℕ}, 2 ≤ k → 2 ^ k ≤ N + 3 → N ≤ 2 ^ k →
    ∃ K : Finset (Finset (Fin N)), ∅ ∈ K ∧ (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) ∧
      (∀ a, ∃ S ∈ K, a ∈ S) ∧ ∑ S ∈ K, 4 ^ S.card = r.readout () () N

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨K, hK0, -, -, hsum⟩ := h (k := 2) (N := 1) le_rfl (by norm_num) (by norm_num)
  change _ = 0 at hsum
  have h1 := Finset.single_le_sum (f := fun S : Finset (Fin 1) => 4 ^ S.card)
    (fun _ _ => Nat.zero_le _) hK0
  simp only [Finset.card_empty, pow_zero] at h1
  exact absurd (h1.trans_eq hsum) (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 1, 2, fun h => ?_⟩
  have h' : 1 + 2 ^ (1 - 1) * rankFactor 1 = 1 + 2 ^ (2 - 1) * rankFactor 2 := h
  exact absurd h' (by decide)

def source_registration : Registration arena (type_of% @exists_code_rank_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_code_rank_eq, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end CodeBound

def exists_code_rank_eq_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_code_rank_eq) (Realization CodeBound.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSimplexCodes.exists_code_rank_eq_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSimplexCodes.CodeBound.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨CodeBound.arena⟩
  objectArena := .source ⟨CodeBound.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source CodeBound.arena ⟨CodeBound.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize CodeBound.signature (fun _ _ N => 1 + 2 ^ (N - 1) * rankFactor N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingSimplexCodes
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The bound in the criterion for the least feature dimension, as a function of `N`. -/
namespace LeastDim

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
  Law r := ∀ {N : ℕ},
    IsLeast {d : ℕ | ∃ κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ,
      IsMarginalReading κ ∧ (∀ x y, 0 ≤ κ x y) ∧
        ∃ φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin d), ∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ}
      (r.readout () () N) ↔ ∃ k, 2 ≤ k ∧ 2 ^ k ≤ N + 3 ∧ N ≤ 2 ^ k

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨κ, hκ, h0, φ, hφ⟩ :=
    ((h (N := 1)).mpr ⟨2, le_rfl, by norm_num, by norm_num⟩).1
  have h1 := rank_lower_bound_dim le_rfl hκ h0 hφ
  exact absurd h1 (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 1, 2, fun h => ?_⟩
  have h' : 1 + 2 ^ (1 - 1) * rankFactor 1 = 1 + 2 ^ (2 - 1) * rankFactor 2 := h
  exact absurd h' (by decide)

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

end LeastDim

def isLeast_feature_dim_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@isLeast_feature_dim_iff) (Realization LeastDim.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSimplexCodes.isLeast_feature_dim_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSimplexCodes.LeastDim.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨LeastDim.arena⟩
  objectArena := .source ⟨LeastDim.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source LeastDim.arena ⟨LeastDim.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize LeastDim.signature (fun _ _ N => 1 + 2 ^ (N - 1) * rankFactor N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingSimplexCodes
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSimplexCodes
