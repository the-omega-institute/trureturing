import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingSimplexCodes
import Reg.Support.DependentFamily

/-! Source-bound audits of the simplex-type codes and the least rank for `2 ^ k - 3 ≤ N ≤ 2 ^ k`.

The audited observations are the bound `1 + 2 ^ (N - 1) * rankFactor N`, as a function of `N`,
in the existence of a covering linear code attaining it and in the criterion for it to be the
least feature dimension of a nonnegative marginal reading. Each rejected law replaces the
observation by a constant and fails for `k = 2` and one cell.

Two further registrations audit the tools for these codes: the number `2 ^ (d - 1)` of odd meetings,
as a function of `d`, and the sum for a code given by its columns, as a function of the second word
size. Their rejected laws use the constant `0` and fail for `d = 1`. -/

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

/-! The number of subsets that meet a nonempty set oddly, as a function of the dimension. -/
namespace OddMeetings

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
  realize signature (fun _ _ d => 2 ^ (d - 1)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {d : ℕ} {u : Finset (Fin d)}, u ≠ ∅ →
    (Finset.univ.filter fun v => Odd (u ∩ v).card).card = r.readout () () d

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (Finset.univ.filter fun v : Finset (Fin 1) => Odd ({0} ∩ v).card).card = 0 :=
    h (Finset.singleton_ne_empty 0)
  exact absurd h0 (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨(), 1, 2, by decide⟩

def source_registration : Registration arena (type_of% @card_odd_meet) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_odd_meet, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end OddMeetings

def card_odd_meet_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@card_odd_meet) (Realization OddMeetings.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSimplexCodes.card_odd_meet_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSimplexCodes.OddMeetings.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨OddMeetings.arena⟩
  objectArena := .source ⟨OddMeetings.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source OddMeetings.arena ⟨OddMeetings.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize OddMeetings.signature (fun _ _ d => 2 ^ (d - 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingSimplexCodes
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

/-! The value of the sum for a code given by its columns, as a function of the second word size. -/
namespace ColumnCode

abbrev signature : Signature where
  Params := Σ _ : ℕ, ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p B => 1 + 2 ^ (p.1 - 1) * 4 ^ p.2 + (2 ^ (p.1 - 1) - 1) * 4 ^ B) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N d : ℕ} (f : Fin N → Finset (Fin d)), (∀ a, f a ≠ ∅) → (∀ i, ∃ a, f a = {i}) →
    ∀ {v₀ : Finset (Fin d)}, v₀ ≠ ∅ → ∀ A B : ℕ,
      (∀ u, u ≠ ∅ → (word f u).card = if Odd (u ∩ v₀).card then A else B) →
        ∃ K : Finset (Finset (Fin N)), ∅ ∈ K ∧ (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) ∧
          (∀ a, ∃ S ∈ K, a ∈ S) ∧ ∑ S ∈ K, 4 ^ S.card = r.readout () ⟨d, A⟩ B

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨K, hK0, -, -, hsum⟩ := h (N := 1) (d := 1) (fun _ => {0}) (by decide) (by decide)
    (v₀ := {0}) (by decide) 1 0 (by decide)
  change _ = 0 at hsum
  have h1 := Finset.single_le_sum (f := fun S : Finset (Fin 1) => 4 ^ S.card)
    (fun _ _ => Nat.zero_le _) hK0
  simp only [Finset.card_empty, pow_zero] at h1
  exact absurd (h1.trans_eq hsum) (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨⟨2, 0⟩, 1, 2, by decide⟩

def source_registration : Registration arena (type_of% @exists_code_of_column) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_code_of_column, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end ColumnCode

def exists_code_of_column_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_code_of_column) (Realization ColumnCode.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSimplexCodes.exists_code_of_column_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSimplexCodes.ColumnCode.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨ColumnCode.arena⟩
  objectArena := .source ⟨ColumnCode.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ColumnCode.arena ⟨ColumnCode.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ColumnCode.signature (fun _ p B => 1 + 2 ^ (p.1 - 1) * 4 ^ p.2 + (2 ^ (p.1 - 1) - 1) * 4 ^ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingSimplexCodes
    definition := none
    coordinates := #[1, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "arg", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSimplexCodes
