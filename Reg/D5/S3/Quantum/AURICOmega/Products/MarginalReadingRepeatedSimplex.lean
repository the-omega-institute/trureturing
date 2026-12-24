import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingRepeatedSimplex
import Reg.Support.DependentFamily

/-! Source-bound audits of the repeated simplex codes and their ranks.

The audited observation is the rank or the feature dimension. For the code, its law and the feature
map it is `1 + (2 ^ d - 1) * 4 ^ (q * 2 ^ (d - 1))`, as a function of the number `q` of repetitions
at a fixed dimension `d`. For the fair law on `N = 3 * 2 ^ p - 3` cells it is
`1 + 2 ^ (N - 1) * rankFactor N + 2 ^ p * 2 ^ (N - 1)`, as a function of `N` at a fixed `p`. Each
rejected law replaces the observation by the constant `0`. It fails for `d = q = 1` and one cell,
for the code and its law because the empty set contributes `1` and for the feature map by the rank
bound, and it fails for `p = 2` and nine cells, also by the rank bound. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRepeatedSimplex

open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRepeatedSimplex
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Quaternion InnerProductSpace symmDiff

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-! The rank of a repeated simplex code, as a function of the number of repetitions. -/
namespace CodeRank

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
  realize signature (fun _ d q => 1 + (2 ^ d - 1) * 4 ^ (q * 2 ^ (d - 1))) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {d q N : ℕ}, 1 ≤ q → N = q * (2 ^ d - 1) →
    ∃ K : Finset (Finset (Fin N)), ∅ ∈ K ∧ (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) ∧
      (∀ a, ∃ S ∈ K, a ∈ S) ∧ ∑ S ∈ K, 4 ^ S.card = r.readout () d q

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨K, hK0, -, -, hsum⟩ := h (d := 1) (q := 1) (N := 1) le_rfl (by norm_num)
  change _ = 0 at hsum
  have h1 := Finset.single_le_sum (f := fun S : Finset (Fin 1) => 4 ^ S.card)
    (fun _ _ => Nat.zero_le _) hK0
  simp only [Finset.card_empty, pow_zero] at h1
  exact absurd (h1.trans_eq hsum) (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨1, 1, 2, by decide⟩

def source_registration : Registration arena (type_of% @exists_code_rank_eq_repeated) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_code_rank_eq_repeated, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end CodeRank

def exists_code_rank_eq_repeated_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_code_rank_eq_repeated) (Realization CodeRank.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRepeatedSimplex.exists_code_rank_eq_repeated_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRepeatedSimplex.CodeRank.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨CodeRank.arena⟩
  objectArena := .source ⟨CodeRank.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source CodeRank.arena ⟨CodeRank.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize CodeRank.signature (fun _ d q => 1 + (2 ^ d - 1) * 4 ^ (q * 2 ^ (d - 1))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingRepeatedSimplex
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The rank of the law of a repeated simplex code, as a function of the number of repetitions. -/
namespace CodeLawRank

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
  realize signature (fun _ d q => 1 + (2 ^ d - 1) * 4 ^ (q * 2 ^ (d - 1))) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {d q N : ℕ}, 1 ≤ q → N = q * (2 ^ d - 1) →
    ∃ K : Finset (Finset (Fin N)), ∅ ∈ K ∧ (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) ∧
      IsFairLaw (codeLaw K) ∧ (∀ A, 0 ≤ mixture (codeLaw K) 1 (signFlip A)) ∧
        ∑ S with 0 < codeLaw K S, 4 ^ S.card = r.readout () d q

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨K, hK0, -, -, -, hsum⟩ := h (d := 1) (q := 1) (N := 1) le_rfl (by norm_num)
  change _ = 0 at hsum
  rw [rank_codeLaw] at hsum
  have h1 := Finset.single_le_sum (f := fun S : Finset (Fin 1) => 4 ^ S.card)
    (fun _ _ => Nat.zero_le _) hK0
  simp only [Finset.card_empty, pow_zero] at h1
  exact absurd (h1.trans_eq hsum) (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨1, 1, 2, by decide⟩

def source_registration : Registration arena (type_of% @exists_codeLaw_rank_eq_repeated) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_codeLaw_rank_eq_repeated, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end CodeLawRank

def exists_codeLaw_rank_eq_repeated_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_codeLaw_rank_eq_repeated) (Realization CodeLawRank.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRepeatedSimplex.exists_codeLaw_rank_eq_repeated_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRepeatedSimplex.CodeLawRank.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨CodeLawRank.arena⟩
  objectArena := .source ⟨CodeLawRank.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source CodeLawRank.arena ⟨CodeLawRank.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize CodeLawRank.signature (fun _ d q => 1 + (2 ^ d - 1) * 4 ^ (q * 2 ^ (d - 1))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingRepeatedSimplex
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The dimension of a feature map, as a function of the number of repetitions. -/
namespace RepeatedDimension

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
  realize signature (fun _ d q => 1 + (2 ^ d - 1) * 4 ^ (q * 2 ^ (d - 1))) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {d q N : ℕ}, 1 ≤ q → N = q * (2 ^ d - 1) →
    ∃ κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ,
      IsMarginalReading κ ∧ (∀ x y, 0 ≤ κ x y) ∧
        ∃ φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin (r.readout () d q)),
          ∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨κ, hκ, h0, φ, hφ⟩ := h (d := 1) (q := 1) (N := 1) le_rfl (by norm_num)
  have h1 := rank_lower_bound_dim le_rfl hκ h0 hφ
  exact absurd (show _ ≤ 0 from h1) (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨1, 1, 2, by decide⟩

def source_registration : Registration arena (type_of% @exists_feature_dim_eq_repeated) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_feature_dim_eq_repeated, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end RepeatedDimension

def exists_feature_dim_eq_repeated_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_feature_dim_eq_repeated) (Realization RepeatedDimension.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRepeatedSimplex.exists_feature_dim_eq_repeated_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRepeatedSimplex.RepeatedDimension.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨RepeatedDimension.arena⟩
  objectArena := .source ⟨RepeatedDimension.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source RepeatedDimension.arena ⟨RepeatedDimension.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize RepeatedDimension.signature (fun _ d q => 1 + (2 ^ d - 1) * 4 ^ (q * 2 ^ (d - 1))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingRepeatedSimplex
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "arg", "fn", "arg", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The rank of a fair law on `3 * 2 ^ p - 3` cells, as a function of the number of cells. -/
namespace TripleRank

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
  realize signature (fun _ p N => 1 + 2 ^ (N - 1) * rankFactor N + 2 ^ p * 2 ^ (N - 1)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {p N : ℕ}, 2 ≤ p → N = 3 * 2 ^ p - 3 →
    ∃ c : Finset (Fin N) → ℝ, IsFairLaw c ∧ (∀ A, 0 ≤ mixture c 1 (signFlip A)) ∧
      ∑ S with 0 < c S, 4 ^ S.card = r.readout () p N

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨c, hc, hf, hsum⟩ := h (p := 2) (N := 9) le_rfl (by norm_num)
  change _ = 0 at hsum
  have h1 := rank_lower_bound (by norm_num) hc (le_empty hf) (hf Finset.univ)
  exact absurd (h1.trans_eq hsum) (by decide)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨0, 1, 2, by decide⟩

def source_registration : Registration arena (type_of% @exists_rank_eq_triple) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_rank_eq_triple, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end TripleRank

def exists_rank_eq_triple_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_rank_eq_triple) (Realization TripleRank.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRepeatedSimplex.exists_rank_eq_triple_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRepeatedSimplex.TripleRank.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨TripleRank.arena⟩
  objectArena := .source ⟨TripleRank.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source TripleRank.arena ⟨TripleRank.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize TripleRank.signature (fun _ p N => 1 + 2 ^ (N - 1) * rankFactor N + 2 ^ p * 2 ^ (N - 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingRepeatedSimplex
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRepeatedSimplex
