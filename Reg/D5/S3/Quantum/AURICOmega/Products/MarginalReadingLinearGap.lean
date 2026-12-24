import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingSimplexCodes
import Reg.Support.DependentFamily

/-! Source-bound audits of the linear gap above the rank bound.

The audited observation is the term that the distance `d` adds to the multiple of the rank bound
`1 + 2 ^ (N - 1) * rankFactor N`, as a function of `d` at a fixed number `N` of cells. It is
`d * 2 ^ (N - 1)`, `7 * d * 2 ^ (N - 1)` or `49 * d * 2 ^ (N - 1)`. Each rejected law replaces this
term by the constant `1`. It fails at `d = 0` for a number of cells in a window
`2 ^ k - 3 ≤ N ≤ 2 ^ k`, where some nonnegative marginal reading has the rank bound as its feature
dimension: `N = 4` for `N ≡ 0 (mod 4)`, `N = 2` for `N ≡ 2 (mod 4)` and `N = 1` otherwise. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap

open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingMassBound
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingSimplexCodes
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Quaternion InnerProductSpace Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-- In a window some fair law with nonnegative flip values has at most the rank of the bound. -/
private theorem exists_rank_le {N : ℕ} (hN : ∃ k, 2 ≤ k ∧ 2 ^ k ≤ N + 3 ∧ N ≤ 2 ^ k) :
    ∃ c : Finset (Fin N) → ℝ, IsFairLaw c ∧ (∀ A, 0 ≤ mixture c 1 (signFlip A)) ∧
      ∑ S with 0 < c S, 4 ^ #S ≤ 1 + 2 ^ (N - 1) * rankFactor N := by
  obtain ⟨κ, hκ, h0, φ, hφ⟩ := (isLeast_feature_dim_iff.mpr hN).1
  obtain ⟨c, ⟨hc, rfl⟩, -⟩ := (isMarginalReading_iff κ).mp hκ
  exact ⟨c, hc, fun A => h0 1 (signFlip A), (least_feature_rank hc.nonneg).2 ⟨φ, hφ⟩⟩

/-- The distance zero is admissible for every number of cells. -/
private theorem zero_le_distance (N k : ℕ) :
    ((0 : ℕ) : ℤ) ≤ |(windowModulus N : ℤ) - 2 ^ k| := by
  rw [Nat.cast_zero]
  exact abs_nonneg _

/-! The added term for `N ≡ 0 (mod 4)`, as a function of `d`. -/
namespace ModZeroGap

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
  realize signature (fun _ N d => d * 2 ^ (N - 1)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 1 ≤ N → N % 4 = 0 → ∀ {d : ℕ},
    (∀ k, (d : ℤ) ≤ |(windowModulus N : ℤ) - 2 ^ k|) → ∀ {c : Finset (Fin N) → ℝ}, IsFairLaw c →
      (∀ A, 0 ≤ mixture c 1 (signFlip A)) →
        1 + 2 ^ (N - 1) * rankFactor N + r.readout () N d ≤ ∑ S with 0 < c S, 4 ^ #S

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨c, hc, hf, hle⟩ :=
    exists_rank_le (N := 4) ⟨2, by norm_num, by norm_num, by norm_num⟩
  have h1 : 1 + 2 ^ (4 - 1) * rankFactor 4 + 1 ≤
      ∑ S with 0 < c S, 4 ^ #S :=
    h (N := 4) (d := 0) (by norm_num) (by norm_num) (zero_le_distance 4) hc hf
  omega

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨1, 0, 1, by decide⟩

def source_registration : Registration arena (type_of% @rank_add_mul_le_of_mod_zero) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_add_mul_le_of_mod_zero, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end ModZeroGap

def rank_add_mul_le_of_mod_zero_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rank_add_mul_le_of_mod_zero) (Realization ModZeroGap.signature) Unit Unit := {
  unitName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap.ModZeroGap.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap.ModZeroGap.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨ModZeroGap.arena⟩
  objectArena := .source ⟨ModZeroGap.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ModZeroGap.arena ⟨ModZeroGap.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ModZeroGap.signature (fun _ N d => d * 2 ^ (N - 1))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The added term for odd `N`, as a function of `d`. -/
namespace OddGap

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
  realize signature (fun _ N d => 7 * d * 2 ^ (N - 1)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, N % 2 = 1 → ∀ {d : ℕ},
    (∀ k, (d : ℤ) ≤ |(windowModulus N : ℤ) - 2 ^ k|) → ∀ {c : Finset (Fin N) → ℝ}, IsFairLaw c →
      (∀ A, 0 ≤ mixture c 1 (signFlip A)) →
        6 * (1 + 2 ^ (N - 1) * rankFactor N) + r.readout () N d ≤ 6 * ∑ S with 0 < c S, 4 ^ #S

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨c, hc, hf, hle⟩ :=
    exists_rank_le (N := 1) ⟨2, by norm_num, by norm_num, by norm_num⟩
  have h1 : 6 * (1 + 2 ^ (1 - 1) * rankFactor 1) + 1 ≤
      6 * ∑ S with 0 < c S, 4 ^ #S :=
    h (N := 1) (d := 0) (by norm_num) (zero_le_distance 1) hc hf
  omega

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨1, 0, 1, by decide⟩

def source_registration : Registration arena (type_of% @rank_add_mul_le_of_odd) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_add_mul_le_of_odd, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end OddGap

def rank_add_mul_le_of_odd_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rank_add_mul_le_of_odd) (Realization OddGap.signature) Unit Unit := {
  unitName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap.OddGap.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap.OddGap.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨OddGap.arena⟩
  objectArena := .source ⟨OddGap.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source OddGap.arena ⟨OddGap.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize OddGap.signature (fun _ N d => 7 * d * 2 ^ (N - 1))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The added term for `N ≡ 2 (mod 4)`, as a function of `d`. -/
namespace ModTwoGap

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
  realize signature (fun _ N d => 49 * d * 2 ^ (N - 1)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, N % 4 = 2 → ∀ {d : ℕ},
    (∀ k, (d : ℤ) ≤ |(windowModulus N : ℤ) - 2 ^ k|) → ∀ {c : Finset (Fin N) → ℝ}, IsFairLaw c →
      (∀ A, 0 ≤ mixture c 1 (signFlip A)) →
        72 * (1 + 2 ^ (N - 1) * rankFactor N) + r.readout () N d ≤ 72 * ∑ S with 0 < c S, 4 ^ #S

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨c, hc, hf, hle⟩ :=
    exists_rank_le (N := 2) ⟨2, by norm_num, by norm_num, by norm_num⟩
  have h1 : 72 * (1 + 2 ^ (2 - 1) * rankFactor 2) + 1 ≤
      72 * ∑ S with 0 < c S, 4 ^ #S :=
    h (N := 2) (d := 0) (by norm_num) (zero_le_distance 2) hc hf
  omega

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨1, 0, 1, by decide⟩

def source_registration : Registration arena (type_of% @rank_add_mul_le_of_mod_two) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_add_mul_le_of_mod_two, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end ModTwoGap

def rank_add_mul_le_of_mod_two_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rank_add_mul_le_of_mod_two) (Realization ModTwoGap.signature) Unit Unit := {
  unitName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap.ModTwoGap.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap.ModTwoGap.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨ModTwoGap.arena⟩
  objectArena := .source ⟨ModTwoGap.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ModTwoGap.arena ⟨ModTwoGap.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ModTwoGap.signature (fun _ N d => 49 * d * 2 ^ (N - 1))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The added term for every `N ≥ 1`, as a function of `d`. -/
namespace RankGap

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
  realize signature (fun _ N d => 49 * d * 2 ^ (N - 1)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ}, 1 ≤ N → ∀ {d : ℕ},
    (∀ k, (d : ℤ) ≤ |(windowModulus N : ℤ) - 2 ^ k|) → ∀ {c : Finset (Fin N) → ℝ}, IsFairLaw c →
      (∀ A, 0 ≤ mixture c 1 (signFlip A)) →
        72 * (1 + 2 ^ (N - 1) * rankFactor N) + r.readout () N d ≤ 72 * ∑ S with 0 < c S, 4 ^ #S

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨c, hc, hf, hle⟩ :=
    exists_rank_le (N := 1) ⟨2, by norm_num, by norm_num, by norm_num⟩
  have h1 : 72 * (1 + 2 ^ (1 - 1) * rankFactor 1) + 1 ≤
      72 * ∑ S with 0 < c S, 4 ^ #S :=
    h (N := 1) (d := 0) (by norm_num) (zero_le_distance 1) hc hf
  omega

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨1, 0, 1, by decide⟩

def source_registration : Registration arena (type_of% @rank_add_mul_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_add_mul_le, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end RankGap

def rank_add_mul_le_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rank_add_mul_le) (Realization RankGap.signature) Unit Unit := {
  unitName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap.RankGap.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap.RankGap.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨RankGap.arena⟩
  objectArena := .source ⟨RankGap.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source RankGap.arena ⟨RankGap.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize RankGap.signature (fun _ N d => 49 * d * 2 ^ (N - 1))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The added term for the dimension of a feature map and `N ≡ 0 (mod 4)`, as a function of `d`. -/
namespace DimZeroGap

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
  realize signature (fun _ N d => d * 2 ^ (N - 1)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law s := ∀ {N : ℕ}, 1 ≤ N → N % 4 = 0 → ∀ {d : ℕ},
    (∀ k, (d : ℤ) ≤ |(windowModulus N : ℤ) - 2 ^ k|) → ∀
      {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ}, IsMarginalReading κ →
      (∀ x y, 0 ≤ κ x y) → ∀ {r : ℕ} {φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r)},
        (∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ) →
        1 + 2 ^ (N - 1) * rankFactor N + s.readout () N d ≤ r

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨κ, hκ, h0, φ, hφ⟩ :=
    (isLeast_feature_dim_iff (N := 4).mpr ⟨2, by norm_num, by norm_num, by norm_num⟩).1
  have h1 : 1 + 2 ^ (4 - 1) * rankFactor 4 + 1 ≤ 1 + 2 ^ (4 - 1) * rankFactor 4 :=
    h (d := 0) (by norm_num) (by norm_num) (zero_le_distance 4) hκ h0 hφ
  omega

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨1, 0, 1, by decide⟩

def source_registration : Registration arena (type_of% @rank_add_mul_le_dim_of_mod_zero) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_add_mul_le_dim_of_mod_zero, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end DimZeroGap

def rank_add_mul_le_dim_of_mod_zero_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rank_add_mul_le_dim_of_mod_zero) (Realization DimZeroGap.signature) Unit Unit := {
  unitName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap.DimZeroGap.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap.DimZeroGap.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨DimZeroGap.arena⟩
  objectArena := .source ⟨DimZeroGap.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source DimZeroGap.arena ⟨DimZeroGap.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize DimZeroGap.signature (fun _ N d => d * 2 ^ (N - 1))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The added term for the dimension of a feature map and odd `N`, as a function of `d`. -/
namespace DimOddGap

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
  realize signature (fun _ N d => 7 * d * 2 ^ (N - 1)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law s := ∀ {N : ℕ}, N % 2 = 1 → ∀ {d : ℕ},
    (∀ k, (d : ℤ) ≤ |(windowModulus N : ℤ) - 2 ^ k|) → ∀
      {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ}, IsMarginalReading κ →
      (∀ x y, 0 ≤ κ x y) → ∀ {r : ℕ} {φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r)},
        (∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ) →
        6 * (1 + 2 ^ (N - 1) * rankFactor N) + s.readout () N d ≤ 6 * r

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨κ, hκ, h0, φ, hφ⟩ :=
    (isLeast_feature_dim_iff (N := 1).mpr ⟨2, by norm_num, by norm_num, by norm_num⟩).1
  have h1 : 6 * (1 + 2 ^ (1 - 1) * rankFactor 1) + 1 ≤ 6 * (1 + 2 ^ (1 - 1) * rankFactor 1) :=
    h (d := 0) (by norm_num) (zero_le_distance 1) hκ h0 hφ
  omega

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨1, 0, 1, by decide⟩

def source_registration : Registration arena (type_of% @rank_add_mul_le_dim_of_odd) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_add_mul_le_dim_of_odd, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end DimOddGap

def rank_add_mul_le_dim_of_odd_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rank_add_mul_le_dim_of_odd) (Realization DimOddGap.signature) Unit Unit := {
  unitName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap.DimOddGap.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap.DimOddGap.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨DimOddGap.arena⟩
  objectArena := .source ⟨DimOddGap.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source DimOddGap.arena ⟨DimOddGap.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize DimOddGap.signature (fun _ N d => 7 * d * 2 ^ (N - 1))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The added term for the dimension of a feature map and `N ≡ 2 (mod 4)`, as a function of `d`. -/
namespace DimTwoGap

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
  realize signature (fun _ N d => 49 * d * 2 ^ (N - 1)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law s := ∀ {N : ℕ}, N % 4 = 2 → ∀ {d : ℕ},
    (∀ k, (d : ℤ) ≤ |(windowModulus N : ℤ) - 2 ^ k|) → ∀
      {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ}, IsMarginalReading κ →
      (∀ x y, 0 ≤ κ x y) → ∀ {r : ℕ} {φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r)},
        (∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ) →
        72 * (1 + 2 ^ (N - 1) * rankFactor N) + s.readout () N d ≤ 72 * r

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨κ, hκ, h0, φ, hφ⟩ :=
    (isLeast_feature_dim_iff (N := 2).mpr ⟨2, by norm_num, by norm_num, by norm_num⟩).1
  have h1 : 72 * (1 + 2 ^ (2 - 1) * rankFactor 2) + 1 ≤ 72 * (1 + 2 ^ (2 - 1) * rankFactor 2) :=
    h (d := 0) (by norm_num) (zero_le_distance 2) hκ h0 hφ
  omega

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨1, 0, 1, by decide⟩

def source_registration : Registration arena (type_of% @rank_add_mul_le_dim_of_mod_two) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_add_mul_le_dim_of_mod_two, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end DimTwoGap

def rank_add_mul_le_dim_of_mod_two_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rank_add_mul_le_dim_of_mod_two) (Realization DimTwoGap.signature) Unit Unit := {
  unitName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap.DimTwoGap.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap.DimTwoGap.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨DimTwoGap.arena⟩
  objectArena := .source ⟨DimTwoGap.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source DimTwoGap.arena ⟨DimTwoGap.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize DimTwoGap.signature (fun _ N d => 49 * d * 2 ^ (N - 1))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The added term for the dimension of a feature map and `N ≥ 1`, as a function of `d`. -/
namespace DimensionGap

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
  realize signature (fun _ N d => 49 * d * 2 ^ (N - 1)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law s := ∀ {N : ℕ}, 1 ≤ N → ∀ {d : ℕ},
    (∀ k, (d : ℤ) ≤ |(windowModulus N : ℤ) - 2 ^ k|) → ∀
      {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ}, IsMarginalReading κ →
      (∀ x y, 0 ≤ κ x y) → ∀ {r : ℕ} {φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r)},
        (∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ) →
        72 * (1 + 2 ^ (N - 1) * rankFactor N) + s.readout () N d ≤ 72 * r

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨κ, hκ, h0, φ, hφ⟩ :=
    (isLeast_feature_dim_iff (N := 1).mpr ⟨2, by norm_num, by norm_num, by norm_num⟩).1
  have h1 : 72 * (1 + 2 ^ (1 - 1) * rankFactor 1) + 1 ≤ 72 * (1 + 2 ^ (1 - 1) * rankFactor 1) :=
    h (d := 0) (by norm_num) (zero_le_distance 1) hκ h0 hφ
  omega

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  exact ⟨1, 0, 1, by decide⟩

def source_registration : Registration arena (type_of% @rank_add_mul_le_dim) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_add_mul_le_dim, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end DimensionGap

def rank_add_mul_le_dim_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rank_add_mul_le_dim) (Realization DimensionGap.signature) Unit Unit := {
  unitName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap.DimensionGap.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap.DimensionGap.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨DimensionGap.arena⟩
  objectArena := .source ⟨DimensionGap.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source DimensionGap.arena ⟨DimensionGap.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize DimensionGap.signature (fun _ N d => 49 * d * 2 ^ (N - 1))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingLinearGap
