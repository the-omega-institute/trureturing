import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Hankel.ContinuousNarayana.InteriorCoefficients

/-! Source-bound readouts for the evaluation and coefficients of contribution lists. -/

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open Polynomial

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.InteriorCoefficients

noncomputable section

private def emptyIndex : Fin 0 ↪o ℕ :=
  OrderEmbedding.ofStrictMono Fin.elim0 (fun i => Fin.elim0 i)

private def emptyBoundedIndex (m : ℕ) : Fin 0 ↪o Fin (m + 1) :=
  OrderEmbedding.ofStrictMono Fin.elim0 (fun i => Fin.elim0 i)

private theorem emptyMinor :
    zengHankelMinor 0 0 emptyIndex emptyIndex = 1 := by
  simp [zengHankelMinor]

private theorem emptyMinorCoefficient :
    coefficientTerms 0 (hankelTerms 0 0 emptyIndex emptyIndex) = 1 := by
  rw [← coeff_zengHankelMinor le_rfl, emptyMinor, coeff_one_zero]

namespace EvaluateTerms

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => List Contribution) (fun _ => ℝ[X])

def actual : Realization signature :=
  realize signature (fun _ _ ts => evalTerms ts) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), [], [(0, 1)], ?_⟩
  change evalTerms [] ≠ evalTerms [(0, 1)]
  simp [evalTerms]

end EvaluateTerms

namespace eval_intervalTerms

def arena : Arena where
  signature := EvaluateTerms.signature
  Law R := ∀ {θ : ℝ}, 0 ≤ θ → ∀ r s n : ℕ,
    R.readout () () (intervalTerms θ r s n) = intervalContinuant (tailRho θ r) s n

private theorem rejected_law : ¬ arena.Law EvaluateTerms.rejected := by
  intro h
  have h' := @h 0 le_rfl 0 0 0
  change (0 : ℝ[X]) = 1 at h'
  exact zero_ne_one h'

def sourceRegistration : Registration arena (type_of% @eval_intervalTerms) where
  actual := EvaluateTerms.actual
  bridge := Iff.rfl
  variation := ⟨@eval_intervalTerms, EvaluateTerms.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law EvaluateTerms.actual EvaluateTerms.rejected rejected_law
  dependence := EvaluateTerms.dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eval_intervalTerms) (Realization EvaluateTerms.signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Hankel.ContinuousNarayana.eval_intervalTerms.__information_unit
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize EvaluateTerms.signature
    (fun _ _ ts => evalTerms ts) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.InteriorCoefficients
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end eval_intervalTerms

namespace eval_borderedTerms

def arena : Arena where
  signature := EvaluateTerms.signature
  Law R := ∀ {θ : ℝ}, 0 ≤ θ → ∀ (r : ℕ) {M k : ℕ} (p : Fin M)
    (I J : Fin k ↪o Fin (M + 1)),
    R.readout () () (borderedTerms θ r p I J) =
      matrixMinor (shiftedBordered (tailRho θ r) M p) I J

private theorem rejected_law : ¬ arena.Law EvaluateTerms.rejected := by
  intro h
  have h' := @h 0 le_rfl 0 1 0 0 (emptyBoundedIndex 1) (emptyBoundedIndex 1)
  change (0 : ℝ[X]) = matrixMinor _ _ _ at h'
  simp [matrixMinor] at h'

def sourceRegistration : Registration arena (type_of% @eval_borderedTerms) where
  actual := EvaluateTerms.actual
  bridge := Iff.rfl
  variation := ⟨@eval_borderedTerms, EvaluateTerms.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law EvaluateTerms.actual EvaluateTerms.rejected rejected_law
  dependence := EvaluateTerms.dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eval_borderedTerms) (Realization EvaluateTerms.signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Hankel.ContinuousNarayana.eval_borderedTerms.__information_unit
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize EvaluateTerms.signature
    (fun _ _ ts => evalTerms ts) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.InteriorCoefficients
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end eval_borderedTerms

namespace eval_outputTerms

def arena : Arena where
  signature := EvaluateTerms.signature
  Law R := ∀ {θ : ℝ}, 0 ≤ θ → ∀ (r : ℕ) {M k : ℕ}
    (I J : Fin k ↪o Fin (M + 1)),
    R.readout () () (outputTerms θ r I J) =
      matrixMinor (outputMatrix (tailRho θ r) M) I J

private theorem rejected_law : ¬ arena.Law EvaluateTerms.rejected := by
  intro h
  have h' := @h 0 le_rfl 0 0 0 (emptyBoundedIndex 0) (emptyBoundedIndex 0)
  change (0 : ℝ[X]) = matrixMinor _ _ _ at h'
  simp [matrixMinor] at h'

def sourceRegistration : Registration arena (type_of% @eval_outputTerms) where
  actual := EvaluateTerms.actual
  bridge := Iff.rfl
  variation := ⟨@eval_outputTerms, EvaluateTerms.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law EvaluateTerms.actual EvaluateTerms.rejected rejected_law
  dependence := EvaluateTerms.dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eval_outputTerms) (Realization EvaluateTerms.signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Hankel.ContinuousNarayana.eval_outputTerms.__information_unit
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize EvaluateTerms.signature
    (fun _ _ ts => evalTerms ts) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.InteriorCoefficients
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end eval_outputTerms

namespace zengHankelMinor_terms

def arena : Arena where
  signature := EvaluateTerms.signature
  Law R := ∀ {θ : ℝ}, 0 ≤ θ → ∀ (r : ℕ) {k : ℕ} (I J : Fin k ↪o ℕ),
    zengHankelMinor θ r I J = R.readout () () (hankelTerms θ r I J)

private theorem rejected_law : ¬ arena.Law EvaluateTerms.rejected := by
  intro h
  have h' := @h 0 le_rfl 0 0 emptyIndex emptyIndex
  change zengHankelMinor 0 0 emptyIndex emptyIndex = 0 at h'
  rw [emptyMinor] at h'
  exact one_ne_zero h'

def sourceRegistration : Registration arena (type_of% @zengHankelMinor_terms) where
  actual := EvaluateTerms.actual
  bridge := Iff.rfl
  variation := ⟨@zengHankelMinor_terms, EvaluateTerms.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law EvaluateTerms.actual EvaluateTerms.rejected rejected_law
  dependence := EvaluateTerms.dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@zengHankelMinor_terms) (Realization EvaluateTerms.signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Hankel.ContinuousNarayana.zengHankelMinor_terms.__information_unit
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize EvaluateTerms.signature
    (fun _ _ ts => evalTerms ts) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.InteriorCoefficients
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end zengHankelMinor_terms

namespace ExtractCoefficient

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => List Contribution) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ d ts => coefficientTerms d ts) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, [], [(0, 1)], ?_⟩
  change coefficientTerms 0 [] ≠ coefficientTerms 0 [(0, 1)]
  simp [coefficientTerms]

end ExtractCoefficient

namespace coeff_zengHankelMinor

def arena : Arena where
  signature := ExtractCoefficient.signature
  Law R := ∀ {θ : ℝ}, 0 ≤ θ → ∀ (r : ℕ) {k : ℕ}
    (I J : Fin k ↪o ℕ) (d : ℕ),
    (zengHankelMinor θ r I J).coeff d = R.readout () d (hankelTerms θ r I J)

private theorem rejected_law : ¬ arena.Law ExtractCoefficient.rejected := by
  intro h
  have h' := @h 0 le_rfl 0 0 emptyIndex emptyIndex 0
  change (zengHankelMinor 0 0 emptyIndex emptyIndex).coeff 0 = 0 at h'
  simp [emptyMinor] at h'

def sourceRegistration : Registration arena (type_of% @coeff_zengHankelMinor) where
  actual := ExtractCoefficient.actual
  bridge := Iff.rfl
  variation := ⟨@coeff_zengHankelMinor, ExtractCoefficient.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law ExtractCoefficient.actual
    ExtractCoefficient.rejected rejected_law
  dependence := ExtractCoefficient.dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coeff_zengHankelMinor) (Realization ExtractCoefficient.signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Hankel.ContinuousNarayana.coeff_zengHankelMinor.__information_unit
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ExtractCoefficient.signature
    (fun _ d ts => coefficientTerms d ts) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.InteriorCoefficients
    definition := none
    coordinates := #[6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end coeff_zengHankelMinor

namespace ExtractNormalizedCoefficient

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ)
    (fun _ => List Contribution) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p ts => coefficientTerms (p.2 + p.1.choose 2) ts) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨0, 0⟩, [], [(0, 1)], ?_⟩
  change coefficientTerms 0 [] ≠ coefficientTerms 0 [(0, 1)]
  simp [coefficientTerms]

end ExtractNormalizedCoefficient

namespace coeff_normalizedHankelMinor

def arena : Arena where
  signature := ExtractNormalizedCoefficient.signature
  Law R := ∀ {θ : ℝ}, 0 ≤ θ →
    ∀ (r : ℕ) {k : ℕ} (I J : Fin k ↪o ℕ) (j : ℕ),
    (normalizedHankelMinor θ r I J).coeff j = R.readout () ⟨k, j⟩ (hankelTerms θ r I J)

private theorem rejected_law : ¬ arena.Law ExtractNormalizedCoefficient.rejected := by
  intro h
  have h' := @h 0 le_rfl 0 0 emptyIndex emptyIndex 0
  change (normalizedHankelMinor 0 0 emptyIndex emptyIndex).coeff 0 = 0 at h'
  rw [coeff_normalizedHankelMinor le_rfl] at h'
  change coefficientTerms 0 (hankelTerms 0 0 emptyIndex emptyIndex) = 0 at h'
  exact one_ne_zero (emptyMinorCoefficient.symm.trans h')

def sourceRegistration : Registration arena (type_of% @coeff_normalizedHankelMinor) where
  actual := ExtractNormalizedCoefficient.actual
  bridge := Iff.rfl
  variation := ⟨@coeff_normalizedHankelMinor, ExtractNormalizedCoefficient.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law ExtractNormalizedCoefficient.actual
    ExtractNormalizedCoefficient.rejected rejected_law
  dependence := ExtractNormalizedCoefficient.dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coeff_normalizedHankelMinor)
    (Realization ExtractNormalizedCoefficient.signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Hankel.ContinuousNarayana.coeff_normalizedHankelMinor.__information_unit
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ExtractNormalizedCoefficient.signature
    (fun _ p ts => coefficientTerms (p.2 + p.1.choose 2) ts) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.InteriorCoefficients
    definition := none
    coordinates := #[3, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end coeff_normalizedHankelMinor

namespace ContributionWeight

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Contribution) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ t => t.2) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨(), (0, 0), (0, 1), zero_ne_one⟩

end ContributionWeight

namespace hankelTerms_degree_and_nonneg

def arena : Arena where
  signature := ContributionWeight.signature
  Law R := ∀ {θ : ℝ}, 0 ≤ θ →
    ∀ (r : ℕ) {k : ℕ} (I J : Fin k ↪o ℕ),
    ∀ t ∈ hankelTerms θ r I J, k.choose 2 ≤ t.1 ∧ 0 ≤ R.readout () () t

private theorem rejected_law : ¬ arena.Law ContributionWeight.rejected := by
  intro h
  cases hts : hankelTerms 0 0 emptyIndex emptyIndex with
  | nil =>
    have hc := emptyMinorCoefficient
    simp [hts, coefficientTerms] at hc
  | cons t ts =>
    have ht : t ∈ hankelTerms 0 0 emptyIndex emptyIndex := by simp [hts]
    have hw := (@h 0 le_rfl 0 0 emptyIndex emptyIndex t ht).2
    change (0 : ℝ) ≤ -1 at hw
    norm_num at hw

def sourceRegistration : Registration arena (type_of% @hankelTerms_degree_and_nonneg) where
  actual := ContributionWeight.actual
  bridge := Iff.rfl
  variation := ⟨@hankelTerms_degree_and_nonneg, ContributionWeight.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law ContributionWeight.actual
    ContributionWeight.rejected rejected_law
  dependence := ContributionWeight.dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hankelTerms_degree_and_nonneg) (Realization ContributionWeight.signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Hankel.ContinuousNarayana.hankelTerms_degree_and_nonneg.__information_unit
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ContributionWeight.signature
    (fun _ _ t => t.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.InteriorCoefficients
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end hankelTerms_degree_and_nonneg

namespace RestoreDegree

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℝ[X]) (fun _ => ℝ[X])

def actual : Realization signature :=
  realize signature (fun _ k p => X ^ k.choose 2 * p) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  change (X : ℝ[X]) ^ (0 : ℕ).choose 2 * 0 ≠ X ^ (0 : ℕ).choose 2 * 1
  simp

end RestoreDegree

namespace zengHankelMinor_eq_X_pow_mul_normalized

def arena : Arena where
  signature := RestoreDegree.signature
  Law R := ∀ {θ : ℝ}, 0 ≤ θ →
    ∀ (r : ℕ) {k : ℕ} (I J : Fin k ↪o ℕ),
    zengHankelMinor θ r I J = R.readout () k (normalizedHankelMinor θ r I J)

private theorem rejected_law : ¬ arena.Law RestoreDegree.rejected := by
  intro h
  have h' := @h 0 le_rfl 0 0 emptyIndex emptyIndex
  change zengHankelMinor 0 0 emptyIndex emptyIndex = 0 at h'
  rw [emptyMinor] at h'
  exact one_ne_zero h'

def sourceRegistration :
    Registration arena (type_of% @zengHankelMinor_eq_X_pow_mul_normalized) where
  actual := RestoreDegree.actual
  bridge := Iff.rfl
  variation := ⟨@zengHankelMinor_eq_X_pow_mul_normalized, RestoreDegree.rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law RestoreDegree.actual RestoreDegree.rejected rejected_law
  dependence := RestoreDegree.dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@zengHankelMinor_eq_X_pow_mul_normalized) (Realization RestoreDegree.signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Hankel.ContinuousNarayana.zengHankelMinor_eq_X_pow_mul_normalized.__information_unit
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize RestoreDegree.signature
    (fun _ k p => X ^ k.choose 2 * p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.InteriorCoefficients
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end zengHankelMinor_eq_X_pow_mul_normalized

end

end Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.InteriorCoefficients
