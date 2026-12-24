import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analysis.HausdorffMomentInterval
import Reg.D5.S3.Analysis.HausdorffMomentInterval.Weights
import Reg.Support.UniverseSingleReadout

/-! Source-bound audits of the Hausdorff moment theorem on `[-1, 1]`.

Each audited observation is a term of the source statement, as a function of one of its
variables, and each rejected law replaces it by a constant. The observations are the integral of
a polynomial and of `(1 + q) ^ (N - s) (1 - q) ^ s`, the weights in the nonnegativity and in the
existence and uniqueness statements, the moments of the second of two measures, and the term of
order zero in the normalization. The counterexamples use the constant sequences, the sequence
`k + 1`, the zero measure and the point masses at `0` and `1`. The audits of the weights and of
the approximating measures are in the imported module `Weights`. -/

namespace Reg.D5.S3.Analysis.HausdorffMomentInterval

open _root_.D5.S3.Analysis.HausdorffMomentInterval
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open MeasureTheory Filter Polynomial
open scoped Topology


set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

/-! The integral of a polynomial, as a function of the polynomial. -/
namespace PolynomialIntegral

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Measure ℝ)
    (fun _ => ℝ[X]) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ μ p => ∫ q, p.eval q ∂μ) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {m : ℕ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ], (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) →
    (∀ k, ∫ q, q ^ k ∂μ = m k) → ∀ p : ℝ[X], momentFunctional m p = r.readout () μ p

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : momentFunctional (fun _ => 1) (X ^ 0) = 0 :=
    h (ae_dirac_Icc (p := 1) (by norm_num)) moments_dirac_one (X ^ 0)
  rw [momentFunctional_X_pow] at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨Measure.dirac 1, 0, 1, fun h => ?_⟩
  have h' : ∫ q, (0 : ℝ[X]).eval q ∂Measure.dirac (1 : ℝ) =
      ∫ q, (1 : ℝ[X]).eval q ∂Measure.dirac (1 : ℝ) := h
  simp at h'

def source : Registration arena (type_of% @momentFunctional_eq_integral) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@momentFunctional_eq_integral, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end PolynomialIntegral

def momentFunctional_eq_integral_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@momentFunctional_eq_integral)
      (Realization PolynomialIntegral.signature) Unit Unit where
  unitName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.PolynomialIntegral.unit
  realizationName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.PolynomialIntegral.source
  realizationSource := none
  generated := false
  arena := .source ⟨PolynomialIntegral.arena⟩
  objectArena := .source ⟨PolynomialIntegral.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source PolynomialIntegral.arena ⟨PolynomialIntegral.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize PolynomialIntegral.signature
    (fun _ μ p => ∫ q, p.eval q ∂μ)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.HausdorffMomentInterval
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The integral behind the weight, as a function of `s`. -/
namespace WeightIntegral

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ _ : Measure ℝ, ℕ)
    (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p s => ∫ q, (1 + q) ^ (p.2 - s) * (1 - q) ^ s ∂p.1) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {m : ℕ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ], (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) →
    (∀ k, ∫ q, q ^ k ∂μ = m k) → ∀ N s : ℕ, momentWeight m N s = r.readout () ⟨μ, N⟩ s

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : momentWeight (fun _ => 1) 0 0 = 0 :=
    h (ae_dirac_Icc (p := 1) (by norm_num)) moments_dirac_one 0 0
  rw [momentWeight_zero_zero] at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨Measure.dirac 1, 0⟩, 0, 1, fun h => ?_⟩
  have h' : ∫ q, (1 + q) ^ (0 - 0) * (1 - q) ^ 0 ∂Measure.dirac (1 : ℝ) =
      ∫ q, (1 + q) ^ (0 - 1) * (1 - q) ^ 1 ∂Measure.dirac (1 : ℝ) := h
  simp [integral_dirac] at h'

def source : Registration arena (type_of% @momentWeight_eq_integral) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@momentWeight_eq_integral, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end WeightIntegral

def momentWeight_eq_integral_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@momentWeight_eq_integral)
      (Realization WeightIntegral.signature) Unit Unit where
  unitName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.WeightIntegral.unit
  realizationName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.WeightIntegral.source
  realizationSource := none
  generated := false
  arena := .source ⟨WeightIntegral.arena⟩
  objectArena := .source ⟨WeightIntegral.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source WeightIntegral.arena ⟨WeightIntegral.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize WeightIntegral.signature
    (fun _ p s => ∫ q, (1 + q) ^ (p.2 - s) * (1 - q) ^ s ∂p.1)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.HausdorffMomentInterval
    definition := none
    coordinates := #[1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The nonnegative weight, as a function of `s`. -/
namespace WeightSign

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ _ : ℕ → ℝ, ℕ)
    (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p s => momentWeight p.1 p.2 s) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {m : ℕ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ], (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) →
    (∀ k, ∫ q, q ^ k ∂μ = m k) → ∀ N s : ℕ, 0 ≤ r.readout () ⟨m, N⟩ s

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (0 : ℝ) ≤ -1 := h (ae_dirac_Icc (p := 1) (by norm_num)) moments_dirac_one 0 0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨fun _ => 1, 1⟩, 0, 1, fun h => ?_⟩
  have h' : momentWeight (fun _ => 1) 1 0 = momentWeight (fun _ => 1) 1 1 := h
  norm_num [momentWeight, Finset.sum_range_succ] at h'

def source : Registration arena (type_of% @momentWeight_nonneg) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@momentWeight_nonneg, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end WeightSign

def momentWeight_nonneg_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@momentWeight_nonneg)
      (Realization WeightSign.signature) Unit Unit where
  unitName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.WeightSign.unit
  realizationName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.WeightSign.source
  realizationSource := none
  generated := false
  arena := .source ⟨WeightSign.arena⟩
  objectArena := .source ⟨WeightSign.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source WeightSign.arena ⟨WeightSign.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize WeightSign.signature
    (fun _ p s => momentWeight p.1 p.2 s)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.HausdorffMomentInterval
    definition := none
    coordinates := #[0, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The moment of the second measure, as a function of its order. -/
namespace MomentAgreement

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Measure ℝ)
    (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ ν k => ∫ q, q ^ k ∂ν) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν],
    (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) → (∀ᵐ q ∂ν, q ∈ Set.Icc (-1 : ℝ) 1) →
      (∀ k : ℕ, ∫ q, q ^ k ∂μ = r.readout () ν k) → μ = ν

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : Measure.dirac (1 : ℝ) = Measure.dirac 0 :=
    h (ae_dirac_Icc (by norm_num)) (ae_dirac_Icc (by norm_num)) moments_dirac_one
  have h1 := congrArg (fun ρ : Measure ℝ => ∫ q, q ∂ρ) h0
  norm_num [integral_dirac] at h1

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨Measure.dirac 0, 0, 1, fun h => ?_⟩
  have h' : ∫ q, q ^ 0 ∂Measure.dirac (0 : ℝ) = ∫ q, q ^ 1 ∂Measure.dirac (0 : ℝ) := h
  norm_num [integral_dirac] at h'

def source : Registration arena (type_of% @measure_eq_of_moments_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@measure_eq_of_moments_eq, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end MomentAgreement

def measure_eq_of_moments_eq_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@measure_eq_of_moments_eq)
      (Realization MomentAgreement.signature) Unit Unit where
  unitName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.MomentAgreement.unit
  realizationName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.MomentAgreement.source
  realizationSource := none
  generated := false
  arena := .source ⟨MomentAgreement.arena⟩
  objectArena := .source ⟨MomentAgreement.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source MomentAgreement.arena ⟨MomentAgreement.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize MomentAgreement.signature
    (fun _ ν k => ∫ q, q ^ k ∂ν)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.HausdorffMomentInterval
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "domain", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The weight in the condition for existence, as a function of `s`. -/
namespace ExistenceCondition

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ _ : ℕ → ℝ, ℕ)
    (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p s => momentWeight p.1 p.2 s) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {m : ℕ → ℝ}, (∀ N s, s ≤ N → 0 ≤ r.readout () ⟨m, N⟩ s) →
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ k : ℕ, ∫ q, q ^ k ∂μ = m k

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨μ, _, hμ, hm⟩ := h (m := fun _ => -1) fun _ _ _ => le_rfl
  exact not_nonneg_neg_one fun N s _ => momentWeight_nonneg hμ hm N s

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨fun _ => 1, 1⟩, 0, 1, fun h => ?_⟩
  have h' : momentWeight (fun _ => 1) 1 0 = momentWeight (fun _ => 1) 1 1 := h
  norm_num [momentWeight, Finset.sum_range_succ] at h'

def source : Registration arena (type_of% @exists_measure_of_momentWeight_nonneg) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_measure_of_momentWeight_nonneg, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end ExistenceCondition

def exists_measure_of_momentWeight_nonneg_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_measure_of_momentWeight_nonneg)
      (Realization ExistenceCondition.signature) Unit Unit where
  unitName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.ExistenceCondition.unit
  realizationName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.ExistenceCondition.source
  realizationSource := none
  generated := false
  arena := .source ⟨ExistenceCondition.arena⟩
  objectArena := .source ⟨ExistenceCondition.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ExistenceCondition.arena ⟨ExistenceCondition.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ExistenceCondition.signature
    (fun _ p s => momentWeight p.1 p.2 s)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.HausdorffMomentInterval
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "domain", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The weight in the criterion for existence, as a function of `s`. -/
namespace ExistenceCriterion

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ _ : ℕ → ℝ, ℕ)
    (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p s => momentWeight p.1 p.2 s) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ m : ℕ → ℝ,
    (∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ k : ℕ, ∫ q, q ^ k ∂μ = m k) ↔
      ∀ N s, s ≤ N → 0 ≤ r.readout () ⟨m, N⟩ s

theorem rejected : ¬ arena.Law constant := by
  intro h
  exact not_nonneg_neg_one ((exists_measure_iff_momentWeight_nonneg _).1
    ((h fun _ => -1).2 fun _ _ _ => le_rfl))

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨fun _ => 1, 1⟩, 0, 1, fun h => ?_⟩
  have h' : momentWeight (fun _ => 1) 1 0 = momentWeight (fun _ => 1) 1 1 := h
  norm_num [momentWeight, Finset.sum_range_succ] at h'

def source : Registration arena (type_of% @exists_measure_iff_momentWeight_nonneg) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_measure_iff_momentWeight_nonneg, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end ExistenceCriterion

def exists_measure_iff_momentWeight_nonneg_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_measure_iff_momentWeight_nonneg)
      (Realization ExistenceCriterion.signature) Unit Unit where
  unitName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.ExistenceCriterion.unit
  realizationName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.ExistenceCriterion.source
  realizationSource := none
  generated := false
  arena := .source ⟨ExistenceCriterion.arena⟩
  objectArena := .source ⟨ExistenceCriterion.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ExistenceCriterion.arena ⟨ExistenceCriterion.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ExistenceCriterion.signature
    (fun _ p s => momentWeight p.1 p.2 s)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.HausdorffMomentInterval
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "arg", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The weight in the criterion for a unique measure, as a function of `s`. -/
namespace UniqueCriterion

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ _ : ℕ → ℝ, ℕ)
    (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p s => momentWeight p.1 p.2 s) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ m : ℕ → ℝ,
    (∃! μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ k : ℕ, ∫ q, q ^ k ∂μ = m k) ↔
      ∀ N s, s ≤ N → 0 ≤ r.readout () ⟨m, N⟩ s

theorem rejected : ¬ arena.Law constant := by
  intro h
  exact not_nonneg_neg_one ((existsUnique_measure_iff_momentWeight_nonneg _).1
    ((h fun _ => -1).2 fun _ _ _ => le_rfl))

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨fun _ => 1, 1⟩, 0, 1, fun h => ?_⟩
  have h' : momentWeight (fun _ => 1) 1 0 = momentWeight (fun _ => 1) 1 1 := h
  norm_num [momentWeight, Finset.sum_range_succ] at h'

def source : Registration arena (type_of% @existsUnique_measure_iff_momentWeight_nonneg) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@existsUnique_measure_iff_momentWeight_nonneg, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end UniqueCriterion

def existsUnique_measure_iff_momentWeight_nonneg_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@existsUnique_measure_iff_momentWeight_nonneg)
      (Realization UniqueCriterion.signature) Unit Unit where
  unitName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.UniqueCriterion.unit
  realizationName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.UniqueCriterion.source
  realizationSource := none
  generated := false
  arena := .source ⟨UniqueCriterion.arena⟩
  objectArena := .source ⟨UniqueCriterion.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source UniqueCriterion.arena ⟨UniqueCriterion.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize UniqueCriterion.signature
    (fun _ p s => momentWeight p.1 p.2 s)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.HausdorffMomentInterval
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "arg", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The term of order zero in the normalization, as a function of the sequence. -/
namespace Normalization

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => ℕ → ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ m => m 0) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {m : ℕ → ℝ} {μ : Measure ℝ}, (∀ k : ℕ, ∫ q, q ^ k ∂μ = m k) →
    (IsProbabilityMeasure μ ↔ r.readout () () m = 1)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : IsProbabilityMeasure (0 : Measure ℝ) := (h (m := fun _ => 0) (by simp)).2 rfl
  have h1 : (0 : ENNReal) = 1 := h0.measure_univ
  exact zero_ne_one h1

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), fun _ => 0, fun _ => 1, fun h => ?_⟩
  have h' : (0 : ℝ) = 1 := h
  norm_num at h'

def source : Registration arena (type_of% @isProbabilityMeasure_iff_moment_zero) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isProbabilityMeasure_iff_moment_zero, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end Normalization

def isProbabilityMeasure_iff_moment_zero_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@isProbabilityMeasure_iff_moment_zero)
      (Realization Normalization.signature) Unit Unit where
  unitName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.Normalization.unit
  realizationName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.Normalization.source
  realizationSource := none
  generated := false
  arena := .source ⟨Normalization.arena⟩
  objectArena := .source ⟨Normalization.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Normalization.arena ⟨Normalization.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Normalization.signature (fun _ _ m => m 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.HausdorffMomentInterval
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The weight in the criterion for a unique probability measure, as a function of `s`. -/
namespace ProbabilityCriterion

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ _ : ℕ → ℝ, ℕ)
    (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p s => momentWeight p.1 p.2 s) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ m : ℕ → ℝ,
    (∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ k : ℕ, ∫ q, q ^ k ∂μ = m k) ↔
      m 0 = 1 ∧ ∀ N s, s ≤ N → 0 ≤ r.readout () ⟨m, N⟩ s

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := ((existsUnique_probabilityMeasure_iff _).1
    ((h fun k => (k : ℝ) + 1).2 ⟨by norm_num, fun _ _ _ => le_rfl⟩)).2 1 1 le_rfl
  norm_num [momentWeight, Finset.sum_range_succ] at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨fun _ => 1, 1⟩, 0, 1, fun h => ?_⟩
  have h' : momentWeight (fun _ => 1) 1 0 = momentWeight (fun _ => 1) 1 1 := h
  norm_num [momentWeight, Finset.sum_range_succ] at h'

def source : Registration arena (type_of% @existsUnique_probabilityMeasure_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@existsUnique_probabilityMeasure_iff, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end ProbabilityCriterion

def existsUnique_probabilityMeasure_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@existsUnique_probabilityMeasure_iff)
      (Realization ProbabilityCriterion.signature) Unit Unit where
  unitName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.ProbabilityCriterion.unit
  realizationName := `Reg.D5.S3.Analysis.HausdorffMomentInterval.ProbabilityCriterion.source
  realizationSource := none
  generated := false
  arena := .source ⟨ProbabilityCriterion.arena⟩
  objectArena := .source ⟨ProbabilityCriterion.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ProbabilityCriterion.arena ⟨ProbabilityCriterion.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ProbabilityCriterion.signature
    (fun _ p s => momentWeight p.1 p.2 s)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.HausdorffMomentInterval
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "arg", "arg", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analysis.HausdorffMomentInterval
