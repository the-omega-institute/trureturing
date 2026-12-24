import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
import Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.Sequences
import Reg.Support.UniverseSingleReadout

/-! Source-bound audits of the classification of the consistent families of marginal readings by
measures.

Each audited observation is a term of the source statement, as a function of one of its
variables, and each rejected law replaces it by a constant. The observations are the moments,
the mean and the sets of full measure of a measure, the flip value matched with a moment, and the
first term of a sequence. The counterexamples use the zero measure and the point masses at `0`,
`1` and `2`. The audits of the
classification by sequences are in the imported module `Sequences`. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies

open _root_.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
open _root_.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open _root_.D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open MeasureTheory
open scoped Quaternion


set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

/-! The moments behind the weights, as a function of the measure. -/
namespace MomentSequence

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => Measure ℝ) (fun _ => ℕ → ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ μ => fun k => ∫ q, q ^ k ∂μ) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => fun _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {μ : Measure ℝ} [IsFiniteMeasure μ], (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) → ∀ N : ℕ,
    exchangeableReading μ N = mixture fun S => momentWeight (r.readout () () μ) N S.card

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : exchangeableReading (Measure.dirac 0) 0 =
      mixture fun S => momentWeight (fun _ => 0) 0 S.card :=
    h (ae_dirac_Icc (p := 0) (by norm_num)) 0
  have h1 := congrFun (congrFun h0 1) (signFlip ∅)
  rw [exchangeableReading_one_signFlip, mixture_momentWeight_one_signFlip] at h1
  simp at h1

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), Measure.dirac 0, 0, fun h => ?_⟩
  have h' : (fun k => ∫ q, q ^ k ∂Measure.dirac (0 : ℝ)) =
      fun k => ∫ q, q ^ k ∂(0 : Measure ℝ) := h
  have h0 := congrFun h' 0
  simp at h0

def source : Registration arena (type_of% @exchangeableReading_eq_mixture_momentWeight) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exchangeableReading_eq_mixture_momentWeight, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end MomentSequence

def exchangeableReading_eq_mixture_momentWeight_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exchangeableReading_eq_mixture_momentWeight)
      (Realization MomentSequence.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.MomentSequence.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.MomentSequence.source
  realizationSource := none
  generated := false
  arena := .source ⟨MomentSequence.arena⟩
  objectArena := .source ⟨MomentSequence.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source MomentSequence.arena ⟨MomentSequence.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize MomentSequence.signature
    (fun _ _ μ => fun k => ∫ q, q ^ k ∂μ)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "body", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The mean in the mass and mean condition, as a function of the measure. -/
namespace FairMeasure

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => Measure ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ μ => ∫ q, q ∂μ) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {μ : Measure ℝ}, (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) →
    (IsConsistentFamily (exchangeableReading μ) ↔
      μ.real Set.univ = 1 ∧ r.readout () () μ = 0)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have hs : ∀ᵐ q ∂Measure.dirac (1 : ℝ), q ∈ Set.Icc (-1 : ℝ) 1 := ae_dirac_Icc (by norm_num)
  have h0 := ((isConsistentFamily_exchangeableReading_iff hs).1 ((h hs).2 ⟨by simp, rfl⟩)).2
  simp [integral_dirac] at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), Measure.dirac 0, Measure.dirac 1, fun h => ?_⟩
  have h' : ∫ q, q ∂Measure.dirac (0 : ℝ) = ∫ q, q ∂Measure.dirac (1 : ℝ) := h
  norm_num [integral_dirac] at h'

def source : Registration arena (type_of% @isConsistentFamily_exchangeableReading_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isConsistentFamily_exchangeableReading_iff, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end FairMeasure

def isConsistentFamily_exchangeableReading_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@isConsistentFamily_exchangeableReading_iff)
      (Realization FairMeasure.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.FairMeasure.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.FairMeasure.source
  realizationSource := none
  generated := false
  arena := .source ⟨FairMeasure.arena⟩
  objectArena := .source ⟨FairMeasure.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FairMeasure.arena ⟨FairMeasure.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FairMeasure.signature (fun _ _ μ => ∫ q, q ∂μ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The flip value matched with a moment, as a function of its order. -/
namespace MomentMatch

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Family
    (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ f k => flipValue f k) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {f : Family} {μ : Measure ℝ}, IsConsistentFamily f →
    (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) →
      ((∀ N, f N = exchangeableReading μ N) ↔ ∀ k, ∫ q, q ^ k ∂μ = r.readout () f k)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := (h (μ := 0) consistent_dirac_zero (by simp)).2 (fun k => by simp [constant, realize]) 0
  have h1 := congrFun (congrFun h0 1) (signFlip ∅)
  rw [exchangeableReading_one_signFlip, exchangeableReading_one_signFlip] at h1
  simp at h1

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨exchangeableReading (Measure.dirac 0), 0, 1, fun h => ?_⟩
  have h' : flipValue (exchangeableReading (Measure.dirac 0)) 0 =
      flipValue (exchangeableReading (Measure.dirac 0)) 1 := h
  rw [flipValue_dirac_zero, flipValue_dirac_zero] at h'
  norm_num at h'

def source : Registration arena (type_of% @IsConsistentFamily.eq_exchangeableReading_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@IsConsistentFamily.eq_exchangeableReading_iff, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end MomentMatch

def IsConsistentFamily_eq_exchangeableReading_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@IsConsistentFamily.eq_exchangeableReading_iff)
      (Realization MomentMatch.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.MomentMatch.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.MomentMatch.source
  realizationSource := none
  generated := false
  arena := .source ⟨MomentMatch.arena⟩
  objectArena := .source ⟨MomentMatch.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source MomentMatch.arena ⟨MomentMatch.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize MomentMatch.signature (fun _ f k => flipValue f k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The first term in the classification of fair moment sequences, as a function of the sequence.
-/
namespace FairMoments

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => ℕ → ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ m => m 1) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ m : ℕ → ℝ, IsFairMomentSequence m ↔ r.readout () () m = 0 ∧
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧
    (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) ∧ ∀ k : ℕ, ∫ q, q ^ k ∂μ = m k

theorem rejected : ¬ arena.Law constant := by
  intro h
  exact one_ne_zero ((h _).1 fair_zero_pow).1

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), fun _ => 0, fun _ => 1, fun h => ?_⟩
  have h' : (0 : ℝ) = 1 := h
  norm_num at h'

def source : Registration arena (type_of% @isFairMomentSequence_iff_existsUnique_measure) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isFairMomentSequence_iff_existsUnique_measure, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end FairMoments

def isFairMomentSequence_iff_existsUnique_measure_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@isFairMomentSequence_iff_existsUnique_measure)
      (Realization FairMoments.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.FairMoments.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.FairMoments.source
  realizationSource := none
  generated := false
  arena := .source ⟨FairMoments.arena⟩
  objectArena := .source ⟨FairMoments.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FairMoments.arena ⟨FairMoments.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FairMoments.signature (fun _ _ m => m 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The filter of the sets of full measure, as a function of the measure. -/
namespace Carrier

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => Measure ℝ) (fun _ => Filter ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ ν => ae ν) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => ae (Measure.dirac 2)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {f : Family} {ν : Measure ℝ}, IsConsistentFamily f →
    (∀ N, f N = exchangeableReading ν N) → ∀ᶠ q in r.readout () () ν, q ∈ Set.Icc (-1 : ℝ) 1

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : ∀ᵐ q ∂Measure.dirac (2 : ℝ), q ∈ Set.Icc (-1 : ℝ) 1 :=
    h consistent_dirac_zero fun _ => rfl
  have h1 := ((ae_dirac_iff measurableSet_Icc).1 h0).2
  norm_num at h1

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), Measure.dirac 0, Measure.dirac 2, fun h => ?_⟩
  have h' : ae (Measure.dirac (0 : ℝ)) = ae (Measure.dirac (2 : ℝ)) := h
  have h0 : ∀ᵐ q ∂Measure.dirac (0 : ℝ), q ∈ Set.Icc (-1 : ℝ) 1 := ae_dirac_Icc (by norm_num)
  have h1 : ∀ᵐ q ∂Measure.dirac (2 : ℝ), q ∈ Set.Icc (-1 : ℝ) 1 := h' ▸ h0
  have h2 := ((ae_dirac_iff measurableSet_Icc).1 h1).2
  norm_num at h2

def source : Registration arena (type_of% @IsConsistentFamily.ae_mem_Icc_of_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@IsConsistentFamily.ae_mem_Icc_of_eq, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end Carrier

def IsConsistentFamily_ae_mem_Icc_of_eq_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@IsConsistentFamily.ae_mem_Icc_of_eq)
      (Realization Carrier.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.Carrier.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.Carrier.source
  realizationSource := none
  generated := false
  arena := .source ⟨Carrier.arena⟩
  objectArena := .source ⟨Carrier.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Carrier.arena ⟨Carrier.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Carrier.signature (fun _ _ ν => ae ν) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The mean of the representing measure, as a function of the measure. -/
namespace Representation

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => Measure ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ μ => ∫ q, q ∂μ) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {f : Family}, IsConsistentFamily f →
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) ∧
      r.readout () () μ = 0 ∧ ∀ ν : Measure ℝ, (∀ N, f N = exchangeableReading ν N) ↔ ν = μ

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨μ, -, -, h0, -⟩ := h consistent_dirac_zero
  exact one_ne_zero h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), Measure.dirac 0, Measure.dirac 1, fun h => ?_⟩
  have h' : ∫ q, q ∂Measure.dirac (0 : ℝ) = ∫ q, q ∂Measure.dirac (1 : ℝ) := h
  norm_num [integral_dirac] at h'

def source : Registration arena (type_of% @IsConsistentFamily.exists_measure) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@IsConsistentFamily.exists_measure, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end Representation

def IsConsistentFamily_exists_measure_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@IsConsistentFamily.exists_measure)
      (Realization Representation.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.Representation.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.Representation.source
  realizationSource := none
  generated := false
  arena := .source ⟨Representation.arena⟩
  objectArena := .source ⟨Representation.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Representation.arena ⟨Representation.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Representation.signature (fun _ _ μ => ∫ q, q ∂μ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The mean in the classification by measures, as a function of the measure. -/
namespace MeasureCriterion

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => Measure ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ μ => ∫ q, q ∂μ) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ f : Family, IsConsistentFamily f ↔
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) ∧
      r.readout () () μ = 0 ∧ ∀ ν : Measure ℝ, (∀ N, f N = exchangeableReading ν N) ↔ ν = μ

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨μ, -, -, h0, -⟩ := (h _).1 consistent_dirac_zero
  exact one_ne_zero h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), Measure.dirac 0, Measure.dirac 1, fun h => ?_⟩
  have h' : ∫ q, q ∂Measure.dirac (0 : ℝ) = ∫ q, q ∂Measure.dirac (1 : ℝ) := h
  norm_num [integral_dirac] at h'

def source : Registration arena (type_of% @isConsistentFamily_iff_exists_measure) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isConsistentFamily_iff_exists_measure, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end MeasureCriterion

def isConsistentFamily_iff_exists_measure_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@isConsistentFamily_iff_exists_measure)
      (Realization MeasureCriterion.signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.MeasureCriterion.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.MeasureCriterion.source
  realizationSource := none
  generated := false
  arena := .source ⟨MeasureCriterion.arena⟩
  objectArena := .source ⟨MeasureCriterion.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source MeasureCriterion.arena ⟨MeasureCriterion.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize MeasureCriterion.signature (fun _ _ μ => ∫ q, q ∂μ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "body", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
