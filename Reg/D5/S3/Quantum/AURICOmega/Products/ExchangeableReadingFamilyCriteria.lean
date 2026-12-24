import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyCriteria
import Reg.Support.UniverseSingleReadout

/-! Source-bound audits of the criteria for positive moment weights and for consistent families of
marginal readings.

Each audited observation is a term of the source statement, as a function of one of its
variables, and each rejected law replaces it by a constant. The observations are the mass of
`(-1, 1)` as a function of the measure, in the hypothesis of the first theorem and in the
condition of the second, and the member of `N` cells as a function of the family, on the right
side of the clause for the last cell. The counterexamples are the point mass at `1` and the
readings of the point mass at `0`. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyCriteria

open _root_.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyCriteria
open _root_.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
open _root_.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open _root_.D5.S3.Analysis.HausdorffMomentInterval (momentWeight_eq_integral)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open MeasureTheory
open scoped Quaternion

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

/-- The type of a family with one real function of two configurations for every number of cells. -/
abbrev Family := (N : ℕ) → (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ

private theorem ae_dirac_Icc {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ᵐ q ∂Measure.dirac p, q ∈ Set.Icc (-1 : ℝ) 1 :=
  (ae_dirac_iff measurableSet_Icc).2 hp

/-- For the point mass at `1` a set of one or more cells has weight zero. -/
private theorem momentWeight_dirac_one (N : ℕ) {s : ℕ} (hs : s ≠ 0) :
    momentWeight (fun k => ∫ q, q ^ k ∂Measure.dirac (1 : ℝ)) N s = 0 := by
  rw [momentWeight, momentWeight_eq_integral (ae_dirac_Icc (p := 1) (by norm_num)) fun _ => rfl]
  simp [integral_dirac, hs]

/-- The point masses at `0` and `1` give different masses to `(-1, 1)`. -/
private theorem dirac_Ioo_ne :
    Measure.dirac (0 : ℝ) (Set.Ioo (-1) 1) ≠ Measure.dirac (1 : ℝ) (Set.Ioo (-1) 1) := by
  rw [Measure.dirac_apply_of_mem (by norm_num),
    Measure.dirac_apply' _ measurableSet_Ioo, Set.indicator_of_notMem (by norm_num)]
  exact one_ne_zero

/-- The readings of the point mass at `0` form a consistent family. -/
private theorem isConsistentFamily_dirac_zero :
    IsConsistentFamily (exchangeableReading (Measure.dirac 0)) :=
  (isConsistentFamily_exchangeableReading_iff (ae_dirac_Icc (p := 0) (by norm_num))).2
    ⟨by simp, by simp [integral_dirac]⟩

/-! The mass of `(-1, 1)` in the hypothesis, as a function of the measure. -/
namespace Positive

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => Measure ℝ) (fun _ => ENNReal)

def actual : Realization signature :=
  realize signature (fun _ _ μ => μ (Set.Ioo (-1) 1)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {μ : Measure ℝ} [IsFiniteMeasure μ], (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) →
    0 < r.readout () () μ → ∀ N s : ℕ, 0 < momentWeight (fun k => ∫ q, q ^ k ∂μ) N s

theorem rejected : ¬ arena.Law constant := by
  intro h
  exact (h (ae_dirac_Icc (p := 1) (by norm_num)) one_pos 1 1).ne'
    (momentWeight_dirac_one 1 one_ne_zero)

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  exact ⟨(), Measure.dirac 0, Measure.dirac 1, dirac_Ioo_ne⟩

def source : Registration arena (type_of% @momentWeight_pos) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@momentWeight_pos, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end Positive

def momentWeight_pos_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@momentWeight_pos) (Realization Positive.signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyCriteria.Positive.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyCriteria.Positive.source
  realizationSource := none
  generated := false
  arena := .source ⟨Positive.arena⟩
  objectArena := .source ⟨Positive.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Positive.arena ⟨Positive.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Positive.signature
    (fun _ _ μ => μ (Set.Ioo (-1) 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyCriteria
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The mass of `(-1, 1)` in the condition for a positive weight, as a function of the measure. -/
namespace PositiveIff

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => Measure ℝ) (fun _ => ENNReal)

def actual : Realization signature :=
  realize signature (fun _ _ μ => μ (Set.Ioo (-1) 1)) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {μ : Measure ℝ} [IsFiniteMeasure μ],
    (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) → ∀ {s : ℕ}, 0 < s → s < N →
      (0 < momentWeight (fun k => ∫ q, q ^ k ∂μ) N s ↔ 0 < r.readout () () μ)

theorem rejected : ¬ arena.Law constant := by
  intro h
  exact ((h (N := 2) (ae_dirac_Icc (p := 1) (by norm_num)) one_pos one_lt_two).2 one_pos).ne'
    (momentWeight_dirac_one 2 one_ne_zero)

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  exact ⟨(), Measure.dirac 0, Measure.dirac 1, dirac_Ioo_ne⟩

def source : Registration arena (type_of% @momentWeight_pos_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@momentWeight_pos_iff, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end PositiveIff

def momentWeight_pos_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@momentWeight_pos_iff) (Realization PositiveIff.signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyCriteria.PositiveIff.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyCriteria.PositiveIff.source
  realizationSource := none
  generated := false
  arena := .source ⟨PositiveIff.arena⟩
  objectArena := .source ⟨PositiveIff.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source PositiveIff.arena ⟨PositiveIff.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize PositiveIff.signature
    (fun _ _ μ => μ (Set.Ioo (-1) 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyCriteria
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The member of `N` cells in the clause for the last cell, as a function of the family. -/
namespace LastCell

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature ℕ
    (fun _ => Family) (fun N => (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ)

def actual : Realization signature :=
  realize signature (fun _ N f => f N) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => fun _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {f : Family}, IsConsistentFamily f ↔
    (∀ N, IsMarginalReading (f N)) ∧
      (∀ (N : ℕ) (σ : Equiv.Perm (Fin N)) (x y : Fin N → unitary ℍ[ℝ]),
        f N (x ∘ σ) (y ∘ σ) = f N x y) ∧
      ∀ (N : ℕ) (x y : Fin (N + 1) → unitary ℍ[ℝ]), x (Fin.last N) = y (Fin.last N) →
        f (N + 1) x y = r.readout () N f (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : exchangeableReading (Measure.dirac 0) 1 1 1 = 0 :=
    (h.1 isConsistentFamily_dirac_zero).2.2 0 1 1 rfl
  have h1 := (isConsistentFamily_dirac_zero.isMarginalReading 1).marginal 0 1
  rw [Pi.mulSingle_one, quaternionModel.kappa_self, h0] at h1
  exact zero_ne_one h1

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨0, fun _ _ _ => 0, fun _ _ _ => 1, fun h => ?_⟩
  exact zero_ne_one (congrFun (congrFun h 1) 1)

def source : Registration arena (type_of% @isConsistentFamily_iff_last) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isConsistentFamily_iff_last, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end LastCell

def isConsistentFamily_iff_last_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@isConsistentFamily_iff_last) (Realization LastCell.signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyCriteria.LastCell.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyCriteria.LastCell.source
  realizationSource := none
  generated := false
  arena := .source ⟨LastCell.arena⟩
  objectArena := .source ⟨LastCell.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source LastCell.arena ⟨LastCell.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize LastCell.signature (fun _ N f => f N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyCriteria
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "arg", "arg", "arg", "body", "body", "body", "body", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyCriteria
