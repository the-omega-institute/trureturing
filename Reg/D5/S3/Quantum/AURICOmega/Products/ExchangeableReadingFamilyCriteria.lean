import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyCriteria
import Reg.Support.UniverseSingleReadout

/-! Source-bound audits of the criteria for positive moment weights and for consistent families of
marginal readings.

Each audited observation is a term of the source statement, as a function of one of its
variables, and each rejected law replaces it by a constant. The observations are the mass of
`(-1, 1)` as a function of the measure, in the hypothesis of the first theorem and in the
condition of the second, and the first `N` cells of a configuration of `N + 1` cells, in the
clause for the last cell. The counterexamples are the point mass at `1` and the readings of the
point mass at `0`. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyCriteria

open _root_.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyCriteria
open _root_.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
open _root_.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open _root_.D5.S3.Analysis.HausdorffMomentInterval (momentWeight_eq_integral)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open MeasureTheory
open scoped Quaternion InnerProductSpace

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

/-- The single-cell reading of the unit quaternions `1` and `-1` is zero. -/
private theorem kappa_one_neg_one : quaternionModel.kappa 1 (-1) = 0 := by
  change (1 + ⟪((1 : unitary ℍ[ℝ]) : ℍ[ℝ]), ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ])⟫_ℝ) / 2 = 0
  rw [Unitary.coe_neg, inner_neg_right, OneMemClass.coe_one, real_inner_self_eq_norm_sq, norm_one]
  norm_num

/-! The first `N` cells in the clause for the last cell, as a function of the configuration. -/
namespace LastCell

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature ℕ
    (fun N => Fin (N + 1) → unitary ℍ[ℝ]) (fun N => Fin N → unitary ℍ[ℝ])

def actual : Realization signature :=
  realize signature (fun _ _ x => x ∘ Fin.castSucc) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {f : Family}, IsConsistentFamily f ↔
    (∀ N, IsMarginalReading (f N)) ∧
      (∀ (N : ℕ) (σ : Equiv.Perm (Fin N)) (x y : Fin N → unitary ℍ[ℝ]),
        f N (x ∘ σ) (y ∘ σ) = f N x y) ∧
      ∀ (N : ℕ) (x y : Fin (N + 1) → unitary ℍ[ℝ]), x (Fin.last N) = y (Fin.last N) →
        f (N + 1) x y = f N (r.readout () N x) (y ∘ Fin.castSucc)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have hf := isConsistentFamily_dirac_zero
  have hl := (h.1 hf).2.2 1
  have restrict (v : unitary ℍ[ℝ]) :
      (fun _ => v : Fin 2 → unitary ℍ[ℝ]) ∘ Fin.castSucc = Pi.mulSingle (0 : Fin 1) v :=
    funext fun a => by rw [Subsingleton.elim a 0, Pi.mulSingle_eq_same]; rfl
  have h1 : exchangeableReading (Measure.dirac 0) 2 1 1 =
      exchangeableReading (Measure.dirac 0) 1 1 (Pi.mulSingle 0 1) :=
    (hl 1 1 rfl).trans (congrArg _ (restrict 1))
  have h2 : exchangeableReading (Measure.dirac 0) 2 (-1) (-1) =
      exchangeableReading (Measure.dirac 0) 1 1 (Pi.mulSingle 0 (-1)) :=
    (hl (-1) (-1) rfl).trans (congrArg _ (restrict (-1)))
  have h3 := (hf.isMarginalReading 2).translate (-1) 1 1 1
  rw [mul_one, mul_one, h1, h2,
    (hf.isMarginalReading 1).marginal, (hf.isMarginalReading 1).marginal,
    kappa_one_neg_one, quaternionModel.kappa_self] at h3
  exact zero_ne_one h3

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨1, 1, -1, fun h => ?_⟩
  have h0 : quaternionModel.kappa 1 1 = quaternionModel.kappa 1 (-1) :=
    congrArg (quaternionModel.kappa 1) (congrFun h 0)
  rw [quaternionModel.kappa_self, kappa_one_neg_one] at h0
  exact one_ne_zero h0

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
  readout := some (realize LastCell.signature (fun _ _ x => x ∘ Fin.castSucc) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyCriteria
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "arg", "arg", "arg", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilyCriteria
