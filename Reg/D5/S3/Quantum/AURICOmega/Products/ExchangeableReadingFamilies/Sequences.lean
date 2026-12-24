import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
import Reg.Support.UniverseSingleReadout

/-! Source-bound audits of the classification of the consistent families of marginal readings by
sequences.

Each audited observation is a term of the source statement, as a function of one of its
variables, and each rejected law replaces it by a constant. The observations are the number of
flipped cells, the term of a sequence at that number, the second configuration after dropping an
equal cell and after a permutation, the flip values of a family, and the weights in the
classification by sequences. The counterexamples use the readings of the point mass at `0`, whose
flip values are the powers of zero, and the constant sequence one. -/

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

/-- A family of functions of two configurations, one for every number of cells. -/
abbrev Family := (N : ℕ) → (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ

/-- A point mass at a point of `[-1, 1]` is carried by `[-1, 1]`. -/
theorem ae_dirac_Icc {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ᵐ q ∂Measure.dirac p, q ∈ Set.Icc (-1 : ℝ) 1 :=
  (ae_dirac_iff measurableSet_Icc).2 hp

/-- The readings of the point mass at `0` form a consistent family. -/
theorem consistent_dirac_zero :
    IsConsistentFamily (exchangeableReading (Measure.dirac 0)) :=
  (isConsistentFamily_exchangeableReading_iff (ae_dirac_Icc (by norm_num))).2
    ⟨by simp, by simp [integral_dirac]⟩

/-- The zero family is not consistent. -/
theorem not_consistent_zero : ¬ IsConsistentFamily fun _ _ _ => 0 := by
  intro h
  have h0 : (0 : ℝ) = 1 := h.isFairMomentSequence.zero
  norm_num at h0

/-- The flip values of the readings of the point mass at `0`. -/
theorem flipValue_dirac_zero (k : ℕ) :
    flipValue (exchangeableReading (Measure.dirac 0)) k = 0 ^ k := by
  rw [flipValue, exchangeableReading_one_signFlip, integral_dirac, Finset.card_univ,
    Fintype.card_fin]

/-- The powers of zero form a fair moment sequence. -/
theorem fair_zero_pow : IsFairMomentSequence fun k => (0 : ℝ) ^ k := by
  have h := consistent_dirac_zero.isFairMomentSequence
  rwa [funext flipValue_dirac_zero] at h

/-- The configuration of ones flips the empty set. -/
theorem one_eq_signFlip_empty {N : ℕ} : (1 : Fin N → unitary ℍ[ℝ]) = signFlip ∅ :=
  ((signFlip_eq_one_iff ∅).2 rfl).symm

/-! The number of flipped cells, as a function of the flipped set. -/
namespace FlipCard

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature ℕ
    (fun N => Finset (Fin N)) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ A => A.card) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {f : Family},
    (∀ (N : ℕ) (a : Fin (N + 1)) (x y : Fin (N + 1) → unitary ℍ[ℝ]), x a = y a →
      f (N + 1) x y = f N (x ∘ a.succAbove) (y ∘ a.succAbove)) →
    ∀ {N : ℕ} (A : Finset (Fin N)), f N 1 (signFlip A) = flipValue f (r.readout () N A)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : exchangeableReading (Measure.dirac 0) 1 1 (signFlip {0}) =
      flipValue (exchangeableReading (Measure.dirac 0)) 0 :=
    h consistent_dirac_zero.succ_of_eq {0}
  rw [exchangeableReading_one_signFlip, flipValue_dirac_zero] at h0
  simp [integral_dirac] at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨1, ∅, {0}, fun h => ?_⟩
  have h' : (∅ : Finset (Fin 1)).card = ({0} : Finset (Fin 1)).card := h
  simp at h'

def source : Registration arena (type_of% @flip_eq_flipValue) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@flip_eq_flipValue, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end FlipCard

def flip_eq_flipValue_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@flip_eq_flipValue)
      (Realization FlipCard.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.FlipCard.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.FlipCard.source
  realizationSource := none
  generated := false
  arena := .source ⟨FlipCard.arena⟩
  objectArena := .source ⟨FlipCard.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FlipCard.arena ⟨FlipCard.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FlipCard.signature (fun _ _ A => A.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The term of the sequence at the number of flipped cells, as a function of the flipped set. -/
namespace FlipTerm

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ _ : ℕ, ℕ → ℝ)
    (fun p => Finset (Fin p.1)) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p A => p.2 A.card) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (m : ℕ → ℝ) (A : Finset (Fin N)),
    mixture (fun S => momentWeight m N S.card) 1 (signFlip A) = r.readout () ⟨N, m⟩ A

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : mixture (fun S : Finset (Fin 0) => momentWeight (fun _ => 1) 0 S.card) 1
      (signFlip ∅) = 0 := h (fun _ => 1) ∅
  rw [mixture_momentWeight_one_signFlip] at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨1, fun k => (k : ℝ)⟩, ∅, {0}, fun h => ?_⟩
  have h' : (((∅ : Finset (Fin 1)).card : ℕ) : ℝ) = (({0} : Finset (Fin 1)).card : ℕ) := h
  norm_num at h'

def source : Registration arena (type_of% @mixture_momentWeight_one_signFlip) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mixture_momentWeight_one_signFlip, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end FlipTerm

def mixture_momentWeight_one_signFlip_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@mixture_momentWeight_one_signFlip)
      (Realization FlipTerm.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.FlipTerm.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.FlipTerm.source
  realizationSource := none
  generated := false
  arena := .source ⟨FlipTerm.arena⟩
  objectArena := .source ⟨FlipTerm.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FlipTerm.arena ⟨FlipTerm.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FlipTerm.signature (fun _ p A => p.2 A.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The remaining second configuration after dropping an equal cell. -/
namespace Drop

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ N : ℕ, Fin (N + 1))
    (fun p => Fin (p.1 + 1) → unitary ℍ[ℝ]) (fun p => Fin p.1 → unitary ℍ[ℝ])

def actual : Realization signature :=
  realize signature (fun _ p y => y ∘ p.2.succAbove) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (m : ℕ → ℝ) (a : Fin (N + 1)) {x y : Fin (N + 1) → unitary ℍ[ℝ]}, x a = y a →
    mixture (fun S => momentWeight m (N + 1) S.card) x y =
      mixture (fun S => momentWeight m N S.card) (x ∘ a.succAbove) (r.readout () ⟨N, a⟩ y)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : mixture (fun S : Finset (Fin 2) => momentWeight (fun k => 0 ^ k) 2 S.card) 1
      (signFlip {1}) = mixture (fun S : Finset (Fin 1) => momentWeight (fun k => 0 ^ k) 1 S.card)
        1 1 := h (fun k => 0 ^ k) 0 (by simp [signFlip])
  rw [mixture_momentWeight_one_signFlip, one_eq_signFlip_empty (N := 1),
    ← one_eq_signFlip_empty (N := 1)] at h0
  have h1 := mixture_momentWeight_one_signFlip (N := 1) (fun k => 0 ^ k) ∅
  rw [← one_eq_signFlip_empty] at h1
  rw [h1] at h0
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨1, 0⟩, 1, signFlip {1}, fun h => ?_⟩
  have h' : (1 : Fin 2 → unitary ℍ[ℝ]) ∘ (0 : Fin 2).succAbove =
      signFlip {1} ∘ (0 : Fin 2).succAbove := h
  have h0 := congrArg (fun z : unitary ℍ[ℝ] => (z : ℍ[ℝ]).re) (congrFun h' 0)
  norm_num [signFlip, Unitary.coe_neg] at h0

def source : Registration arena (type_of% @mixture_momentWeight_succ_of_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mixture_momentWeight_succ_of_eq, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end Drop

def mixture_momentWeight_succ_of_eq_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@mixture_momentWeight_succ_of_eq)
      (Realization Drop.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.Drop.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.Drop.source
  realizationSource := none
  generated := false
  arena := .source ⟨Drop.arena⟩
  objectArena := .source ⟨Drop.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Drop.arena ⟨Drop.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Drop.signature (fun _ p y => y ∘ p.2.succAbove) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The weight in the mixtures of a fair moment sequence, as a function of the flipped set. -/
namespace FairSufficient

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ _ : ℕ → ℝ, ℕ)
    (fun p => Finset (Fin p.2)) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p S => momentWeight p.1 p.2 S.card) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {m : ℕ → ℝ}, IsFairMomentSequence m →
    IsConsistentFamily fun N => mixture fun S : Finset (Fin N) => r.readout () ⟨m, N⟩ S

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h1 : IsConsistentFamily fun N => mixture fun _ : Finset (Fin N) => (0 : ℝ) :=
    h fair_zero_pow
  refine not_consistent_zero ?_
  convert h1 using 4
  simp [mixture]

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨fun k => (k : ℝ), 1⟩, ∅, {0}, fun h => ?_⟩
  have h' : momentWeight (fun k => (k : ℝ)) 1 (∅ : Finset (Fin 1)).card =
      momentWeight (fun k => (k : ℝ)) 1 ({0} : Finset (Fin 1)).card := h
  norm_num [momentWeight, _root_.D5.S3.Analysis.HausdorffMomentInterval.momentWeight,
    Finset.sum_range_succ] at h'

def source : Registration arena (type_of% @IsFairMomentSequence.isConsistentFamily) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@IsFairMomentSequence.isConsistentFamily, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end FairSufficient

def IsFairMomentSequence_isConsistentFamily_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@IsFairMomentSequence.isConsistentFamily)
      (Realization FairSufficient.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.FairSufficient.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.FairSufficient.source
  realizationSource := none
  generated := false
  arena := .source ⟨FairSufficient.arena⟩
  objectArena := .source ⟨FairSufficient.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FairSufficient.arena ⟨FairSufficient.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FairSufficient.signature
    (fun _ p S => momentWeight p.1 p.2 S.card)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The flip values behind the weights of a consistent family, as a function of the family. -/
namespace FlipWeights

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => Family) (fun _ => ℕ → ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ f => flipValue f) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => fun _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {f : Family}, IsConsistentFamily f → ∀ N : ℕ,
    f N = mixture fun S => momentWeight (r.readout () () f) N S.card

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : exchangeableReading (Measure.dirac 0) 0 =
      mixture fun S => momentWeight (fun _ => 0) 0 S.card := h consistent_dirac_zero 0
  have h1 := congrFun (congrFun h0 1) (signFlip ∅)
  rw [exchangeableReading_one_signFlip, mixture_momentWeight_one_signFlip] at h1
  simp at h1

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), exchangeableReading (Measure.dirac 0), fun _ _ _ => 0, fun h => ?_⟩
  have h' : flipValue (exchangeableReading (Measure.dirac 0)) = flipValue fun _ _ _ => 0 := h
  have h0 : flipValue (exchangeableReading (Measure.dirac 0)) 0 = 0 := congrFun h' 0
  rw [flipValue_dirac_zero] at h0
  norm_num at h0

def source : Registration arena (type_of% @IsConsistentFamily.eq_mixture) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@IsConsistentFamily.eq_mixture, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end FlipWeights

def IsConsistentFamily_eq_mixture_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@IsConsistentFamily.eq_mixture)
      (Realization FlipWeights.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.FlipWeights.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.FlipWeights.source
  realizationSource := none
  generated := false
  arena := .source ⟨FlipWeights.arena⟩
  objectArena := .source ⟨FlipWeights.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FlipWeights.arena ⟨FlipWeights.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FlipWeights.signature (fun _ _ f => flipValue f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The permuted second configuration in the order invariance. -/
namespace Order

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ N : ℕ, Equiv.Perm (Fin N))
    (fun p => Fin p.1 → unitary ℍ[ℝ]) (fun p => Fin p.1 → unitary ℍ[ℝ])

def actual : Realization signature :=
  realize signature (fun _ p y => y ∘ p.2) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {f : Family}, IsConsistentFamily f →
    ∀ (σ : Equiv.Perm (Fin N)) (x y : Fin N → unitary ℍ[ℝ]),
      f N (x ∘ σ) (r.readout () ⟨N, σ⟩ y) = f N x y

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : exchangeableReading (Measure.dirac 0) 1 1 1 =
      exchangeableReading (Measure.dirac 0) 1 1 (signFlip {0}) :=
    h consistent_dirac_zero 1 1 (signFlip {0})
  have h1 := exchangeableReading_one_signFlip (N := 1) (Measure.dirac 0) ∅
  rw [← one_eq_signFlip_empty] at h1
  rw [h1, exchangeableReading_one_signFlip] at h0
  simp [integral_dirac] at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨1, 1⟩, 1, -1, fun h => ?_⟩
  have h' : (1 : Fin 1 → unitary ℍ[ℝ]) ∘ (1 : Equiv.Perm (Fin 1)) =
      (-1 : Fin 1 → unitary ℍ[ℝ]) ∘ (1 : Equiv.Perm (Fin 1)) := h
  have h0 := congrArg (fun z : unitary ℍ[ℝ] => (z : ℍ[ℝ]).re) (congrFun h' 0)
  simp only [Function.comp_apply, Pi.one_apply, Pi.neg_apply, Unitary.coe_neg,
    OneMemClass.coe_one, Quaternion.re_neg, Quaternion.re_one] at h0
  norm_num at h0

def source : Registration arena (type_of% @IsConsistentFamily.comp_perm) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@IsConsistentFamily.comp_perm, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end Order

def IsConsistentFamily_comp_perm_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@IsConsistentFamily.comp_perm)
      (Realization Order.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.Order.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.Order.source
  realizationSource := none
  generated := false
  arena := .source ⟨Order.arena⟩
  objectArena := .source ⟨Order.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Order.arena ⟨Order.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Order.signature (fun _ p y => y ∘ p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The flip values of a consistent family, as a function of the family. -/
namespace FlipSequence

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => Family) (fun _ => ℕ → ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ f => flipValue f) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => fun _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {f : Family}, IsConsistentFamily f → IsFairMomentSequence (r.readout () () f)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : (0 : ℝ) = 1 := (h consistent_dirac_zero).zero
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨(), exchangeableReading (Measure.dirac 0), fun _ _ _ => 0, fun h => ?_⟩
  have h' : flipValue (exchangeableReading (Measure.dirac 0)) = flipValue fun _ _ _ => 0 := h
  have h0 : flipValue (exchangeableReading (Measure.dirac 0)) 0 = 0 := congrFun h' 0
  rw [flipValue_dirac_zero] at h0
  norm_num at h0

def source : Registration arena (type_of% @IsConsistentFamily.isFairMomentSequence) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@IsConsistentFamily.isFairMomentSequence, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end FlipSequence

def IsConsistentFamily_isFairMomentSequence_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@IsConsistentFamily.isFairMomentSequence)
      (Realization FlipSequence.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.FlipSequence.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.FlipSequence.source
  realizationSource := none
  generated := false
  arena := .source ⟨FlipSequence.arena⟩
  objectArena := .source ⟨FlipSequence.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FlipSequence.arena ⟨FlipSequence.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FlipSequence.signature (fun _ _ f => flipValue f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The weight in the mixtures of a sequence, as a function of the flipped set. -/
namespace FairCriterion

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ _ : ℕ → ℝ, ℕ)
    (fun p => Finset (Fin p.2)) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p S => momentWeight p.1 p.2 S.card) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ m : ℕ → ℝ,
    IsConsistentFamily (fun N => mixture fun S : Finset (Fin N) => r.readout () ⟨m, N⟩ S) ↔
      IsFairMomentSequence m

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h1 : IsConsistentFamily fun N => mixture fun _ : Finset (Fin N) => (0 : ℝ) :=
    (h _).2 fair_zero_pow
  refine not_consistent_zero ?_
  convert h1 using 4
  simp [mixture]

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨fun k => (k : ℝ), 1⟩, ∅, {0}, fun h => ?_⟩
  have h' : momentWeight (fun k => (k : ℝ)) 1 (∅ : Finset (Fin 1)).card =
      momentWeight (fun k => (k : ℝ)) 1 ({0} : Finset (Fin 1)).card := h
  norm_num [momentWeight, _root_.D5.S3.Analysis.HausdorffMomentInterval.momentWeight,
    Finset.sum_range_succ] at h'

def source : Registration arena (type_of% @isConsistentFamily_mixture_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isConsistentFamily_mixture_iff, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end FairCriterion

def isConsistentFamily_mixture_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@isConsistentFamily_mixture_iff)
      (Realization FairCriterion.signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.FairCriterion.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.FairCriterion.source
  realizationSource := none
  generated := false
  arena := .source ⟨FairCriterion.arena⟩
  objectArena := .source ⟨FairCriterion.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FairCriterion.arena ⟨FairCriterion.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FairCriterion.signature
    (fun _ p S => momentWeight p.1 p.2 S.card)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "body", "arg", "body"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! The weight in the classification by sequences, as a function of the flipped set. -/
namespace SequenceCriterion

abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ _ : ℕ → ℝ, ℕ)
    (fun p => Finset (Fin p.2)) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p S => momentWeight p.1 p.2 S.card) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ f : Family, IsConsistentFamily f ↔
    ∃! m : ℕ → ℝ, IsFairMomentSequence m ∧
      ∀ N, f N = mixture fun S => r.readout () ⟨m, N⟩ S

theorem rejected : ¬ arena.Law constant := by
  intro h
  obtain ⟨m, ⟨-, hm⟩, -⟩ := (h _).1 consistent_dirac_zero
  have h0 : exchangeableReading (Measure.dirac 0) 0 = mixture fun _ => 0 := hm 0
  have h1 := congrFun (congrFun h0 1) (signFlip ∅)
  rw [exchangeableReading_one_signFlip] at h1
  simp [mixture] at h1

theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  refine ⟨⟨fun k => (k : ℝ), 1⟩, ∅, {0}, fun h => ?_⟩
  have h' : momentWeight (fun k => (k : ℝ)) 1 (∅ : Finset (Fin 1)).card =
      momentWeight (fun k => (k : ℝ)) 1 ({0} : Finset (Fin 1)).card := h
  norm_num [momentWeight, _root_.D5.S3.Analysis.HausdorffMomentInterval.momentWeight,
    Finset.sum_range_succ] at h'

def source : Registration arena (type_of% @isConsistentFamily_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isConsistentFamily_iff, constant, rejected⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual constant rejected
  dependence := dependence

end SequenceCriterion

def isConsistentFamily_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@isConsistentFamily_iff)
      (Realization SequenceCriterion.signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.SequenceCriterion.unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies.SequenceCriterion.source
  realizationSource := none
  generated := false
  arena := .source ⟨SequenceCriterion.arena⟩
  objectArena := .source ⟨SequenceCriterion.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source SequenceCriterion.arena ⟨SequenceCriterion.source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize SequenceCriterion.signature
    (fun _ p S => momentWeight p.1 p.2 S.card)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "arg", "arg", "body", "arg", "body", "arg", "arg", "body"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadingFamilies
