import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings
import Reg.Support.DependentFamily

/-! Source-bound audits of the mixtures of independent-cell readings over a measure on the
parameter.

The audited observations are the permuted second configuration `y ∘ σ` in the order
invariance; the second configuration `y ∘ a.succAbove` left after dropping a cell on which the
two configurations agree; the order `|A|` of the moment at a flip configuration; the weights
`S ↦ ∫ ((1 + q) / 2) ^ (N - |S|) ((1 - q) / 2) ^ |S| ∂μ` of the mixture expansion, as a
function of the measure; the agreement of the moments of order at most `N` of two measures; the
nonnegativity of the moments of order at most `N`; and the condition
`N = 0 ∨ μ.real univ = 1 ∧ ∫ q ∂μ = 0` for a marginal reading. Each rejected law replaces the
observation by a constant. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings

open _root_.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open _root_.D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open MeasureTheory
open scoped Quaternion InnerProductSpace NNReal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-- The reading of a point mass is the independent-cell reading at that point. -/
private theorem exchangeableReading_dirac (p : ℝ) {N : ℕ} (x y : Fin N → unitary ℍ[ℝ]) :
    exchangeableReading (Measure.dirac p) N x y = independentReading p x y := by
  rw [exchangeableReading, integral_dirac]

/-- A point mass at a point of `[-1, 1]` is carried by `[-1, 1]`. -/
private theorem ae_dirac_Icc {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) : ∀ᵐ q ∂Measure.dirac p, q ∈ Set.Icc (-1 : ℝ) 1 :=
  (ae_dirac_iff measurableSet_Icc).2 hp

/-! The permuted second configuration in the order invariance. -/
namespace Order

/-- The number of cells and the permutation. -/
abbrev Params := Σ N : ℕ, Equiv.Perm (Fin N)

abbrev signature : Signature where
  Params := Params
  State p := Fin p.1 → unitary ℍ[ℝ]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Fin p.1 → unitary ℍ[ℝ]
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p y => y ∘ p.2) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (μ : Measure ℝ) (σ : Equiv.Perm (Fin N)) (x y : Fin N → unitary ℍ[ℝ]),
    exchangeableReading μ N (x ∘ σ) (r.readout () ⟨N, σ⟩ y) = exchangeableReading μ N x y

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h1 : (1 : Fin 1 → unitary ℍ[ℝ]) = signFlip ∅ := by
    funext a
    simp [signFlip]
  have h0 : exchangeableReading (Measure.dirac 0) 1
      ((1 : Fin 1 → unitary ℍ[ℝ]) ∘ (1 : Equiv.Perm (Fin 1))) 1 =
      exchangeableReading (Measure.dirac 0) 1 1 (signFlip {0}) :=
    h (Measure.dirac 0) 1 1 (signFlip {0})
  have e : exchangeableReading (Measure.dirac 0) 1
      ((1 : Fin 1 → unitary ℍ[ℝ]) ∘ (1 : Equiv.Perm (Fin 1))) 1 =
      exchangeableReading (Measure.dirac 0) 1 1 (signFlip ∅) := by
    rw [Equiv.Perm.coe_one, Function.comp_id, ← h1]
  rw [e, exchangeableReading_one_signFlip, exchangeableReading_one_signFlip] at h0
  simp [integral_dirac] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨1, 1⟩, 1, -1, fun h => ?_⟩
  have h' : (1 : Fin 1 → unitary ℍ[ℝ]) ∘ (1 : Equiv.Perm (Fin 1)) =
      (-1 : Fin 1 → unitary ℍ[ℝ]) ∘ (1 : Equiv.Perm (Fin 1)) := h
  have h0 := congrArg (fun z : unitary ℍ[ℝ] => (z : ℍ[ℝ]).re) (congrFun h' 0)
  simp only [Function.comp_apply, Pi.one_apply, Pi.neg_apply, Unitary.coe_neg,
    OneMemClass.coe_one, Quaternion.re_neg, Quaternion.re_one] at h0
  norm_num at h0

def source_registration : Registration arena (type_of% @exchangeableReading_comp_perm) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exchangeableReading_comp_perm, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Order

def exchangeableReading_comp_perm_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exchangeableReading_comp_perm) (Realization Order.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings.exchangeableReading_comp_perm_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings.Order.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Order.arena⟩
  objectArena := .source ⟨Order.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Order.arena ⟨Order.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Order.signature (fun _ p y => y ∘ p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The remaining second configuration after dropping an equal cell. -/
namespace Drop

/-- The number of remaining cells and the dropped cell. -/
abbrev Params := Σ N : ℕ, Fin (N + 1)

abbrev signature : Signature where
  Params := Params
  State p := Fin (p.1 + 1) → unitary ℍ[ℝ]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Fin p.1 → unitary ℍ[ℝ]
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p y => y ∘ p.2.succAbove) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (μ : Measure ℝ) (a : Fin (N + 1)) {x y : Fin (N + 1) → unitary ℍ[ℝ]},
    x a = y a → exchangeableReading μ (N + 1) x y =
      exchangeableReading μ N (x ∘ a.succAbove) (r.readout () ⟨N, a⟩ y)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : exchangeableReading (Measure.dirac 0) 2 1 (signFlip {1}) =
      exchangeableReading (Measure.dirac 0) 1 ((1 : Fin 2 → unitary ℍ[ℝ]) ∘ (0 : Fin 2).succAbove) 1 :=
    h (Measure.dirac 0) 0 (by simp [signFlip])
  have h1 : (1 : Fin 1 → unitary ℍ[ℝ]) = signFlip ∅ := by
    funext a
    simp [signFlip]
  have e : exchangeableReading (Measure.dirac 0) 1 ((1 : Fin 2 → unitary ℍ[ℝ]) ∘ (0 : Fin 2).succAbove) 1 =
      exchangeableReading (Measure.dirac 0) 1 1 (signFlip ∅) := by
    rw [← h1]
    rfl
  rw [e, exchangeableReading_one_signFlip, exchangeableReading_one_signFlip] at h0
  simp [integral_dirac] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨1, 0⟩, 1, signFlip {1}, fun h => ?_⟩
  have h' : (1 : Fin 2 → unitary ℍ[ℝ]) ∘ (0 : Fin 2).succAbove =
      signFlip {1} ∘ (0 : Fin 2).succAbove := h
  have h0 := congrArg (fun z : unitary ℍ[ℝ] => (z : ℍ[ℝ]).re) (congrFun h' 0)
  norm_num [signFlip, Unitary.coe_neg] at h0

def source_registration : Registration arena (type_of% @exchangeableReading_succ_of_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exchangeableReading_succ_of_eq, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Drop

def exchangeableReading_succ_of_eq_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exchangeableReading_succ_of_eq) (Realization Drop.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings.exchangeableReading_succ_of_eq_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings.Drop.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Drop.arena⟩
  objectArena := .source ⟨Drop.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Drop.arena ⟨Drop.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Drop.signature (fun _ p y => y ∘ p.2.succAbove) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings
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
  options := #[] }

/-! The order of the moment at a flip configuration. -/
namespace FlipMoment

abbrev signature : Signature where
  Params := ℕ
  State N := Finset (Fin N)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ A => A.card) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (μ : Measure ℝ) (A : Finset (Fin N)),
    exchangeableReading μ N 1 (signFlip A) = ∫ q, q ^ r.readout () N A ∂μ

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : exchangeableReading (Measure.dirac 0) 1 1 (signFlip {0}) =
      ∫ q, q ^ 0 ∂Measure.dirac (0 : ℝ) := h (Measure.dirac 0) {0}
  rw [exchangeableReading_one_signFlip] at h0
  simp [integral_dirac] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨1, ∅, {0}, fun h => ?_⟩
  have h' : (∅ : Finset (Fin 1)).card = ({0} : Finset (Fin 1)).card := h
  simp at h'

def source_registration : Registration arena (type_of% @exchangeableReading_one_signFlip) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exchangeableReading_one_signFlip, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end FlipMoment

def exchangeableReading_one_signFlip_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exchangeableReading_one_signFlip) (Realization FlipMoment.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings.exchangeableReading_one_signFlip_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings.FlipMoment.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨FlipMoment.arena⟩
  objectArena := .source ⟨FlipMoment.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FlipMoment.arena ⟨FlipMoment.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FlipMoment.signature (fun _ _ A => A.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The weights of the mixture expansion, as a function of the measure. -/
namespace Weights

abbrev signature : Signature where
  Params := ℕ
  State _ := Measure ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ N := Finset (Fin N) → ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ N μ => fun S => ∫ q, ((1 + q) / 2) ^ (N - S.card) * ((1 - q) / 2) ^ S.card ∂μ) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => fun _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {μ : Measure ℝ} [IsFiniteMeasure μ], (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) →
    exchangeableReading μ N = mixture (r.readout () N μ)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : exchangeableReading (Measure.dirac 0) 0 = mixture fun _ => 0 :=
    h (ae_dirac_Icc (p := 0) (by norm_num))
  have h1 := congrFun (congrFun h0 1) 1
  simp [exchangeableReading_dirac, independentReading, mixture] at h1

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨0, Measure.dirac 0, 0, fun h => ?_⟩
  have h' : (fun S : Finset (Fin 0) =>
        ∫ q, ((1 + q) / 2) ^ (0 - S.card) * ((1 - q) / 2) ^ S.card ∂Measure.dirac (0 : ℝ)) =
      fun S : Finset (Fin 0) =>
        ∫ q, ((1 + q) / 2) ^ (0 - S.card) * ((1 - q) / 2) ^ S.card ∂(0 : Measure ℝ) := h
  have h1 := congrFun h' ∅
  simp at h1

def source_registration : Registration arena (type_of% @exchangeableReading_eq_mixture) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exchangeableReading_eq_mixture, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Weights

def exchangeableReading_eq_mixture_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exchangeableReading_eq_mixture) (Realization Weights.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings.exchangeableReading_eq_mixture_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings.Weights.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Weights.arena⟩
  objectArena := .source ⟨Weights.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Weights.arena ⟨Weights.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Weights.signature (fun _ N μ => fun S => ∫ q, ((1 + q) / 2) ^ (N - S.card) * ((1 - q) / 2) ^ S.card ∂μ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The agreement of the moments up to order `N`. -/
namespace Moments

/-- The number of cells and the first measure. -/
abbrev Params := Σ _ : ℕ, Measure ℝ

abbrev signature : Signature where
  Params := Params
  State _ := Measure ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p ν => ∀ m ≤ p.1, ∫ q, q ^ m ∂p.2 = ∫ q, q ^ m ∂ν) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => True) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν],
    (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) → (∀ᵐ q ∂ν, q ∈ Set.Icc (-1 : ℝ) 1) →
      (exchangeableReading μ N = exchangeableReading ν N ↔ r.readout () ⟨N, μ⟩ ν)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : exchangeableReading (Measure.dirac 0) 1 = exchangeableReading (Measure.dirac 1) 1 :=
    (h (ae_dirac_Icc (by norm_num)) (ae_dirac_Icc (by norm_num))).2 trivial
  have h1 := congrFun (congrFun h0 1) (signFlip {0})
  rw [exchangeableReading_one_signFlip, exchangeableReading_one_signFlip] at h1
  simp [integral_dirac] at h1

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨1, Measure.dirac 0⟩, Measure.dirac 0, Measure.dirac 1, fun h => ?_⟩
  have h' : (∀ m ≤ 1, ∫ q, q ^ m ∂Measure.dirac (0 : ℝ) = ∫ q, q ^ m ∂Measure.dirac (0 : ℝ)) =
      (∀ m ≤ 1, ∫ q, q ^ m ∂Measure.dirac (0 : ℝ) = ∫ q, q ^ m ∂Measure.dirac (1 : ℝ)) := h
  have h1 := cast h' (fun _ _ => rfl) 1 le_rfl
  simp [integral_dirac] at h1

def source_registration : Registration arena (type_of% @exchangeableReading_eq_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exchangeableReading_eq_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Moments

def exchangeableReading_eq_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exchangeableReading_eq_iff) (Realization Moments.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings.exchangeableReading_eq_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings.Moments.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Moments.arena⟩
  objectArena := .source ⟨Moments.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Moments.arena ⟨Moments.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Moments.signature (fun _ p ν => ∀ m ≤ p.1, ∫ q, q ^ m ∂p.2 = ∫ q, q ^ m ∂ν) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The nonnegativity of the moments up to order `N`. -/
namespace Nonneg

abbrev signature : Signature where
  Params := ℕ
  State _ := Measure ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ N μ => ∀ m ≤ N, 0 ≤ ∫ q, q ^ m ∂μ) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => True) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {μ : Measure ℝ} [IsFiniteMeasure μ], (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) →
    ((∀ x y, 0 ≤ exchangeableReading μ N x y) ↔ r.readout () N μ)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := (h (N := 1) (μ := Measure.dirac (-1)) (ae_dirac_Icc (by norm_num))).2 trivial 1
    (signFlip {0})
  rw [exchangeableReading_one_signFlip] at h0
  norm_num [integral_dirac] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨1, Measure.dirac 0, Measure.dirac (-1), fun h => ?_⟩
  have h' : (∀ m ≤ 1, 0 ≤ ∫ q, q ^ m ∂Measure.dirac (0 : ℝ)) =
      (∀ m ≤ 1, 0 ≤ ∫ q, q ^ m ∂Measure.dirac (-1 : ℝ)) := h
  have h1 := cast h' (fun m _ => by simp only [integral_dirac]; positivity) 1 le_rfl
  norm_num [integral_dirac] at h1

def source_registration : Registration arena (type_of% @exchangeableReading_nonneg_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exchangeableReading_nonneg_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Nonneg

def exchangeableReading_nonneg_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exchangeableReading_nonneg_iff) (Realization Nonneg.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings.exchangeableReading_nonneg_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings.Nonneg.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Nonneg.arena⟩
  objectArena := .source ⟨Nonneg.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Nonneg.arena ⟨Nonneg.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Nonneg.signature (fun _ N μ => ∀ m ≤ N, 0 ≤ ∫ q, q ^ m ∂μ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The condition for a marginal reading. -/
namespace Marginal

abbrev signature : Signature where
  Params := ℕ
  State _ := Measure ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ N μ => N = 0 ∨ μ.real Set.univ = 1 ∧ ∫ q, q ∂μ = 0) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => True) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {μ : Measure ℝ}, (∀ᵐ q ∂μ, q ∈ Set.Icc (-1 : ℝ) 1) →
    (IsMarginalReading (exchangeableReading μ N) ↔ r.readout () N μ)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have hs : ∀ᵐ q ∂Measure.dirac (1 : ℝ), q ∈ Set.Icc (-1 : ℝ) 1 := ae_dirac_Icc (by norm_num)
  have h0 := (isMarginalReading_exchangeableReading_iff (N := 1) hs).1 ((h hs).2 trivial)
  simp [integral_dirac] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨1, Measure.dirac 0, Measure.dirac 1, fun h => ?_⟩
  have h' : (1 = 0 ∨ (Measure.dirac (0 : ℝ)).real Set.univ = 1 ∧
        ∫ q, q ∂Measure.dirac (0 : ℝ) = 0) =
      (1 = 0 ∨ (Measure.dirac (1 : ℝ)).real Set.univ = 1 ∧ ∫ q, q ∂Measure.dirac (1 : ℝ) = 0) := h
  have h1 := cast h' (Or.inr ⟨by simp, by simp [integral_dirac]⟩)
  simp [integral_dirac] at h1

def source_registration : Registration arena (type_of% @isMarginalReading_exchangeableReading_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isMarginalReading_exchangeableReading_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Marginal

def isMarginalReading_exchangeableReading_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@isMarginalReading_exchangeableReading_iff) (Realization Marginal.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings.isMarginalReading_exchangeableReading_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings.Marginal.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Marginal.arena⟩
  objectArena := .source ⟨Marginal.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Marginal.arena ⟨Marginal.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Marginal.signature (fun _ N μ => N = 0 ∨ μ.real Set.univ = 1 ∧ ∫ q, q ∂μ = 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Quantum.AURICOmega.Products.ExchangeableReadings
