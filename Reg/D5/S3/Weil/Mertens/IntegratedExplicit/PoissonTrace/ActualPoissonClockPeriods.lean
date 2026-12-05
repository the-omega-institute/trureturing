import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonWidth
import D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods

/-! Source-equivalence observations for the actual Poisson trace and its period obstruction. -/

noncomputable section

open LeanInformationAudit Real
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonWidth
  (actualTrace actualFrequency actualBase_summable baseWeight)
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace
open Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonWidth
  (signature actual)

namespace Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods

private def constantTrace : Realization signature :=
  realize signature (fun _ _ _ _ => 1) Empty.elim

private theorem one_periodic : Function.Periodic (fun _ : ℝ => (1 : ℝ)) 1 := fun _ => rfl

private theorem halfWidth_weights : Summable (actualWeight (1 / 2)) := by
  have hBase : Summable (baseWeight actualFrequency) :=
    actualBase_summable fun t => Complex.hasSum_ofReal.mp
      (ActualKernelGlobalStrictPositivity.actual_cosine_hasSum _root_.riemannHypothesis t)
  apply hBase.congr
  intro i
  unfold baseWeight actualWeight
  norm_num

private theorem halfWidth_mass_ne_zero : actualTrace (1 / 2) 0 ≠ 0 := by
  have hp (i : ℕ) : 0 < actualWeight (1 / 2) i := by
    unfold actualWeight
    positivity
  change (∑' i, actualWeight (1 / 2) i * cos (actualFrequency i * 0)) ≠ 0
  simp only [mul_zero, cos_zero, mul_one]
  exact ((hp 0).trans_le (halfWidth_weights.le_tsum 0 fun i _ => (hp i).le)).ne'

private def twiceMassTrace : Realization signature :=
  realize signature (fun _ _ η _ => 2 * actualTrace η 0) Empty.elim

private theorem twiceMass_ratio : (2 * actualTrace (1 / 2) 0) / actualTrace (1 / 2) 0 = 2 := by
  rw [mul_div_assoc, div_self halfWidth_mass_ne_zero, mul_one]

namespace ActualPeriod

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {η T : ℝ}, 0 < η → (Function.Periodic (R.readout () () η) T ↔ T = 0)

private theorem bridge : (type_of% @actualTrace_periodic_iff) ↔ arena.Law actual := Iff.rfl

private theorem rejected_law : ¬ arena.Law constantTrace := by
  intro h
  exact one_ne_zero ((h (η := 1) (T := 1) (by norm_num)).mp one_periodic)

def source : Registration arena (type_of% @actualTrace_periodic_iff) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@actualTrace_periodic_iff), constantTrace, rejected_law⟩
  sensitivity := ⟨fun i => ⟨constantTrace,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := ActualPoissonWidth.source.dependence

def registration : Contract.Registration.{
    _, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actualTrace_periodic_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods.ActualPeriod.unit
  realizationName := `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods.ActualPeriod.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false } ] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ActualPeriod

namespace ActualNormalization

abbrev arena : Arena where
  signature := signature
  Law R := ∀ η s : ℝ, R.readout () () η s / actualTrace η 0 =
    ∑' i : ℕ, (actualWeight η i / (∑' j : ℕ, actualWeight η j)) *
      Real.cos (actualFrequency i * s)

private theorem bridge : (type_of% @actualTrace_normalized_eq_spectral) ↔ arena.Law actual := Iff.rfl

private theorem rejected_law : ¬ arena.Law twiceMassTrace := by
  intro h
  have he := h (1 / 2) 0
  change (2 * actualTrace (1 / 2) 0) / actualTrace (1 / 2) 0 = _ at he
  rw [← actualTrace_normalized_eq_spectral, twiceMass_ratio, div_self halfWidth_mass_ne_zero] at he
  norm_num at he

def source : Registration arena (type_of% @actualTrace_normalized_eq_spectral) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@actualTrace_normalized_eq_spectral), twiceMassTrace, rejected_law⟩
  sensitivity := ⟨fun i => ⟨twiceMassTrace,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := ActualPoissonWidth.source.dependence

def registration : Contract.Registration.{
    _, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actualTrace_normalized_eq_spectral) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods.ActualNormalization.unit
  realizationName := `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods.ActualNormalization.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false } ] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ActualNormalization

namespace ActualVisibility

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {η s : ℝ}, 0 < η → s ≠ 0 → |R.readout () () η s / actualTrace η 0| < 1

private theorem bridge : (type_of% @actualTrace_strict_visibility) ↔ arena.Law actual := Iff.rfl

private theorem rejected_law : ¬ arena.Law twiceMassTrace := by
  intro h
  have hs := h (η := 1 / 2) (s := 1) (by norm_num) one_ne_zero
  change |(2 * actualTrace (1 / 2) 0) / actualTrace (1 / 2) 0| < 1 at hs
  rw [twiceMass_ratio] at hs
  norm_num at hs

def source : Registration arena (type_of% @actualTrace_strict_visibility) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@actualTrace_strict_visibility), twiceMassTrace, rejected_law⟩
  sensitivity := ⟨fun i => ⟨twiceMassTrace,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := ActualPoissonWidth.source.dependence

def registration : Contract.Registration.{
    _, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actualTrace_strict_visibility) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods.ActualVisibility.unit
  realizationName := `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods.ActualVisibility.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false } ] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ActualVisibility

private abbrev scaleSignature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def scaleActual : Realization scaleSignature :=
  realize scaleSignature (fun _ _ l => l) Empty.elim

private def scaleRejected : Realization scaleSignature :=
  realize scaleSignature (fun _ _ _ => 2) Empty.elim

private theorem scaleDependence : ObservationalDependence scaleSignature scaleActual := by
  rintro ⟨⟩
  exact ⟨(), 0, 1, Nat.zero_ne_one⟩

namespace Scale

abbrev arena : Arena where
  signature := scaleSignature
  Law R := ∀ l : ℕ, IsPrimePow (2 * l) → IsPrimePow (3 * l) → R.readout () () l ≤ 1

private theorem bridge : (type_of% @two_three_scale) ↔ arena.Law scaleActual := Iff.rfl

private theorem rejected_law : ¬ arena.Law scaleRejected := by
  intro h
  have hs := h 1 (by simpa using Nat.prime_two.isPrimePow)
    (by simpa using Nat.prime_three.isPrimePow)
  exact (by decide : ¬ (2 : ℕ) ≤ 1) hs

def source : Registration arena (type_of% @two_three_scale) where
  actual := scaleActual
  bridge := bridge
  variation := ⟨bridge.mp (@two_three_scale), scaleRejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨scaleRejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := scaleDependence

def registration : Contract.Registration.{
    _, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_three_scale) (Realization scaleSignature) Unit Unit where
  unitName := `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods.Scale.unit
  realizationName := `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods.Scale.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scaleSignature scaleActual.readout scaleActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false } ] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Scale

private abbrev functionSignature : Signature where
  Params := Unit
  State _ := ℝ → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ → ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def functionActual : Realization functionSignature :=
  realize functionSignature (fun _ _ f => f) Empty.elim

private def functionRejected : Realization functionSignature :=
  realize functionSignature (fun _ _ _ _ => 1) Empty.elim

private theorem functionDependence : ObservationalDependence functionSignature functionActual := by
  rintro ⟨⟩
  exact ⟨(), fun _ => 0, fun _ => 1, fun h => zero_ne_one (congrFun h 0)⟩

namespace UniversalPeriod

abbrev arena : Arena where
  signature := functionSignature
  Law R := ∀ (f : ℝ → ℝ),
    (∀ t : ℝ, 0 < t →
      (DifferentiableAt ℝ f t ↔ ∀ n : ℕ, IsPrimePow n → t ≠ Real.log n)) →
    ∀ {T : ℝ}, 0 < T → ¬ Function.Periodic (R.readout () () f) T

private theorem bridge : (type_of% @no_positive_period) ↔ arena.Law functionActual := Iff.rfl

private theorem rejected_law : ¬ arena.Law functionRejected := by
  intro h
  exact h (actualTrace 1)
    (fun _ ht => (ActualPoissonPrimePowers.classify (η := 1) (by norm_num)).2.1 ht)
    (T := 1) (by norm_num) one_periodic

def source : Registration arena (type_of% @no_positive_period) where
  actual := functionActual
  bridge := bridge
  variation := ⟨bridge.mp (@no_positive_period), functionRejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨functionRejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := functionDependence

def registration : Contract.Registration.{
    _, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@no_positive_period) (Realization functionSignature) Unit Unit where
  unitName := `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods.UniversalPeriod.unit
  realizationName := `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods.UniversalPeriod.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize functionSignature functionActual.readout functionActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false } ] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UniversalPeriod

universe u

private abbrev mixtureSignature : Signature where
  Params := Σ I : Type u, Σ _ : I → ℝ, I → ℝ
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def mixtureActual : Realization mixtureSignature.{u} :=
  realize mixtureSignature (fun _ p s => trace p.2.1 p.2.2 s) Empty.elim

private def mixtureRejected : Realization mixtureSignature.{u} :=
  realize mixtureSignature (fun _ p _ => trace p.2.1 p.2.2 0) Empty.elim

private def halfWidthWeight (i : ULift.{u} ℕ) : ℝ :=
  actualWeight (1 / 2) i.down

private def liftedFrequency (i : ULift.{u} ℕ) : ℝ := actualFrequency i.down

private theorem lifted_trace (s : ℝ) :
    trace halfWidthWeight.{u} liftedFrequency s = actualTrace (1 / 2) s := by
  unfold trace actualTrace
  exact Equiv.ulift.tsum_eq (fun i : ℕ => actualWeight (1 / 2) i * cos (actualFrequency i * s))

private theorem halfWidth_summable : Summable halfWidthWeight.{u} :=
  Equiv.ulift.summable_iff.mpr halfWidth_weights

private theorem halfWidth_pos (i : ULift.{u} ℕ) : 0 < halfWidthWeight i := by
  unfold halfWidthWeight actualWeight
  positivity

private theorem mixtureDependence : ObservationalDependence mixtureSignature.{u} mixtureActual := by
  rintro ⟨⟩
  refine ⟨⟨ULift.{u} ℕ, halfWidthWeight, liftedFrequency⟩, 0, 1, ?_⟩
  change trace halfWidthWeight liftedFrequency 0 ≠ trace halfWidthWeight liftedFrequency 1
  intro h
  have hb := actualTrace_strict_visibility (η := 1 / 2) (s := 1) (by norm_num) (by norm_num)
  rw [lifted_trace, lifted_trace] at h
  rw [← h, div_self halfWidth_mass_ne_zero, abs_one] at hb
  exact (lt_irrefl 1) hb

namespace UniversalVisibility

abbrev arena : Arena where
  signature := mixtureSignature.{u}
  Law R := ∀ {I : Type u} {w γ : I → ℝ}, Summable w → (∀ i, 0 < w i) →
    (∀ T : ℝ, 0 < T → ¬ Function.Periodic (trace w γ) T) →
    ∀ {s : ℝ}, s ≠ 0 → |R.readout () ⟨I, w, γ⟩ s| < ∑' i, w i

private theorem bridge : (type_of% @abs_trace_lt_mass.{u}) ↔ arena.{u}.Law mixtureActual := Iff.rfl

private theorem rejected_law : ¬ arena.{u}.Law mixtureRejected := by
  intro h
  have haper (T : ℝ) (hT : 0 < T) :
      ¬ Function.Periodic (trace halfWidthWeight.{u} liftedFrequency) T := by
    intro hper
    have ht : Function.Periodic (actualTrace (1 / 2)) T := fun t => by
      simpa only [lifted_trace] using hper t
    exact hT.ne' ((actualTrace_periodic_iff (by norm_num)).mp ht)
  have hb := h (s := 1) halfWidth_summable halfWidth_pos haper one_ne_zero
  change |trace halfWidthWeight liftedFrequency 0| < _ at hb
  simp only [trace, mul_zero, Real.cos_zero, mul_one] at hb
  exact (not_lt_of_ge (le_abs_self _)) hb

def source : Registration arena (type_of% @abs_trace_lt_mass.{u}) where
  actual := mixtureActual
  bridge := bridge
  variation := ⟨bridge.mp (@abs_trace_lt_mass.{u}), mixtureRejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨mixtureRejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := mixtureDependence

def registration : Contract.Registration.{
    _, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@abs_trace_lt_mass.{u}) (Realization mixtureSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods.UniversalVisibility.unit
  realizationName := `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods.UniversalVisibility.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize mixtureSignature.{u} mixtureActual.readout mixtureActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false } ] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UniversalVisibility

end Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods
