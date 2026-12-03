import D5.S3.Estimation.DataProcessing.OrderedCoordinateSampling
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

noncomputable section

open MeasureTheory LeanInformationAudit
open scoped ENNReal
open D5.S3.Estimation.DataProcessing.OrderedCoordinateHistoryInterpreter
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Estimation.DataProcessing.OrderedCoordinateSampling.NextMass

universe u v

abbrev Parameters := Σ I : Type u, Σ X : I → Type v, Σ k : ℕ,
  Σ _ : ((t : Fin (k+1)) → ScheduleTable (X := X) t.val), History X k

set_option linter.checkUnivs false in
abbrev signature : Signature where
  Params := Parameters.{u,v}
  State p := (i : p.1) → p.2.1 i
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := History p.2.1 p.2.2.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u,v} :=
  realize signature (fun _ p z => reveal p.2.2.1 (Fin.init p.2.2.2.1) z) (fun e => nomatch e)

def changed (role : Bool) : Realization signature.{u,v} :=
  realize signature (fun r p z => if r = role then p.2.2.2.2 else reveal p.2.2.1 (Fin.init p.2.2.2.1) z)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
abbrev arena : Arena where
  signature := signature.{u,v}
  Law R := ∀ {I : Type u} {X : I → Type v} [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSpace (X i)]
    (μ : (i : I) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (k : ℕ) (schedule : (t : Fin (k+1)) → ScheduleTable (X := X) t.val)
    (h : History X k) (B : Set (X (schedule (Fin.last k) h).val)),
    let i := schedule (Fin.last k) h
    Measure.pi μ {batch | R.readout false ⟨I,X,k,schedule,h⟩ batch = h ∧ batch i.val ∈ B} =
      Measure.pi μ {batch | R.readout true ⟨I,X,k,schedule,h⟩ batch = h} * μ i.val B

private theorem bridge : (type_of% @reveal_next_mass.{u,v}) ↔ arena.{u,v}.Law actual := Iff.rfl

abbrev Coordinates := ULift.{u} Bool
abbrev Letters := ULift.{v} Bool

local instance : MeasurableSpace Letters.{v} := ⊤
local instance : DiscreteMeasurableSpace Letters.{v} := ⟨by simp⟩
local instance : MeasurableSingletonClass Letters.{v} := inferInstance

private def initial : Unread (root (X := fun _ : Coordinates.{u} => Letters.{v})) :=
  ⟨⟨false⟩, fun j => j.elim0⟩

private def witnessSchedule (t : Fin 2) : ScheduleTable (X := fun _ : Coordinates.{u} => Letters.{v}) t.val := by
  induction t using Fin.cases with
  | zero => exact fun _ => ⟨(initial.{u,v}).val, fun j => j.elim0⟩
  | succ j =>
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change ScheduleTable (X := fun _ : Coordinates.{u} => Letters.{v}) 1
    exact fun h => ⟨⟨!(h.val 0).1.down⟩, fun j => by
      have eq : j = 0 := Subsingleton.elim _ _
      subst j
      intro he
      have hval := congrArg ULift.down he
      cases e : (h.val 0).1.down <;> simp [e] at hval⟩

private def target : History (fun _ : Coordinates.{u} => Letters.{v}) 1 :=
  append root initial ⟨true⟩

private def laws (_ : Coordinates.{u}) : Measure Letters.{v} := Measure.dirac ⟨false⟩

local instance (i : Coordinates.{u}) : IsProbabilityMeasure (laws i : Measure Letters.{v}) :=
  Measure.dirac.isProbabilityMeasure

private theorem revealed (b : (i : Coordinates.{u}) → Letters.{v}) :
    reveal 1 (Fin.init witnessSchedule) b = append root initial (b initial.val) := rfl

private theorem hit_target (z : (i : Coordinates.{u}) → Letters.{v}) :
    reveal 1 (Fin.init witnessSchedule) z = target ↔ z initial.val = ⟨true⟩ := by
  rw [revealed]
  change append root initial (z initial.val) = append root initial ⟨true⟩ ↔ _
  constructor
  · intro he
    have e := congrArg (fun x : History (fun _ : Coordinates.{u} => Letters.{v}) 1 => (x.val 0).2) he
    change z initial.val = ⟨true⟩ at e
    exact e
  · intro he
    rw [he]

private theorem probability_target_zero :
    Measure.pi (laws.{u,v}) {z | reveal 1 (Fin.init witnessSchedule.{u,v}) z = target.{u,v}} = 0 := by
  have hset : {z | reveal 1 (Fin.init witnessSchedule.{u,v}) z = target.{u,v}} =
      (Function.eval initial.val) ⁻¹' ({⟨true⟩} : Set Letters.{v}) := by
    ext z
    exact hit_target z
  rw [hset]
  have hpre := (measurePreserving_eval (laws.{u,v}) (initial.{u,v}).val).measure_preimage
    (measurableSet_singleton (⟨true⟩ : Letters.{v})).nullMeasurableSet
  rw [hpre]
  simp [laws]

private theorem changed_not_law (role : Bool) : ¬ arena.{u,v}.Law (changed role) := by
  intro h
  have H := h laws 1 witnessSchedule target Set.univ
  cases role
  · change Measure.pi laws {z | target = target ∧ z _ ∈ Set.univ} =
      Measure.pi laws {z | reveal 1 (Fin.init witnessSchedule) z = target} * laws _ Set.univ at H
    simp [probability_target_zero] at H
  · change Measure.pi laws {z | reveal 1 (Fin.init witnessSchedule) z = target ∧ z _ ∈ Set.univ} =
      Measure.pi laws {z | target = target} * laws _ Set.univ at H
    simp [probability_target_zero] at H

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro i
  refine ⟨⟨Coordinates,fun _ => Letters,1,witnessSchedule,target⟩,
    fun _ => ⟨false⟩, fun _ => ⟨true⟩,?_⟩
  intro he
  have hh := congrArg (fun t : History (fun _ : Coordinates.{u} => Letters.{v}) 1 => (t.val 0).2.down) he
  have heq : false = true := by exact hh
  cases heq

def source : Registration arena.{u,v} (type_of% @reveal_next_mass.{u,v}) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@reveal_next_mass.{u,v}), changed false, changed_not_law false⟩
  sensitivity := by
    refine ⟨fun i => ⟨changed i, ?_, rfl, changed_not_law i⟩, fun e => nomatch e⟩
    intro j hji
    funext p data
    simp only [actual, changed, realize, ite_eq_right hji]
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@reveal_next_mass.{u,v}) (Realization signature.{u,v}) Unit Unit where
  unitName := `Reg.D5.S3.Estimation.DataProcessing.OrderedCoordinateSampling.NextMass.unit
  realizationName := `Reg.D5.S3.Estimation.DataProcessing.OrderedCoordinateSampling.NextMass.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.DataProcessing.OrderedCoordinateSampling
    definition := none
    coordinates := #[0,1,9,10,11]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","body","body",
        "fn","arg","arg","arg","body","fn","arg","fn","arg"]
      stateBinder := 14
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","body","body",
        "arg","fn","arg","arg","arg","body","fn","arg"]
      stateBinder := 14
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Estimation.DataProcessing.OrderedCoordinateSampling.NextMass

namespace Reg.D5.S3.Estimation.DataProcessing.OrderedCoordinateSampling.MeanFailure

universe u v

set_option linter.checkUnivs false in
abbrev Parameters := Σ I : Type u, Σ Ω : Type v, Σ m : ℕ, Σ n : ℕ, Σ _ : I → Ω → ℝ,
  Σ _ : ((t : Fin n) → ScheduleTable (X := fun _ : I => Fin m → Ω) t.val), Fin n

set_option linter.checkUnivs false in
abbrev signature : Signature where
  Params := Parameters.{u,v}
  State p := p.1 → Fin p.2.2.1 → p.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u,v} :=
  realize signature (fun _ p z => selectedMean p.2.2.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.2 z)
    (fun e => nomatch e)

def changed : Realization signature.{u,v} := realize signature (fun _ _ _ => 2) (fun e => nomatch e)

set_option linter.checkUnivs false in
abbrev arena : Arena where
  signature := signature.{u,v}
  Law R := ∀ {I : Type u} [Fintype I] [DecidableEq I] {Ω : Type v} [MeasurableSpace Ω]
    [Fintype Ω] [Nonempty Ω] [MeasurableSingletonClass Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (m n : ℕ) (_hm : 0 < m)
    (f : I → Ω → ℝ) (_hf : ∀ i, Measurable (f i)) (A : ℝ) (_hA : 0 < A)
    (_hrange : ∀ i, ∀ᵐ ω ∂ν, f i ω ∈ Set.Icc 0 A) {η : ℝ} (_hη : 0 ≤ η)
    (schedule : (t : Fin n) → ScheduleTable (X := fun _ : I => Fin m → Ω) t.val),
    let μ := fun _ : I => Measure.pi fun _ : Fin m => ν
    Measure.pi μ {batch | ∃ t : Fin n,
      (let history := reveal t.val (fun j => schedule (j.castLE t.isLt.le)) batch
       let i := (schedule t history).val
       η < |R.readout () ⟨I,Ω,m,n,f,schedule,t⟩ batch - ∫ ω, f i ω ∂ν|)} ≤
      (n : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-2 * m * η ^ 2 / A ^ 2))

private theorem bridge : (type_of% @reveal_mean_failure_le.{u,v}) ↔ arena.{u,v}.Law actual := Iff.rfl

abbrev Index := ULift.{u} Unit
abbrev Letter := ULift.{v} Bool

local instance : MeasurableSpace Letter.{v} := ⊤
local instance : DiscreteMeasurableSpace Letter.{v} := ⟨by simp⟩
local instance : MeasurableSingletonClass Letter.{v} := inferInstance

private def schedule (t : Fin 1) : ScheduleTable (X := fun _ : Index.{u} => Fin 1 → Letter.{v}) t.val := by
  have ht : t = 0 := Subsingleton.elim _ _
  subst t
  exact fun _ => ⟨⟨()⟩, fun j => j.elim0⟩

private def law : Measure Letter.{v} := Measure.dirac ⟨false⟩
local instance : IsProbabilityMeasure law.{v} := Measure.dirac.isProbabilityMeasure

private theorem changed_not_law : ¬ arena.{u,v}.Law changed := by
  intro H
  have Hf := H law.{v} 1 1 (by omega) (fun (_ : Index.{u}) _ => 0)
    (fun _ => measurable_const) 1 zero_lt_one
    (fun _ => Filter.Eventually.of_forall (fun _ => ⟨le_rfl, zero_le_one⟩))
    (η := 1) zero_le_one schedule.{u,v}
  have hset : {batch : Index.{u} → Fin 1 → Letter.{v} | ∃ _t : Fin 1, (1:ℝ) < |2|} = Set.univ := by
    ext batch
    simp
  change (Measure.pi fun _ : Index.{u} => Measure.pi fun _ : Fin 1 => law.{v})
    {batch | ∃ _t : Fin 1, (1:ℝ) < |2 - ∫ _ : Letter.{v}, (0:ℝ) ∂law.{v}|} ≤ _ at Hf
  simp only [integral_zero, sub_zero, hset, measure_univ, Nat.cast_one, one_mul] at Hf
  norm_num at Hf
  have hx : (2 : ℝ) < Real.exp 2 := by linarith [Real.add_one_lt_exp (by norm_num : (2:ℝ) ≠ 0)]
  have hx' : 2 * Real.exp (-2) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_lt_iff₀ (Real.exp_pos 2)).mpr (by simpa using hx)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) Hf
  simp only [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hreal
  exact hx'.not_ge hreal

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro i
  let f (_ : Index.{u}) (x : Letter.{v}) : ℝ := if x.down then 1 else 0
  refine ⟨⟨Index, Letter, 1, 1, f, schedule, 0⟩,
    fun _ _ => ⟨false⟩, fun _ _ => ⟨true⟩,?_⟩
  change empiricalMean (f ⟨()⟩) (fun _ : Fin 1 => ⟨false⟩) ≠
    empiricalMean (f ⟨()⟩) (fun _ : Fin 1 => ⟨true⟩)
  norm_num [empiricalMean, f, Fin.sum_univ_one]

def source : Registration arena.{u,v} (type_of% @reveal_mean_failure_le.{u,v}) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@reveal_mean_failure_le.{u,v}), changed, changed_not_law⟩
  sensitivity := by
    refine ⟨fun i => ⟨changed, ?_, rfl, changed_not_law⟩, fun e => nomatch e⟩
    intro j hji
    exact (hji (Subsingleton.elim j i)).elim
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@reveal_mean_failure_le.{u,v}) (Realization signature.{u,v}) Unit Unit where
  unitName := `Reg.D5.S3.Estimation.DataProcessing.OrderedCoordinateSampling.MeanFailure.unit
  realizationName := `Reg.D5.S3.Estimation.DataProcessing.OrderedCoordinateSampling.MeanFailure.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.DataProcessing.OrderedCoordinateSampling
    definition := none
    coordinates := #[0,3,10,11,13,20,23]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body",
        "body","body","body","body","body","body","body","body","body","body","body",
        "fn","arg","arg","arg","body","arg","body","body","body","arg","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Estimation.DataProcessing.OrderedCoordinateSampling.MeanFailure
