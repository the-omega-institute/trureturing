import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Topology.QuadraticGauss.MarkedQuadraticGauss
import Mathlib.Algebra.Field.ULift
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.Rat

/-! Full source laws preserve all original types, hypotheses and conclusions.
The parameter domain of each observed scalar predicate contains its actual
source data coordinates and captured fixed dictionaries. No proof or dictionary
is treated as a freely varying coordinate. -/

noncomputable section

namespace Reg.D5.S3.Topology.QuadraticGauss.MarkedQuadraticGauss
open LeanInformationAudit
open _root_.D5.S3.Topology.QuadraticGauss.MarkedQuadraticGauss
open _root_.D5.S3.ConceptDynamics.InformationEscape
universe u v t s

abbrev signature (P : Type t) (X : P → Type s) : DependentFamily.Signature where
  Params := P
  State := X
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

def erased (P : Type t) (X : P → Type s) :
    DependentFamily.Realization (signature P X) :=
  DependentFamily.realize (signature P X) (fun _ _ _ => false) (fun a => nomatch a)

private theorem single_sensitivity {P : Type t} {X : P → Type s}
    (law : DependentFamily.Realization (signature P X) → Prop)
    (actual bad : DependentFamily.Realization (signature P X)) (hbad : ¬ law bad) :
    DependentFamily.Sensitivity ⟨signature P X, law⟩ actual := by
  classical
  constructor
  · intro i
    refine ⟨bad, ?_, ?_, hbad⟩
    · intro j hji
      exact (hji (@Subsingleton.elim Unit inferInstance j i)).elim
    · funext e
      exact nomatch e
  · intro a
    exact nomatch a

private structure Sample where
  H : Type u
  K : Type v
  [group : AddCommGroup H]
  [finite : Fintype H]
  [field : Field K]
  [charZero : CharZero K]
  polar : H → AddChar H K
  phase : QuadraticPhase polar
  symmetric : ∀ x y, polar x y = polar y x
  nondegenerate : ∀ x, x ≠ 0 → polar x ≠ 0

attribute [instance] Sample.group Sample.finite Sample.field Sample.charZero

private def point : Sample.{u,v} where
  H := ULift.{u} (ZMod 1)
  K := ULift.{v} ℚ
  charZero := {
    cast_injective := by
      classical
      intro m n h
      exact Nat.cast_injective (congrArg ULift.down h) }
  polar := 0
  phase := {
    value := fun _ => 1
    nonzero := fun _ => one_ne_zero
    quadratic := by intro x y; simp }
  symmetric := by intro x y; simp
  nondegenerate := by
    classical
    intro x hx
    exact (hx (Subsingleton.elim x 0)).elim

structure ScalarInputs where
  H : Type u
  K : Type v
  [group : AddCommGroup H]
  [finite : Fintype H]
  [field : Field K]
attribute [instance] ScalarInputs.group ScalarInputs.finite ScalarInputs.field

structure ObservationInputs where
  H : Type u
  K : Type v
  [group : AddCommGroup H]
  [finite : Fintype H]
  [field : Field K]
  polar : H → AddChar H K
  phase : QuadraticPhase polar
  marked : H
attribute [instance] ObservationInputs.group ObservationInputs.finite ObservationInputs.field

private def observedPoint : ObservationInputs.{u,v} :=
  { H := point.{u,v}.H, K := point.{u,v}.K, group := point.{u,v}.group,
    finite := point.{u,v}.finite, field := point.{u,v}.field,
    polar := point.{u,v}.polar, phase := point.{u,v}.phase, marked := 0 }

namespace Nonzero

def actual : DependentFamily.Realization (signature ScalarInputs.{u,v} (fun p => p.K)) :=
  DependentFamily.realize (signature ScalarInputs (fun p => p.K))
    (fun _ (p : ScalarInputs.{u,v}) (z : p.K) =>
      @decide (z ≠ 0) (Classical.propDecidable _)) (fun a => nomatch a)

abbrev arena : DependentFamily.Arena where
  signature := signature ScalarInputs.{u,v} (fun p => p.K)
  Law r := ∀ {H : Type u} {K : Type v} [AddCommGroup H] [Fintype H] [Field K]
    [CharZero K] {B : H → AddChar H K} (q : QuadraticPhase B)
    (_hs : ∀ x y, B x y = B y x) (_hnd : ∀ x, x ≠ 0 → B x ≠ 0) (a : H),
      r.readout () { H := H, K := K } (response q a) = true

abbrev sourceScope := type_of% (@response_ne_zero.{u,v})

theorem bridge : sourceScope.{u,v} ↔ arena.{u,v}.Law actual := by
  classical
  constructor
  · intro h H K group finite field charZero B q hs hnd a
    exact @decide_eq_true (response q a ≠ 0) (Classical.propDecidable _) (h q hs hnd a)
  · intro h H K group finite field charZero B q hs hnd a
    exact @of_decide_eq_true (response q a ≠ 0) (Classical.propDecidable _) (h q hs hnd a)

private theorem erased_fails :
    ¬ arena.{u,v}.Law (erased ScalarInputs (fun p => p.K)) := by
  classical
  intro h
  have impossible := h point.{u,v}.phase point.{u,v}.symmetric point.{u,v}.nondegenerate 0
  change false = true at impossible
  cases impossible

def family : DependentFamily.Registration arena.{u,v} sourceScope.{u,v} where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@response_ne_zero.{u,v}), erased _ _, erased_fails⟩
  sensitivity := single_sensitivity arena.Law actual (erased _ _) erased_fails
  dependence := by
    classical
    intro i
    refine ⟨{ H := ULift.{u} (ZMod 1), K := ULift.{v} ℚ },
      0, 1, ?_⟩
    change @decide ((0 : ULift.{v} ℚ) ≠ 0) (Classical.propDecidable _) ≠
      @decide ((1 : ULift.{v} ℚ) ≠ 0) (Classical.propDecidable _)
    simp

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@response_ne_zero.{u,v})
      (DependentFamily.Realization (signature ScalarInputs.{u,v} (fun p => p.K))) Unit Unit where
  unitName := `D5.S3.Topology.QuadraticGauss.MarkedQuadraticGauss.response_ne_zero.__information_unit
  realizationName := `Reg.D5.S3.Topology.QuadraticGauss.MarkedQuadraticGauss.Nonzero.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize (signature ScalarInputs (fun p => p.K))
    (fun _ (p : ScalarInputs.{u,v}) (z : p.K) =>
      @decide (z ≠ 0) (Classical.propDecidable _)) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.QuadraticGauss.MarkedQuadraticGauss
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Nonzero

namespace Normalized

def actual : DependentFamily.Realization
    (signature ObservationInputs.{u,v} (fun p => p.K)) :=
  DependentFamily.realize (signature ObservationInputs (fun p => p.K))
    (fun _ (p : ObservationInputs.{u,v}) (z : p.K) =>
      @decide (z = normalizedResponse p.phase p.marked)
      (Classical.propDecidable _)) (fun a => nomatch a)

abbrev arena : DependentFamily.Arena where
  signature := signature ObservationInputs.{u,v} (fun p => p.K)
  Law r := ∀ {H : Type u} {K : Type v} [AddCommGroup H] [Fintype H] [Field K]
    [CharZero K] {B : H → AddChar H K} (q : QuadraticPhase B)
    (_hs : ∀ x y, B x y = B y x) (_hnd : ∀ x, x ≠ 0 → B x ≠ 0)
    (χ : AddChar H K) (P : Set H),
      (∀ a ∈ P, r.readout () { H := H, K := K, polar := B, phase := q, marked := a }
        (normalizedResponse (twist q χ) a) = true) ↔ ∀ a ∈ P, χ a = 1

abbrev sourceScope := type_of% (@normalized_twist_iff.{u,v})

theorem bridge : sourceScope.{u,v} ↔ arena.{u,v}.Law actual := by
  classical
  constructor
  · intro h H K group finite field charZero B q hs hnd χ P
    simpa [actual, DependentFamily.realize] using h q hs hnd χ P
  · intro h H K group finite field charZero B q hs hnd χ P
    simpa [actual, DependentFamily.realize] using h q hs hnd χ P

private theorem erased_fails :
    ¬ arena.{u,v}.Law (erased ObservationInputs (fun p => p.K)) := by
  classical
  intro h
  have yes := (h point.{u,v}.phase point.{u,v}.symmetric point.{u,v}.nondegenerate 0 {0}).2
    (by intro a ha; simp)
  have impossible := yes 0 (Set.mem_singleton 0)
  change false = true at impossible
  cases impossible

private theorem point_response :
    normalizedResponse observedPoint.{u,v}.phase observedPoint.{u,v}.marked = 1 := by
  classical
  change normalizedResponse point.{u,v}.phase 0 = 1
  rw [normalizedResponse_eq point.{u,v}.phase point.{u,v}.symmetric point.{u,v}.nondegenerate]
  change (1 : ULift.{v} ℚ)⁻¹ = 1
  exact inv_one

def family : DependentFamily.Registration arena.{u,v} sourceScope.{u,v} where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@normalized_twist_iff.{u,v}), erased _ _, erased_fails⟩
  sensitivity := single_sensitivity arena.Law actual (erased _ _) erased_fails
  dependence := by
    classical
    intro i
    refine ⟨observedPoint, 0, 1, ?_⟩
    change @decide ((0 : observedPoint.{u,v}.K) =
      normalizedResponse observedPoint.{u,v}.phase observedPoint.{u,v}.marked) _ ≠
      @decide ((1 : observedPoint.{u,v}.K) =
      normalizedResponse observedPoint.{u,v}.phase observedPoint.{u,v}.marked) _
    rw [point_response]
    simp

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@normalized_twist_iff.{u,v})
      (DependentFamily.Realization (signature ObservationInputs.{u,v} (fun p => p.K)))
      Unit Unit where
  unitName := `D5.S3.Topology.QuadraticGauss.MarkedQuadraticGauss.normalized_twist_iff.__information_unit
  realizationName := `Reg.D5.S3.Topology.QuadraticGauss.MarkedQuadraticGauss.Normalized.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize (signature ObservationInputs (fun p => p.K))
    (fun _ (p : ObservationInputs.{u,v}) (z : p.K) =>
      @decide (z = normalizedResponse p.phase p.marked)
      (Classical.propDecidable _)) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.QuadraticGauss.MarkedQuadraticGauss
    definition := none
    coordinates := #[0, 1, 6, 7, 12]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Normalized

namespace Absolute

def actual : DependentFamily.Realization
    (signature ObservationInputs.{u,v} (fun p => p.K)) :=
  DependentFamily.realize (signature ObservationInputs (fun p => p.K))
    (fun _ (p : ObservationInputs.{u,v}) (z : p.K) => @decide (z = response p.phase p.marked)
      (Classical.propDecidable _)) (fun a => nomatch a)

abbrev arena : DependentFamily.Arena where
  signature := signature ObservationInputs.{u,v} (fun p => p.K)
  Law r := ∀ {H : Type u} {K : Type v} [AddCommGroup H] [Fintype H] [Field K]
    [CharZero K] {B : H → AddChar H K} (q : QuadraticPhase B)
    (_hs : ∀ x y, B x y = B y x) (_hnd : ∀ x, x ≠ 0 → B x ≠ 0)
    (t : H) (P : Set H),
      (∀ a ∈ P, r.readout () { H := H, K := K, polar := B, phase := q, marked := a }
        (response (twist q (B t)) a) = true) ↔ ∀ a ∈ P, q t * B a t = 1

abbrev sourceScope := type_of% (@absolute_twist_iff.{u,v})

theorem bridge : sourceScope.{u,v} ↔ arena.{u,v}.Law actual := by
  classical
  constructor
  · intro h H K group finite field charZero B q hs hnd t P
    simpa [actual, DependentFamily.realize] using h q hs hnd t P
  · intro h H K group finite field charZero B q hs hnd t P
    simpa [actual, DependentFamily.realize] using h q hs hnd t P

private theorem erased_fails :
    ¬ arena.{u,v}.Law (erased ObservationInputs (fun p => p.K)) := by
  classical
  intro h
  have yes := (h point.{u,v}.phase point.{u,v}.symmetric point.{u,v}.nondegenerate 0 {0}).2
    (by
      intro a ha
      change (1 : ULift.{v} ℚ) * 1 = 1
      exact mul_one 1)
  have impossible := yes 0 (Set.mem_singleton 0)
  change false = true at impossible
  cases impossible

private theorem point_response :
    response observedPoint.{u,v}.phase observedPoint.{u,v}.marked ≠ 0 :=
  response_ne_zero point.{u,v}.phase point.{u,v}.symmetric point.{u,v}.nondegenerate 0

def family : DependentFamily.Registration arena.{u,v} sourceScope.{u,v} where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@absolute_twist_iff.{u,v}), erased _ _, erased_fails⟩
  sensitivity := single_sensitivity arena.Law actual (erased _ _) erased_fails
  dependence := by
    classical
    intro i
    refine ⟨observedPoint, 0, response observedPoint.{u,v}.phase observedPoint.{u,v}.marked, ?_⟩
    change @decide ((0 : observedPoint.{u,v}.K) =
      response observedPoint.{u,v}.phase observedPoint.{u,v}.marked) _ ≠
      @decide (response observedPoint.{u,v}.phase observedPoint.{u,v}.marked =
      response observedPoint.{u,v}.phase observedPoint.{u,v}.marked) _
    simp [Ne.symm point_response]

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@absolute_twist_iff.{u,v})
      (DependentFamily.Realization (signature ObservationInputs.{u,v} (fun p => p.K)))
      Unit Unit where
  unitName := `D5.S3.Topology.QuadraticGauss.MarkedQuadraticGauss.absolute_twist_iff.__information_unit
  realizationName := `Reg.D5.S3.Topology.QuadraticGauss.MarkedQuadraticGauss.Absolute.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize (signature ObservationInputs (fun p => p.K))
    (fun _ (p : ObservationInputs.{u,v}) (z : p.K) => @decide (z = response p.phase p.marked)
      (Classical.propDecidable _)) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.QuadraticGauss.MarkedQuadraticGauss
    definition := none
    coordinates := #[0, 1, 6, 7, 12]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Absolute

namespace Translation

def actual : DependentFamily.Realization
    (signature ObservationInputs.{u,v} (fun p => p.K)) :=
  DependentFamily.realize (signature ObservationInputs (fun p => p.K))
    (fun _ (p : ObservationInputs.{u,v}) (z : p.K) =>
      @decide (z * p.phase p.marked = response p.phase 0)
      (Classical.propDecidable _)) (fun a => nomatch a)

abbrev arena : DependentFamily.Arena where
  signature := signature ObservationInputs.{u,v} (fun p => p.K)
  Law r := ∀ {H : Type u} {K : Type v} [AddCommGroup H] [Fintype H] [Field K] [CharZero K]
    {B : H → AddChar H K} (q : QuadraticPhase B)
    (_hs : ∀ x y, B x y = B y x) (a : H),
      r.readout () { H := H, K := K, polar := B, phase := q, marked := a }
        (response q a) = true

abbrev sourceScope := type_of% (@response_mul_phase.{u,v})

theorem bridge : sourceScope.{u,v} ↔ arena.{u,v}.Law actual := by
  classical
  constructor
  · intro h H K group finite field charZero B q hs a
    exact decide_eq_true (h q hs a)
  · intro h H K group finite field charZero B q hs a
    exact of_decide_eq_true (h q hs a)

private theorem erased_fails :
    ¬ arena.{u,v}.Law (erased ObservationInputs (fun p => p.K)) := by
  classical
  intro h
  have impossible := h point.{u,v}.phase point.{u,v}.symmetric 0
  change false = true at impossible
  cases impossible

def family : DependentFamily.Registration arena.{u,v} sourceScope.{u,v} where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@response_mul_phase.{u,v}), erased _ _, erased_fails⟩
  sensitivity := single_sensitivity arena.Law actual (erased _ _) erased_fails
  dependence := by
    classical
    intro i
    refine ⟨observedPoint, 0, response observedPoint.{u,v}.phase 0, ?_⟩
    have hzero : response observedPoint.{u,v}.phase 0 ≠ 0 :=
      response_ne_zero point.{u,v}.phase point.{u,v}.symmetric point.{u,v}.nondegenerate 0
    have bad : actual.readout i observedPoint (0 : observedPoint.{u,v}.K) = false := by
      apply @decide_eq_false _ (Classical.propDecidable _)
      intro h
      change (0 : observedPoint.{u,v}.K) *
        observedPoint.{u,v}.phase observedPoint.{u,v}.marked =
          response observedPoint.{u,v}.phase 0 at h
      have hm : (0 : observedPoint.{u,v}.K) *
          observedPoint.{u,v}.phase observedPoint.{u,v}.marked = 0 := zero_mul _
      exact hzero (h.symm.trans hm)
    have good : actual.readout i observedPoint (response observedPoint.{u,v}.phase 0) = true :=
      @decide_eq_true _ (Classical.propDecidable _)
        (response_mul_phase point.{u,v}.phase point.{u,v}.symmetric 0)
    rw [bad, good]
    exact Bool.false_ne_true

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@response_mul_phase.{u,v})
      (DependentFamily.Realization (signature ObservationInputs.{u,v} (fun p => p.K)))
      Unit Unit where
  unitName := `D5.S3.Topology.QuadraticGauss.MarkedQuadraticGauss.response_mul_phase.__information_unit
  realizationName := `Reg.D5.S3.Topology.QuadraticGauss.MarkedQuadraticGauss.Translation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize (signature ObservationInputs (fun p => p.K))
    (fun _ (p : ObservationInputs.{u,v}) (z : p.K) =>
      @decide (z * p.phase p.marked = response p.phase 0)
      (Classical.propDecidable _)) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.QuadraticGauss.MarkedQuadraticGauss
    definition := none
    coordinates := #[0, 1, 6, 7, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Translation

namespace Reciprocal

def actual : DependentFamily.Realization
    (signature ObservationInputs.{u,v} (fun p => p.K)) :=
  DependentFamily.realize (signature ObservationInputs (fun p => p.K))
    (fun _ (p : ObservationInputs.{u,v}) (z : p.K) => @decide (z = (p.phase p.marked)⁻¹)
      (Classical.propDecidable _)) (fun a => nomatch a)

abbrev arena : DependentFamily.Arena where
  signature := signature ObservationInputs.{u,v} (fun p => p.K)
  Law r := ∀ {H : Type u} {K : Type v} [AddCommGroup H] [Fintype H] [Field K]
    [CharZero K] {B : H → AddChar H K} (q : QuadraticPhase B)
    (_hs : ∀ x y, B x y = B y x) (_hnd : ∀ x, x ≠ 0 → B x ≠ 0) (a : H),
      r.readout () { H := H, K := K, polar := B, phase := q, marked := a }
        (normalizedResponse q a) = true

abbrev sourceScope := type_of% (@normalizedResponse_eq.{u,v})

theorem bridge : sourceScope.{u,v} ↔ arena.{u,v}.Law actual := by
  classical
  constructor
  · intro h H K group finite field charZero B q hs hnd a
    exact decide_eq_true (h q hs hnd a)
  · intro h H K group finite field charZero B q hs hnd a
    exact of_decide_eq_true (h q hs hnd a)

private theorem erased_fails :
    ¬ arena.{u,v}.Law (erased ObservationInputs (fun p => p.K)) := by
  classical
  intro h
  have impossible := h point.{u,v}.phase point.{u,v}.symmetric point.{u,v}.nondegenerate 0
  change false = true at impossible
  cases impossible

def family : DependentFamily.Registration arena.{u,v} sourceScope.{u,v} where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@normalizedResponse_eq.{u,v}), erased _ _, erased_fails⟩
  sensitivity := single_sensitivity arena.Law actual (erased _ _) erased_fails
  dependence := by
    classical
    intro i
    let z := (observedPoint.{u,v}.phase observedPoint.{u,v}.marked)⁻¹
    refine ⟨observedPoint, 0, z, ?_⟩
    have hz : z ≠ 0 := inv_ne_zero (observedPoint.{u,v}.phase.nonzero _)
    have bad : actual.readout i observedPoint (0 : observedPoint.{u,v}.K) = false :=
      @decide_eq_false _ (Classical.propDecidable _) (Ne.symm hz)
    have good : actual.readout i observedPoint z = true :=
      @decide_eq_true _ (Classical.propDecidable _) rfl
    rw [bad, good]
    exact Bool.false_ne_true

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@normalizedResponse_eq.{u,v})
      (DependentFamily.Realization (signature ObservationInputs.{u,v} (fun p => p.K)))
      Unit Unit where
  unitName := `D5.S3.Topology.QuadraticGauss.MarkedQuadraticGauss.normalizedResponse_eq.__information_unit
  realizationName := `Reg.D5.S3.Topology.QuadraticGauss.MarkedQuadraticGauss.Reciprocal.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize (signature ObservationInputs (fun p => p.K))
    (fun _ (p : ObservationInputs.{u,v}) (z : p.K) => @decide (z = (p.phase p.marked)⁻¹)
      (Classical.propDecidable _)) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.QuadraticGauss.MarkedQuadraticGauss
    definition := none
    coordinates := #[0, 1, 6, 7, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reciprocal
end Reg.D5.S3.Topology.QuadraticGauss.MarkedQuadraticGauss
