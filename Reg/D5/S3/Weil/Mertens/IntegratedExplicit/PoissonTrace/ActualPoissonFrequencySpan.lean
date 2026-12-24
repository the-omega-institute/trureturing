import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonFrequencySpan
import Reg.Support.DependentFamily

/-! Source-equivalence evidence for frequency density and exact signed lengths. -/

noncomputable section

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonWidth
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonFrequencySpan

namespace Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonFrequencySpan

private theorem not_dense_constant {I : Type*} (c : ℝ) :
    ¬ Dense (AddSubgroup.closure (Set.range (fun _ : I => c)) : Set ℝ) := by
  intro hd
  have hle : AddSubgroup.closure (Set.range (fun _ : I => c)) ≤
      AddSubgroup.zmultiples c := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact AddSubgroup.mem_zmultiples c
  have h := hd.mono (show (AddSubgroup.closure (Set.range (fun _ : I => c)) : Set ℝ) ⊆
      (AddSubgroup.zmultiples c : Set ℝ) from hle)
  exact not_denseRange_zsmul h

universe u

namespace Generic

abbrev signature : Signature where
  Params := Σ I : Type u, Σ _ : I → ℝ, I → ℝ
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p => p.2.2) Empty.elim

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) Empty.elim

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {I : Type u} (w γ : I → ℝ),
    (∀ T : ℝ, 0 < T → ¬ Function.Periodic (trace w γ) T) →
      Dense (AddSubgroup.closure (Set.range (R.readout () ⟨I, w, γ⟩)) : Set ℝ)

private theorem bridge : (type_of% @dense_frequency_span.{u}) ↔ arena.{u}.Law actual :=
  Iff.rfl

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let w : ULift.{u} ℕ → ℝ := fun i => actualWeight 1 i.down
  let γ : ULift.{u} ℕ → ℝ := fun i => actualFrequency i.down
  have he (s : ℝ) : trace w γ s = actualTrace 1 s := by
    unfold trace actualTrace
    exact Equiv.ulift.tsum_eq (fun i : ℕ => actualWeight 1 i * Real.cos (actualFrequency i * s))
  have ha (T : ℝ) (hT : 0 < T) : ¬ Function.Periodic (trace w γ) T := by
    intro hp
    have ht : Function.Periodic (actualTrace 1) T := fun t => by
      simpa only [he] using hp t
    exact hT.ne' ((actualTrace_periodic_iff (by norm_num)).mp ht)
  exact not_dense_constant (I := ULift.{u} ℕ) 0 (h w γ ha)

def source : Registration arena (type_of% @dense_frequency_span.{u}) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@dense_frequency_span.{u}), rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨ULift.{u} ℕ, fun _ => 1, fun i => i.down⟩, ⟨0⟩, ⟨1⟩, ?_⟩
    norm_num [actual, realize]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@dense_frequency_span.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonFrequencySpan.Generic.unit
  realizationName :=
    `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonFrequencySpan.Generic.source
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
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonFrequencySpan
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false } ] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Generic

namespace Actual

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ => actualFrequency) Empty.elim

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) Empty.elim

abbrev arena : Arena where
  signature := signature
  Law R := Dense (AddSubgroup.closure (Set.range (R.readout () ())) : Set ℝ)

private theorem bridge : (type_of% @actual_frequency_span_dense) ↔ arena.Law actual :=
  Iff.rfl

private theorem rejected_law : ¬ arena.Law rejected :=
  not_dense_constant 0

private theorem dependence : ObservationalDependence signature actual := by
  rintro ⟨⟩
  by_contra! h
  have he : actualFrequency = fun _ => actualFrequency 0 := by
    funext i
    exact h () i 0
  have hd := actual_frequency_span_dense
  rw [he] at hd
  exact not_dense_constant (actualFrequency 0) hd

def source : Registration arena (type_of% @actual_frequency_span_dense) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@actual_frequency_span_dense), rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actual_frequency_span_dense) (Realization signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonFrequencySpan.Actual.unit
  realizationName :=
    `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonFrequencySpan.Actual.source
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
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonFrequencySpan
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false } ] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Actual

namespace ExactCount

abbrev arena : Arena where
  signature := Actual.signature
  Law R := ∀ {a b : ℝ}, a < b →
    let γ := R.readout () ()
    ∃ N : ℕ, ∀ n ≥ N, ∃ l r : List ℕ, l.length + r.length = n ∧
      (l.map γ).sum - (r.map γ).sum ∈ Set.Ioo a b

private theorem rejected_law : ¬ arena.Law Actual.rejected := by
  intro h
  obtain ⟨N, hN⟩ := h (a := 0) (b := 1) zero_lt_one
  obtain ⟨l, r, _, hmem⟩ := hN N le_rfl
  have sum_zero (indices : List ℕ) : (indices.map (fun _ => (0 : ℝ))).sum = 0 := by
    induction indices with
    | nil => rfl
    | cons i rest ih => simp only [List.map_cons, List.sum_cons, ih, zero_add]
  change (l.map (fun _ => (0 : ℝ))).sum - (r.map (fun _ => (0 : ℝ))).sum ∈
    Set.Ioo (0 : ℝ) 1 at hmem
  rw [sum_zero l, sum_zero r, sub_self] at hmem
  exact (lt_irrefl 0) hmem.1

def source : Registration arena (type_of% @actual_eventually_every_gate_count) where
  actual := Actual.actual
  bridge := Iff.rfl
  variation := ⟨@actual_eventually_every_gate_count, Actual.rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨Actual.rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := Actual.dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actual_eventually_every_gate_count) (Realization Actual.signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonFrequencySpan.ExactCount.unit
  realizationName :=
    `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonFrequencySpan.ExactCount.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Actual.signature Actual.actual.readout Actual.actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonFrequencySpan
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExactCount

end Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonFrequencySpan
