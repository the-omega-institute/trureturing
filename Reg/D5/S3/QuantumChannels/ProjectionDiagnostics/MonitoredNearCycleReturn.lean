import D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredNearCycleReturn
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

open _root_.D5.S3.QuantumChannels.ProjectionDiagnostics
open MonitoredNearCycleReturn MonitoredReturnConservation CyclicMonitoredContraction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section
open scoped InnerProductSpace
universe u
namespace Reg.D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredNearCycleReturn

abbrev Scope :=
  Σ E : Type u, Σ addE : NormedAddCommGroup E,
    letI := addE
    Σ _ : InnerProductSpace ℂ E, Σ _ : E ≃ₗᵢ[ℂ] E, E

abbrev Scope.E (p : Scope.{u}) := p.1
abbrev Scope.addE (p : Scope.{u}) : NormedAddCommGroup p.E := p.2.1
attribute [instance] Scope.addE
abbrev Scope.innerE (p : Scope.{u}) : InnerProductSpace ℂ p.E := p.2.2.1
attribute [instance] Scope.innerE
abbrev Scope.U (p : Scope.{u}) : p.E ≃ₗᵢ[ℂ] p.E := p.2.2.2.1
abbrev Scope.v (p : Scope.{u}) : p.E := p.2.2.2.2

abbrev signature := Reg.Support.UniverseSingleReadout.signature Scope.{u} (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature.{u} :=
  realize signature (fun _ p n => survivalProbability p.U p.v n) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      (U : E ≃ₗᵢ[ℂ] E) (v : E) (_hv : ‖v‖ = 1)
      (m : ℕ) (_hm : 1 ≤ m) (_hd : m + 1 = Module.finrank ℂ (cyclicSpace U v))
      (_hvan : ∀ j : ℕ, 0 < j → j < m → inner ℂ v ((U.toLinearMap ^ j) v) = 0),
    let r := ‖inner ℂ v ((U.toLinearMap ^ m) v)‖ ^ 2
    0 ≤ r ∧ r < 1 ∧
      (∀ N : ℕ, N < m → survivalProbability U v N = 1) ∧
      (∀ k : ℕ, R.readout () ⟨E, inferInstance, inferInstance, U, v⟩ (m + k) = (1 - r) * r ^ k) ∧
      (∀ N : ℕ, 0 < N → N < m → returnProbability U v N = 0) ∧
      returnProbability U v m = r ∧
      ∀ k : ℕ, returnProbability U v (m + k + 1) = (1 - r) ^ 2 * r ^ k

private theorem clockWitness :
    ∃ (p : Scope.{u}) (_hf : FiniteDimensional ℂ p.E),
      ‖p.v‖ = 1 ∧ 2 = Module.finrank ℂ (cyclicSpace p.U p.v) ∧
      inner ℂ p.v (p.U p.v) = 0 := by
  classical
  let I := ULift.{u} (Fin 2)
  let b := EuclideanSpace.basisFun I ℂ
  let i : I := ULift.up 0
  let j : I := ULift.up 1
  have hij : i ≠ j := by decide
  let U := b.equiv b (Equiv.swap i j)
  let v := b i
  have hUv : U v = b j := by simp [U, v]
  have hC : cyclicSpace U v = ⊤ := by
    apply top_unique
    rw [← b.toBasis.span_eq]
    apply Submodule.span_le.2
    rintro _ ⟨k, rfl⟩
    change b k ∈ cyclicSpace U v
    have hk : k = i ∨ k = j := by
      rcases k with ⟨k⟩
      fin_cases k <;> simp [i, j, I]
    rcases hk with rfl | rfl
    · exact initial_mem U v
    · rw [← hUv]
      exact unitary_mem U v (initial_mem U v)
  refine ⟨⟨_, inferInstance, inferInstance, U, v⟩, inferInstance, b.orthonormal.norm_eq_one i, ?_, ?_⟩
  · rw [hC, finrank_top, finrank_euclideanSpace]
    simp [I]
  · rw [hUv]
    exact b.orthonormal.inner_eq_zero hij

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨p, hF, hv, hd, hz⟩ := clockWitness.{u}
  have h' := (@h p.E _ _ hF p.U p.v hv 1 (by decide) hd (by omega)).2.2.2.1 0
  change (0 : ℝ) = (1 - ‖inner ℂ p.v (p.U p.v)‖ ^ 2) * _ at h'
  simp [hz] at h'

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  obtain ⟨p, hF, hv, hd, hz⟩ := clockWitness.{u}
  have h := @survival_of_vanishing_overlaps p.E _ _ hF p.U p.v hv 1 (by decide) hd (by omega)
  have h2 := h.2.2.2.1 1
  have h0 := h.2.2.1 0 (by decide)
  refine ⟨p, 0, 2, ?_⟩
  change survivalProbability p.U p.v 0 ≠ survivalProbability p.U p.v 2
  have he : ‖inner ℂ p.v ((p.U.toLinearMap ^ (1 : ℕ)) p.v)‖ ^ 2 = 0 := by
    simpa using hz
  simp only [he, zero_pow (by decide : (1 : ℕ) ≠ 0), sub_zero, mul_zero] at h2
  rw [h0, h2]
  exact one_ne_zero

def family : Registration arena.{u} (type_of% (@survival_of_vanishing_overlaps.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@survival_of_vanishing_overlaps.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@survival_of_vanishing_overlaps.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredNearCycleReturn.unit
  realizationName := `Reg.D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredNearCycleReturn.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p n => survivalProbability p.U p.v n)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredNearCycleReturn
    definition := none
    coordinates := #[0, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "arg", "arg", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["arg"] }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev realizationCarrier (m : ℕ) := EuclideanSpace ℂ (Fin (m + 1))

abbrev RealizationScope :=
  Σ m : ℕ, Σ _ : realizationCarrier m ≃ₗᵢ[ℂ] realizationCarrier m, realizationCarrier m

abbrev RealizationScope.U (p : RealizationScope) := p.2.1
abbrev RealizationScope.v (p : RealizationScope) := p.2.2

abbrev realizationSignature :=
  Reg.Support.UniverseSingleReadout.signature RealizationScope (fun _ => ℕ) (fun _ => ℝ)

def overlap : Realization realizationSignature :=
  realize realizationSignature (fun _ p j => ‖inner ℂ p.v ((p.U.toLinearMap ^ j) p.v)‖ ^ 2)
    (fun e => nomatch e)

private def badOverlap : Realization realizationSignature :=
  realize realizationSignature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev realizationArena : Arena where
  signature := realizationSignature
  Law R := ∀ (m : ℕ) (_hm : 1 ≤ m) (r : ℝ) (_hr0 : 0 ≤ r) (_hr1 : r < 1),
    ∃ (U : realizationCarrier m ≃ₗᵢ[ℂ] realizationCarrier m) (v : realizationCarrier m),
      ‖v‖ = 1 ∧ m + 1 = Module.finrank ℂ (cyclicSpace U v) ∧
      (∀ j : ℕ, 0 < j → j < m → inner ℂ v ((U.toLinearMap ^ j) v) = 0) ∧
      R.readout () ⟨m, U, v⟩ m = r

private theorem bad_overlap_law : ¬ realizationArena.Law badOverlap := by
  intro h
  obtain ⟨U, v, _, _, _, hz⟩ := h 1 (by decide) 0 (by norm_num) (by norm_num)
  exact one_ne_zero hz

private theorem overlap_dependence : ObservationalDependence realizationSignature overlap := by
  intro i
  obtain ⟨U, v, hv, _, _, hz⟩ :=
    realize_vanishing_overlaps 1 (by decide) 0 (by norm_num) (by norm_num)
  refine ⟨⟨1, U, v⟩, 0, 1, ?_⟩
  have hzero : ‖inner ℂ v ((U.toLinearMap ^ (0 : ℕ)) v)‖ ^ 2 = 1 := by
    simp [inner_self_eq_norm_sq_to_K, hv]
  change ‖inner ℂ v ((U.toLinearMap ^ (0 : ℕ)) v)‖ ^ 2 ≠
    ‖inner ℂ v ((U.toLinearMap ^ (1 : ℕ)) v)‖ ^ 2
  rw [hzero, hz]
  exact one_ne_zero

def realizationFamily :
    Registration realizationArena (type_of% (@realize_vanishing_overlaps)) where
  actual := overlap
  bridge := Iff.rfl
  variation := ⟨realize_vanishing_overlaps, badOverlap, bad_overlap_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    realizationArena.Law overlap badOverlap bad_overlap_law
  dependence := overlap_dependence

def realizationAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@realize_vanishing_overlaps) (Realization realizationSignature) Unit Unit where
  unitName := `Reg.D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredNearCycleReturn.realizationUnit
  realizationName := `Reg.D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredNearCycleReturn.realizationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨realizationArena⟩
  objectArena := .source ⟨realizationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source realizationArena ⟨realizationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize realizationSignature
    (fun _ p j => ‖inner ℂ p.v ((p.U.toLinearMap ^ j) p.v)‖ ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredNearCycleReturn
    definition := none
    coordinates := #[0, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["fn", "arg", "arg", "arg", "fn", "arg", "arg"] }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit
#print axioms realizationAudit

end Reg.D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredNearCycleReturn
