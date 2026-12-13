import D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredThreeProbeTail
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.ProjectionDiagnostics.MonitoredSurvival

/-! Source-bound return probabilities for delayed monitored identification. -/

open _root_.D5.S3.QuantumChannels.ProjectionDiagnostics
open MonitoredThreeProbeTail MonitoredReturnConservation CyclicMonitoredContraction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

open scoped InnerProductSpace

noncomputable section
universe u w

namespace Reg.D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredThreeProbeTail

private abbrev Space := EuclideanSpace ℂ (Fin 3)
private abbrev Step := Space ≃ₗᵢ[ℂ] Space

private abbrev signature :=
  Reg.Support.UniverseSingleReadout.signature (Step × Space) (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p n => returnProbability p.1 p.2 n) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev witnessArena : Arena where
  signature := signature
  Law R := ∃ (U V : Step) (v : Space), ‖v‖ = 1 ∧
    3 = Module.finrank ℂ (cyclicSpace U v) ∧
    3 = Module.finrank ℂ (cyclicSpace V v) ∧
    R.readout () (U, v) 1 = 1 / 4 ∧ returnProbability V v 1 = 1 / 4 ∧
    returnProbability U v 2 = 9 / 64 ∧ returnProbability V v 2 = 9 / 64 ∧
    returnProbability U v 3 = 225 / 1024 ∧ returnProbability V v 3 = 441 / 1024

private theorem zero_readout_fails : ¬ witnessArena.Law zeroReadout := by
  rintro ⟨U, V, v, _, _, _, h, _⟩
  change (0 : ℝ) = 1 / 4 at h
  norm_num at h

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  obtain ⟨U, V, v, _, _, _, ha, _, hb, _⟩ := two_probes_insufficient
  refine ⟨(U, v), 1, 2, ?_⟩
  change returnProbability U v 1 ≠ returnProbability U v 2
  rw [ha, hb]
  norm_num

def witnessFamily : Registration witnessArena (type_of% two_probes_insufficient) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨two_probes_insufficient, zeroReadout, zero_readout_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    witnessArena.Law actual zeroReadout zero_readout_fails
  dependence := dependence

def witnessAudit : Contract.Registration
    two_probes_insufficient (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredThreeProbeTail.witnessUnit
  realizationName := `Reg.D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredThreeProbeTail.witnessFamily
  realizationSource := none
  generated := false
  arena := .source ⟨witnessArena⟩
  objectArena := .source ⟨witnessArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source witnessArena ⟨witnessFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p n => returnProbability p.1 p.2 n)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredThreeProbeTail
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "arg", "body", "arg", "arg", "arg",
        "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["arg"] }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms witnessAudit

open Reg.Support.ProjectionDiagnostics.MonitoredSurvival (Scope)

private abbrev returnSignature := Reg.Support.ProjectionDiagnostics.MonitoredSurvival.signature.{u}

private def probabilities : Realization returnSignature.{u} :=
  realize returnSignature.{u} (fun _ p n => returnProbability p.U p.v n) (fun e => nomatch e)

private def negativeProbability : Realization returnSignature.{u} :=
  realize returnSignature.{u} (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev identificationArena : Arena where
  signature := returnSignature.{u}
  Law R := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      [CompleteSpace E] {F : Type w} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [FiniteDimensional ℂ F] (U : E ≃ₗᵢ[ℂ] E) (v : E) (_hv : ‖v‖ = 1)
      (V : F ≃ₗᵢ[ℂ] F) (z : F) (_hz : ‖z‖ = 1) (m : ℕ) (_hm : 1 ≤ m)
      (_hd : m + 2 = Module.finrank ℂ (cyclicSpace U v))
      (_hd' : m + 2 = Module.finrank ℂ (cyclicSpace V z))
      (_hvan : ∀ j : ℕ, 0 < j → j < m → inner ℂ v ((U.toLinearMap ^ j) v) = 0)
      (_hvan' : ∀ j : ℕ, 0 < j → j < m → inner ℂ z ((V.toLinearMap ^ j) z) = 0)
      (_h₀ : returnProbability U v m = returnProbability V z m)
      (_h₁ : returnProbability U v (m + 1) = returnProbability V z (m + 1))
      (_h₂ : 0 < returnProbability U v m → 0 < returnProbability U v (m + 1) →
        returnProbability U v (m + 2) = returnProbability V z (m + 2)),
    ∀ n : ℕ, 0 < n → R.readout () ⟨E, inferInstance, inferInstance, U, v⟩ n =
      returnProbability V z n

private theorem cycleWitness :
    ∃ (p : Scope.{u}) (_hf : FiniteDimensional ℂ p.E) (_hc : CompleteSpace p.E),
      ‖p.v‖ = 1 ∧ 3 = Module.finrank ℂ (cyclicSpace p.U p.v) ∧
      returnProbability p.U p.v 1 = 0 ∧ returnProbability p.U p.v 2 = 0 ∧
      returnProbability p.U p.v 3 = 1 := by
  classical
  let I := ULift.{u} (Fin 3)
  let b := EuclideanSpace.basisFun I ℂ
  let i : I := ULift.up 0
  let j : I := ULift.up 1
  let k : I := ULift.up 2
  have hij : i ≠ j := by decide
  have hik : i ≠ k := by decide
  have hjk : j ≠ k := by decide
  let U := b.equiv b ((Equiv.swap i j).trans (Equiv.swap i k))
  let v := b i
  have hUv : U v = b j := by simp [U, v, Equiv.swap_apply_of_ne_of_ne hij.symm hjk]
  have hUj : U (b j) = b k := by simp [U]
  have hUk : U (b k) = v := by
    simp [U, v, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
  have hC : cyclicSpace U v = ⊤ := by
    apply top_unique
    rw [← b.toBasis.span_eq]
    apply Submodule.span_le.2
    rintro _ ⟨q, rfl⟩
    have h₀ : b i ∈ cyclicSpace U v := initial_mem U v
    have h₁ : b j ∈ cyclicSpace U v := hUv ▸ unitary_mem U v h₀
    have h₂ : b k ∈ cyclicSpace U v := hUj ▸ unitary_mem U v h₁
    rcases q with ⟨q⟩
    fin_cases q <;> assumption
  have hv : ‖v‖ = 1 := b.orthonormal.norm_eq_one i
  have stepW (x : EuclideanSpace ℂ I) :
      monitoredStep U v x = U x - inner ℂ v (U x) • v := by
    change U x - (ℂ ∙ v).starProjection (U x) = _
    simp [Submodule.starProjection_singleton, hv]
  have hj : inner ℂ v (b j) = 0 := b.orthonormal.inner_eq_zero hij
  have hk : inner ℂ v (b k) = 0 := b.orthonormal.inner_eq_zero hik
  have hW₀ : monitoredStep U v v = b j := by rw [stepW, hUv, hj, zero_smul, sub_zero]
  have hW₁ : monitoredStep U v (b j) = b k := by
    rw [stepW, hUj, hk, zero_smul, sub_zero]
  have hhist : monitoredHistory U v 2 = b k := by
    simp only [monitoredHistory, pow_succ', pow_zero, mul_one, mul_apply_eq_comp]
    rw [hW₀, hW₁]
  refine ⟨⟨_, inferInstance, inferInstance, U, v⟩, inferInstance, inferInstance, hv, ?_, ?_, ?_, ?_⟩
  · change 3 = Module.finrank ℂ (cyclicSpace U v)
    rw [hC, finrank_top, finrank_euclideanSpace]
    simp [I]
  · change ‖inner ℂ v (U v)‖ ^ 2 = 0
    simp [hUv, hj]
  · change ‖inner ℂ v (U (monitoredHistory U v 1))‖ ^ 2 = 0
    have hh : monitoredHistory U v 1 = b j := by simpa [monitoredHistory] using hW₀
    simp [hh, hUj, hk]
  · change ‖inner ℂ v (U (monitoredHistory U v 2))‖ ^ 2 = 1
    simp [hhist, hUk, inner_self_eq_norm_sq_to_K, hv]

private theorem negative_probability_fails : ¬ identificationArena.{u,w}.Law negativeProbability := by
  intro h
  obtain ⟨p, hpF, hpC, hp, hpd, hp₁, hp₂, hp₃⟩ := cycleWitness.{u}
  obtain ⟨q, hqF, hqC, hq, hqd, hq₁, hq₂, hq₃⟩ := cycleWitness.{w}
  have h₁ := hp₁.trans hq₁.symm
  have h₂ := hp₂.trans hq₂.symm
  have hthird : 0 < returnProbability p.U p.v 1 → 0 < returnProbability p.U p.v 2 →
      returnProbability p.U p.v 3 = returnProbability q.U q.v 3 := by simp [hp₁]
  have hz := @h p.E _ _ hpF hpC q.E _ _ hqF p.U p.v hp q.U q.v hq 1 (by decide)
    hpd hqd (by omega) (by omega) h₁ h₂ hthird 1 (by decide)
  change (-1 : ℝ) = returnProbability q.U q.v 1 at hz
  rw [hq₁] at hz
  norm_num at hz

private theorem probability_dependence : ObservationalDependence returnSignature.{u} probabilities := by
  intro _
  obtain ⟨p, hpF, hpC, hp, hpd, hp₁, hp₂, hp₃⟩ := cycleWitness.{u}
  refine ⟨p, 1, 3, ?_⟩
  change returnProbability p.U p.v 1 ≠ returnProbability p.U p.v 3
  rw [hp₁, hp₃]
  exact zero_ne_one

def identificationFamily : Registration identificationArena.{u,w}
    (type_of% (@three_probes_determine.{u,w})) where
  actual := probabilities
  bridge := Iff.rfl
  variation := ⟨@three_probes_determine.{u,w}, negativeProbability, negative_probability_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    identificationArena.Law probabilities negativeProbability negative_probability_fails
  dependence := probability_dependence

def identificationAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@three_probes_determine.{u,w}) (Realization returnSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredThreeProbeTail.identificationUnit
  realizationName := `Reg.D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredThreeProbeTail.identificationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨identificationArena⟩
  objectArena := .source ⟨identificationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source identificationArena ⟨identificationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize returnSignature
    (fun _ p n => returnProbability p.U p.v n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredThreeProbeTail
    definition := none
    coordinates := #[0, 9, 10]
    readouts := #[{
      path := Array.replicate 26 "body" ++ #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["arg"] }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms identificationAudit

end Reg.D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredThreeProbeTail
