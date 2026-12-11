import D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredFiniteDeadline
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.ProjectionDiagnostics.MonitoredSurvival
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Source-bound deadline-survival readout for the monitored history. -/

open _root_.D5.S3.QuantumChannels.ProjectionDiagnostics
open MonitoredFiniteDeadline MonitoredReturnConservation CyclicMonitoredContraction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section
universe u

namespace Reg.D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredFiniteDeadline

open Reg.Support.ProjectionDiagnostics.MonitoredSurvival

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      (U : E ≃ₗᵢ[ℂ] E) (v : E) (_hv : ‖v‖ = 1) (N : ℕ),
    let d := Module.finrank ℂ (cyclicSpace U v)
    0 < d ∧
      (R.readout () ⟨E, inferInstance, inferInstance, U, v⟩ N = 0 ↔
        d ≤ N ∧ Orthonormal ℂ (fun i : Fin d => (U.toLinearMap ^ (i : ℕ)) v) ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ (U.toLinearMap ^ d) v = z • v) ∧
      (survivalProbability U v N = 0 →
        ∀ n : ℕ, (n < d → survivalProbability U v n = 1) ∧
          (d ≤ n → survivalProbability U v n = 0))

private theorem clockWitness :
    ∃ (p : Scope.{u}) (_hf : FiniteDimensional ℂ p.E),
      ‖p.v‖ = 1 ∧ survivalProbability p.U p.v 1 = 0 := by
  let I := ULift.{u} (Fin 1)
  let b := EuclideanSpace.basisFun I ℂ
  let v := b (ULift.up 0)
  let U := LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ I)
  have hv : ‖v‖ = 1 := b.orthonormal.norm_eq_one (ULift.up 0)
  refine ⟨⟨_, inferInstance, inferInstance, U, v⟩, inferInstance, hv, ?_⟩
  change survivalProbability U v 1 = 0
  simp [survivalProbability, monitoredHistory, monitoredStep, U,
    Submodule.starProjection_singleton, hv, inner_self_eq_norm_sq_to_K]

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨p, hF, hv, _⟩ := clockWitness.{u}
  have H := @h p.E _ _ hF p.U p.v hv 0
  have hle := (H.2.1.mp rfl).1
  exact (Nat.not_lt_of_ge hle) H.1

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  obtain ⟨p, hF, hv, h1⟩ := clockWitness.{u}
  have := FiniteDimensional.complete ℂ p.E
  have h0 := (monitored_return_conservation p.U p.v hv).1
  refine ⟨p, 0, 1, ?_⟩
  change survivalProbability p.U p.v 0 ≠ survivalProbability p.U p.v 1
  rw [h0, h1]
  exact one_ne_zero

def family :
    Registration arena.{u} (type_of% (@survival_zero_iff_phased_cycle.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@survival_zero_iff_phased_cycle.{u}, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@survival_zero_iff_phased_cycle.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredFiniteDeadline.unit
  realizationName := `Reg.D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredFiniteDeadline.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredFiniteDeadline
    definition := none
    coordinates := #[0, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["arg"] }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end Reg.D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredFiniteDeadline
