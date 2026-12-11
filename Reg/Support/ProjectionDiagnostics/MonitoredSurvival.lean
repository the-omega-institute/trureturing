import D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredReturnConservation
import Reg.Support.UniverseSingleReadout

/-! Shared single-readout family for monitored survival probabilities. -/

open _root_.D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredReturnConservation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section
universe u

namespace Reg.Support.ProjectionDiagnostics.MonitoredSurvival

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

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

end Reg.Support.ProjectionDiagnostics.MonitoredSurvival
