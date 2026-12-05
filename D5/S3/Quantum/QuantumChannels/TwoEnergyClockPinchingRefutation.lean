/- GID: D5/S3/Quantum/QuantumChannels/TwoEnergyClockPinchingRefutation
   generality: I
   mirror-B: D5/B/S3/Quantum/QuantumChannels/TwoEnergyClockPinchingRefutation
   mirror-E: none(waiver:three-path-clock-overlap-obstruction)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/QuantumChannels/TwoEnergyClockPinchingRefutation.claim; result=D5/S3/Quantum/QuantumChannels/TwoEnergyClockPinchingRefutation.result; claim=D5/S3/Quantum/QuantumChannels/TwoEnergyClockPinchingRefutation.claim
   digest: Three occupied paths distinguish positive scalar pinching from every two-energy proper-time clock even after arbitrary path rephasing. -/

import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace D5.S3.Quantum.QuantumChannels.TwoEnergyClockPinchingRefutation

/-- On path i the clock level of angular frequency ω acquires its proper-time phase
and the interferometer contributes a freely chosen level-independent phase. -/
def pathPhase (ω : ℝ) (τ θ : Fin 3 → ℝ) (i : Fin 3) : ℂ :=
  Complex.exp (((θ i - ω * τ i : ℝ) : ℂ) * Complex.I)

/-- Path coherence after tracing two clock energies with populations p and 1−p. -/
def clockGram (p ω₀ ω₁ : ℝ) (τ θ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j =>
    (p : ℂ) * pathPhase ω₀ τ θ i * star (pathPhase ω₀ τ θ j) +
    (1 - (p : ℂ)) * pathPhase ω₁ τ θ i * star (pathPhase ω₁ τ θ j)

/-- On three occupied paths scalar pinching preserves each diagonal entry
and multiplies every off-diagonal coherence by 1−η. -/
def pinchingGram (η : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => if i = j then 1 else 1 - (η : ℂ)

/-- Some positive physical pinching rate agrees on the complete coherence matrix
with a two-energy clock at suitable proper times and free path phases. -/
def claim : Prop :=
  ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
    ∃ (ω₀ ω₁ : ℝ) (τ θ : Fin 3 → ℝ), clockGram p ω₀ ω₁ τ θ = pinchingGram η

private theorem clock_det (p ω₀ ω₁ : ℝ) (τ θ : Fin 3 → ℝ) :
    (clockGram p ω₀ ω₁ τ θ).det = 0 := by
  rw [Matrix.det_fin_three]
  simp only [clockGram]
  ring

private theorem pinching_det (η : ℝ) :
    (pinchingGram η).det = ((η ^ 2 * (3 - 2 * η) : ℝ) : ℂ) := by
  rw [Matrix.det_fin_three]
  norm_num [pinchingGram]
  ring

/-- A two-energy proper-time clock cannot implement positive scalar pinching on three paths. -/
theorem result : ¬ claim := by
  rintro ⟨η, hη, hη₁, p, _, _, ω₀, ω₁, τ, θ, heq⟩
  have h := congrArg Matrix.det heq
  rw [clock_det, pinching_det] at h
  have hp : 0 < η ^ 2 * (3 - 2 * η) := mul_pos (pow_pos hη _) (by linarith)
  exact (ne_of_gt hp) (Complex.ofReal_injective (by simpa using h.symm))

end D5.S3.Quantum.QuantumChannels.TwoEnergyClockPinchingRefutation
