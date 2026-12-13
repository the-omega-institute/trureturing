/- GID: D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQutritPrescribedKernel
   generality: G
   mirror-B: D5/B/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQutritPrescribedKernel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Normalized Choi transport on a prescribed right kernel. -/

import D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel

open Matrix
open scoped BigOperators ComplexOrder

set_option autoImplicit false

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli.QutritKernelPhase

/-- Scores of all Frobenius-unit tests whose right kernel contains the prescribed vector. -/
noncomputable def rightKernelScores (q : Site → ℂ) : Set ℝ :=
  {L | ∃ B : Matrix Site Site ℂ, B *ᵥ q = 0 ∧ frobSq B = 1 ∧
    -(pairing sector2 B).re / 2 = L}

noncomputable def tripletMass (q : Site → ℂ) : ℝ :=
  ∑ i : Fin 3, Complex.normSq (q i.succ)

def tripletBilinear (q : Site → ℂ) : ℂ :=
  ∑ i : Fin 3, q i.succ ^ 2

noncomputable def relativePhase (q : Site → ℂ) : ℝ :=
  (star (q 0) ^ 2 * tripletBilinear q).re

/-- Physical pairings of the transported Frobenius-unit tests. -/
noncomputable def rightKernelPairings (c : Bool) (u : ℝ) (q : Site → ℂ) : Set ℂ :=
  {z | ∃ B : Matrix Site Site ℂ, B *ᵥ q = 0 ∧ frobSq B = 1 ∧
    pairing (normalizedChoi c (-u)) (unitFrame c * B * (unitFrame c)ᴴ) = z}

/-- Transport uses the canonical orientation and carries an attained sector maximum
to the sharp physical Choi minimum on the same prescribed support. -/
theorem sharp_transported_pairing (c : Bool) {q : Site → ℂ} {u L : ℝ}
    (hu : 0 ≤ u) (hL : IsGreatest (rightKernelScores q) L) :
    IsLeast (rightKernelPairings c u q)
      (((1 - 4 * u * L) / 16 : ℝ) : ℂ) := by
  have transport (B : Matrix Site Site ℂ) (hB : frobSq B = 1) :
      pairing (normalizedChoi c (-u)) (unitFrame c * B * (unitFrame c)ᴴ) =
        (((1 - 4 * u * (-(pairing sector2 B).re / 2)) / 16 : ℝ) : ℂ) := by
    rw [(normalized_rank_test_transport c (-u) B).2.2, hB]
    congr 1
    ring
  obtain ⟨B, hBq, hB, hBL⟩ := hL.1
  refine ⟨⟨B, hBq, hB, by rw [transport B hB, hBL]⟩, ?_⟩
  rintro z ⟨A, hAq, hA, rfl⟩
  rw [transport A hA, Complex.real_le_real]
  have h := hL.2 (show -(pairing sector2 A).re / 2 ∈ rightKernelScores q from
    ⟨A, hAq, hA, rfl⟩)
  linarith only [mul_le_mul_of_nonneg_left h hu]

end D5.S3.Quantum.QuantumChannels.CyclicPauli.QutritKernelPhase
