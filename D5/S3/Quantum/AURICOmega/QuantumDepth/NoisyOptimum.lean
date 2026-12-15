/- GID: D5/S3/Quantum/AURICOmega/QuantumDepth/NoisyOptimum
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Optimum with redraw and independent replacement. -/

import D5.S3.Quantum.AURICOmega.QuantumDepth.TwoCallOptimum
import D5.S3.Quantum.AURICOmega.QuantumDepth.Replacement

/-! Physical parallel reuse with redraw and independent signal replacement. -/

open Matrix Finset
open D5.S3.Quantum.AURICOmega.QuantumDepth.OneCall D5.S3.Quantum.AURICOmega.QuantumDepth.AxisDephasing D5.S3.Quantum.AURICOmega.QuantumDepth.TwoCallDensities
open D5.S3.Quantum.AURICOmega.QuantumDepth.TwoCallOptimum D5.S3.Quantum.AURICOmega.QuantumDepth.Replacement
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open scoped ComplexOrder

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.AURICOmega.QuantumDepth.NoisyOptimum

/-- A normalized pure input yields a maximally mixed two-signal state on the
common redraw and replacement branches. -/
theorem pure_common_output (ψ : Cell → ℂ)
    (hnorm : ∑ i : Cell, Complex.normSq (ψ i) = 1)
    (i j k l : Fin 4) :
    commonOutput (R := Unit) (fun x y => ψ (x.1,x.2.1) * star (ψ (y.1,y.2.1)))
      i j k l () () =
      (if i = j ∧ k = l then (1/16 : ℂ) else 0) := by
  have h : (∑ a : Fin 4, ∑ b : Fin 4, ψ (a,b) * star (ψ (a,b))) = 1 := by
    rw [← Fintype.sum_prod_type (fun x : Cell => ψ x * star (ψ x))]
    calc
      _ = ∑ i : Cell, (Complex.normSq (ψ i) : ℂ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Complex.normSq_eq_conj_mul_self, Complex.star_def, mul_comm]
      _ = 1 := by rw [← Complex.ofReal_sum, hnorm, Complex.ofReal_one]
  unfold commonOutput
  rw [h]

/-- Equal-prior success for a depth-independent readout on the redraw and
signal replacement branches, with independent replacement on each signal. -/
def noisySuccess (n : ℕ) (α η : ℝ) (ψ : Cell → ℂ) (E : Matrix Cell Cell ℂ) : ℝ :=
  let common := ((1/16 : ℂ) * E.trace).re
  let prob (ideal : ℝ) :=
    α*(1-η)^2*ideal + (1-α)*common +
      α*η*(1-η)*common + α*(1-η)*η*common + α*η^2*common
  (1 - prob (physicalLongDecision 0 ψ E) + prob (physicalLongDecision (n+1) ψ E))/2

private theorem noisySuccess_eq (n : ℕ) (α η : ℝ) (ψ : Cell → ℂ)
    (E : Matrix Cell Cell ℂ) :
    noisySuccess n α η ψ E = 1/2 + α*(1-η)^2*(physicalSuccess n ψ E-1/2) := by
  unfold noisySuccess physicalSuccess
  ring

/-- Reusing the word and retaining both signals are the only branches that
contribute advantage. This bound is attained by the same measurement as the
ideal experiment on an axis-pair input. -/
theorem noisy_two_call_optimum (n : ℕ) (α η : ℝ) (hα : 0 ≤ α)
    :
    let U := 1-(1-zeroResidueMass (n+2))^2/2
    let best := 1/2 + α*(1-η)^2*(U-1/2)
    (∀ (ψ : Cell → ℂ) (E : Matrix Cell Cell ℂ),
      (∑ x, Complex.normSq (ψ x) = 1) → E.PosSemidef →
      ((1 : Matrix Cell Cell ℂ)-E).PosSemidef → noisySuccess n α η ψ E ≤ best) ∧
    ∃ (ψ : Cell → ℂ) (E : Matrix Cell Cell ℂ),
      (∑ x, Complex.normSq (ψ x) = 1) ∧ E.PosSemidef ∧
      ((1 : Matrix Cell Cell ℂ)-E).PosSemidef ∧ noisySuccess n α η ψ E = best := by
  dsimp only
  constructor
  · intro ψ E hψ hE hcap
    rw [noisySuccess_eq]
    have upper := physical_two_call_upper n ψ hψ E hE hcap
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_right upper _) (mul_nonneg hα (sq_nonneg _))) _
  · let i : Cell := (1,1)
    let ψ : Cell → ℂ := fun x => (axisPairInput i x : ℂ)
    have hψ : ∑ x, Complex.normSq (ψ x) = 1 := by
      have h := axisPairInput_inner i i
      simp only [ite_true] at h
      have hc : ∑ x : Cell, ((axisPairInput i x * axisPairInput i x : ℚ) : ℝ) = 1 := by
        exact_mod_cast h
      simpa [ψ, Complex.normSq_apply, Rat.cast_mul] using hc
    obtain ⟨E, hE, hcap, attain⟩ := (physical_two_call_optimal_lines n ψ hψ).mpr
      ⟨i, by decide, 1, one_ne_zero, by simp [ψ]⟩
    exact ⟨ψ, E, hψ, hE, hcap, by rw [noisySuccess_eq, attain]⟩

end D5.S3.Quantum.AURICOmega.QuantumDepth.NoisyOptimum
