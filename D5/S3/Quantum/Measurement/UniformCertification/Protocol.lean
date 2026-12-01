/- GID: D5/S3/Quantum/Measurement/UniformCertification/Protocol
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/UniformCertification/Protocol
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite adaptive uniform measurement histories and their randomized acceptance probabilities. -/

import D5.S3.Quantum.Measurement.UniformCertification.ZeroPadding
import D5.S3.Quantum.Measurement.UniformCertification.Sampling
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Measurement.UniformCertification

open Matrix BigOperators MeasureTheory
open scoped Matrix ComplexOrder
noncomputable section

/-- The finite density matrices on the labelled register. -/
def Density {n : ℕ} (ρ : Matrix (Bits n) (Bits n) ℂ) : Prop :=
  ρ.PosSemidef ∧ trace ρ = 1

/-- Pure states are the outer products of arbitrary normalized complex amplitudes. -/
def Pure {n : ℕ} (ρ : Matrix (Bits n) (Bits n) ℂ) : Prop :=
  ∃ v : Bits n → ℂ, mass v = 1 ∧ ρ = pureMatrix v

lemma pure_density {n : ℕ} {ρ : Matrix (Bits n) (Bits n) ℂ} (h : Pure ρ) : Density ρ := by
  obtain ⟨v, hv, rfl⟩ := h
  refine ⟨Matrix.posSemidef_vecMulVec_self_star v, ?_⟩
  rw [Matrix.trace_vecMulVec, dotProduct_comm, ← mass_eq_normSq, hv]
  norm_num

lemma born_nonneg {n : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ)
    {ρ : Matrix (Bits n) (Bits n) ℂ} (hρ : Density ρ) (b : Bits n) : 0 ≤ born U ρ b :=
  (Complex.nonneg_iff.mp (hρ.1.mul_mul_conjTranspose_same (parallel n U)).diag_nonneg).1

lemma born_sum {n : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    {ρ : Matrix (Bits n) (Bits n) ℂ} (hρ : Density ρ) : ∑ b, born U ρ b = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp (parallel_unitary n hU)
  change (parallel n U)ᴴ * parallel n U = 1 at h
  unfold born
  rw [← Complex.re_sum]
  change (trace (parallel n U * ρ * (parallel n U)ᴴ)).re = _
  rw [Matrix.trace_mul_cycle, h]
  simp [hρ.2]

/-- A deterministic adaptive policy may choose any common unitary using the entire
previous labelled history. It may ignore any suffix after an early decision. -/
structure Policy (n T : ℕ) where
  setting : (j : Fin T) → (Fin j.val → Bits n) → Matrix.unitaryGroup (Fin 2) ℂ
  accept : (Fin T → Bits n) → Bool

/-- The Born law of the complete transcript under independent identical input copies. -/
def transcript {n T : ℕ} (P : Policy n T) (ρ : Matrix (Bits n) (Bits n) ℂ)
    (x : Fin T → Bits n) : ℝ :=
  ∏ j, born (P.setting j (fun a => x ⟨a.val, a.isLt.trans j.isLt⟩)).val ρ (x j)

/-- Acceptance is the sum of the probabilities of the accepting transcripts. -/
def acceptance {n T : ℕ} (P : Policy n T) (ρ : Matrix (Bits n) (Bits n) ℂ) : ℝ :=
  ∑ x, if P.accept x then transcript P ρ x else 0

/-- A randomized finite-copy policy chooses a deterministic history-dependent policy
using a classical random seed. Any probability law and measurable structure are allowed. -/
structure RandomPolicy (n T : ℕ) where
  measurableSpace : MeasurableSpace (Policy n T)
  law : @Measure (Policy n T) measurableSpace
  probability : @IsProbabilityMeasure (Policy n T) measurableSpace law
  measurableAcceptance : ∀ ρ : Matrix (Bits n) (Bits n) ℂ, Density ρ →
    @Measurable (Policy n T) ℝ measurableSpace (borel ℝ) (fun P => acceptance P ρ)

/-- Its expected acceptance probability. -/
def randomizedAcceptance {n T : ℕ} (P : RandomPolicy n T)
    (ρ : Matrix (Bits n) (Bits n) ℂ) : ℝ := by
  letI : MeasurableSpace (Policy n T) := P.measurableSpace
  exact ∫ p, acceptance p ρ ∂P.law

/-- Pointwise equality of the outcome laws implies equality of every adaptive transcript. -/
theorem adaptive_transcript {n T : ℕ} (P : Policy n T) (ρ σ : Matrix (Bits n) (Bits n) ℂ)
    (h : ∀ U : Matrix.unitaryGroup (Fin 2) ℂ, ∀ b, born U.val ρ b = born U.val σ b) :
    ∀ x, transcript P ρ x = transcript P σ x := by
  intro x
  unfold transcript
  exact Finset.prod_congr rfl fun j _ => h _ _

/-- Even arbitrary classical randomization preserves the indistinguishability of equal laws. -/
theorem adaptive_acceptance {n T : ℕ} (P : RandomPolicy n T)
    (ρ σ : Matrix (Bits n) (Bits n) ℂ)
    (h : ∀ U : Matrix.unitaryGroup (Fin 2) ℂ, ∀ b, born U.val ρ b = born U.val σ b) :
    randomizedAcceptance P ρ = randomizedAcceptance P σ := by
  have ha : ∀ p : Policy n T, acceptance p ρ = acceptance p σ := by
    intro p
    simp only [acceptance, adaptive_transcript p ρ σ h]
  unfold randomizedAcceptance
  simp_rw [ha]

def deterministic {n T : ℕ} (p : Policy n T) : RandomPolicy n T where
  measurableSpace := ⊤
  law := @Measure.dirac _ ⊤ p
  probability := by
    let : MeasurableSpace (Policy n T) := ⊤
    infer_instance
  measurableAcceptance := by
    intro ρ _
    exact fun s _ => trivial

lemma deterministic_acceptance {n T : ℕ} (p : Policy n T)
    (ρ : Matrix (Bits n) (Bits n) ℂ) :
    randomizedAcceptance (deterministic p) ρ = acceptance p ρ := by
  let : MeasurableSpace (Policy n T) := ⊤
  have : MeasurableSingletonClass (Policy n T) := ⟨fun _ => MeasurableSet.of_discrete⟩
  change (∫ q, acceptance q ρ ∂Measure.dirac p) = _
  exact integral_dirac _ _

/-- Completeness and soundness at the linked fidelity thresholds, for a state promise. -/
def Certifies {n : ℕ} (v : Bits n → ℂ) (ε : ℝ)
    (promise : Matrix (Bits n) (Bits n) ℂ → Prop) : Prop :=
  ∃ T : ℕ, ∃ P : RandomPolicy n T,
    (∀ ρ, Density ρ → promise ρ → 1 - ε < fidelity v ρ →
      2/3 ≤ randomizedAcceptance P ρ) ∧
    (∀ ρ, Density ρ → promise ρ → fidelity v ρ < 1 - 8 * n * Real.sqrt ε →
      randomizedAcceptance P ρ ≤ 1/3)

/-- The general operational interpretation of supplementary Conjecture 2, at linked cutoffs. -/
def claim : Prop :=
  ∀ n : ℕ, 0 < n → ∀ v : Bits n → ℂ, mass v = 1 →
    ∀ ε : ℝ, 0 < ε → ε < 1 / (64 * (n : ℝ)^2) →
      Certifies v ε Pure → Certifies v ε (fun _ => True)

lemma no_unpromised {n : ℕ} (v : Bits n → ℂ) (hv : mass v = 1)
    (ρ : Matrix (Bits n) (Bits n) ℂ) (hρ : Density ρ)
    (ε : ℝ) (he : 0 < ε) (hbad : fidelity v ρ < 1 - 8 * n * Real.sqrt ε)
    (h : ∀ U : Matrix.unitaryGroup (Fin 2) ℂ, ∀ b, born U.val (pureMatrix v) b = born U.val ρ b) :
    ¬ Certifies v ε (fun _ => True) := by
  rintro ⟨T, P, hc, hs⟩
  have hp : Density (pureMatrix v) := pure_density ⟨v, hv, rfl⟩
  have hf : fidelity v (pureMatrix v) = 1 := by
    rw [pure_fidelity, ← mass_eq_normSq, hv]
    norm_num
  have hi := hc _ hp trivial (by rw [hf]; linarith)
  have lo := hs _ hρ trivial hbad
  rw [adaptive_acceptance P _ _ h] at hi
  linarith

end
end D5.S3.Quantum.Measurement.UniformCertification
