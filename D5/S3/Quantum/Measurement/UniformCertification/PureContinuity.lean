/- GID: D5/S3/Quantum/Measurement/UniformCertification/PureContinuity
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/UniformCertification/PureContinuity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite pure-state measurement probabilities are uniformly controlled by squared fidelity. -/

import D5.S3.Quantum.Measurement.UniformCertification.UniformBorn
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Measurement.UniformCertification
open Matrix BigOperators
open scoped Matrix ComplexOrder
noncomputable section

lemma unitary_mass {B : Type*} [Fintype B] [DecidableEq B]
    (U : Matrix B B ℂ) (hU : U ∈ Matrix.unitaryGroup B ℂ) (v : B → ℂ) :
    mass (U *ᵥ v) = mass v := by
  have h : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp hU)
  apply Complex.ofReal_injective
  rw [mass_eq_normSq, mass_eq_normSq, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, h, Matrix.vecMul_one]

lemma pure_fidelity {B : Type*} [Fintype B] (v w : B → ℂ) :
    fidelity v (pureMatrix w) = Complex.normSq (star v ⬝ᵥ w) := by
  unfold fidelity
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, Matrix.vecMulVec_mulVec,
    smul_dotProduct]
  change ((v ⬝ᵥ star w) * (star v ⬝ᵥ w)).re = _
  have hh : v ⬝ᵥ star w = star (star v ⬝ᵥ w) := by
    rw [dotProduct_comm]
    exact Matrix.star_dotProduct w v
  rw [hh]
  change (starRingEnd ℂ (star v ⬝ᵥ w) * (star v ⬝ᵥ w)).re = _
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

lemma mass_smul {B : Type*} [Fintype B] (w : ℂ) (v : B → ℂ) :
    mass (w • v) = Complex.normSq w * mass v := by
  simp [mass, Complex.normSq_mul, Finset.mul_sum]

lemma mass_sub {B : Type*} [Fintype B] (v w : B → ℂ) :
    mass (v - w) = mass v + mass w - 2 * (star w ⬝ᵥ v).re := by
  simp only [mass, Pi.sub_apply, Complex.normSq_sub, dotProduct, Pi.star_apply,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Complex.re_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change 2 * (v i * star (w i)).re = 2 * (star (w i) * v i).re
  rw [mul_comm (v i)]

lemma phase_alignment {B : Type*} [Fintype B] (v w : B → ℂ)
    (hv : mass v = 1) (hw : mass w = 1) :
    ∃ c : ℂ, Complex.normSq c = 1 ∧
      mass (v - c • w) ≤ 2 * (1 - fidelity w (pureMatrix v)) := by
  let a := star w ⬝ᵥ v
  by_cases ha : a = 0
  · refine ⟨1, by norm_num, ?_⟩
    rw [one_smul, mass_sub, hv, hw, pure_fidelity]
    change 1 + 1 - 2 * a.re ≤ 2 * (1 - Complex.normSq a)
    norm_num [ha]
  · let c : ℂ := a / (‖a‖ : ℂ)
    have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    have hc : Complex.normSq c = 1 := by
      simp [c, Complex.normSq_eq_norm_sq, hn]
    have hinner : (star (c • w) ⬝ᵥ v) = (‖a‖ : ℂ) := by
      rw [show star (c • w) = star c • star w by ext i; simp [star_mul, mul_comm]]
      rw [smul_dotProduct]
      change star c * a = _
      simp only [c, star_div₀, Complex.star_def, Complex.conj_ofReal]
      rw [div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      push_cast
      field_simp
    refine ⟨c, hc, ?_⟩
    rw [mass_sub, mass_smul, hc, hw, hv, hinner, Complex.ofReal_re, pure_fidelity]
    change 1 + 1 * 1 - 2 * ‖a‖ ≤ 2 * (1 - Complex.normSq a)
    have hnon : 0 ≤ mass (v - c • w) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    rw [mass_sub, mass_smul, hc, hw, hv, hinner, Complex.ofReal_re] at hnon
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg a]

/-- A set of labelled outcomes has probability equal to the sum of its Born coordinates. -/
def eventProb {n : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Bits n → ℂ) (E : Finset (Bits n)) : ℝ :=
  ∑ b ∈ E, born U (pureMatrix v) b

private lemma event_diff_bound {B : Type*} [Fintype B] (E : Finset B) (v w : B → ℂ)
    (hv : mass v = 1) (hw : mass w = 1) :
    |(∑ b ∈ E, Complex.normSq (v b)) - (∑ b ∈ E, Complex.normSq (w b))| ≤
      2 * Real.sqrt (mass (v - w)) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ b ∈ E, |Complex.normSq (v b) - Complex.normSq (w b)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ E, ‖v b - w b‖ * (‖v b‖ + ‖w b‖) := by
      apply Finset.sum_le_sum
      intro b _
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
        show ‖v b‖ ^ 2 - ‖w b‖ ^ 2 = (‖v b‖ - ‖w b‖) * (‖v b‖ + ‖w b‖) by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v b‖ + ‖w b‖)]
      exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
    _ ≤ ∑ b : B, ‖v b - w b‖ * (‖v b‖ + ‖w b‖) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
    _ ≤ _ := by
      simp only [mul_add, Finset.sum_add_distrib]
      have h₁ := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun b => ‖v b - w b‖) (fun b => ‖v b‖)
      have h₂ := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun b => ‖v b - w b‖) (fun b => ‖w b‖)
      have he : (∑ b : B, ‖v b - w b‖ ^ 2) = mass (v - w) := by
        simp [mass, Complex.normSq_eq_norm_sq]
      have hv' : (∑ b : B, ‖v b‖ ^ 2) = 1 := by simpa [mass, Complex.normSq_eq_norm_sq] using hv
      have hw' : (∑ b : B, ‖w b‖ ^ 2) = 1 := by simpa [mass, Complex.normSq_eq_norm_sq] using hw
      rw [he, hv', Real.sqrt_one, mul_one] at h₁
      rw [he, hw', Real.sqrt_one, mul_one] at h₂
      linarith

lemma event_phase {n : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ) (v : Bits n → ℂ)
    (E : Finset (Bits n)) (c : ℂ) (hc : Complex.normSq c = 1) :
    eventProb U (c • v) E = eventProb U v E := by
  simp only [eventProb, born_pure, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    Complex.normSq_mul, hc, one_mul]

/-- For every uniform setting and outcome event, the change in probability is at most
two times the square root of twice the squared infidelity. -/
theorem event_fidelity_bound {n : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (v w : Bits n → ℂ) (E : Finset (Bits n)) (hv : mass v = 1) (hw : mass w = 1) :
    |eventProb U v E - eventProb U w E| ≤ 2 * Real.sqrt (2 * (1 - fidelity w (pureMatrix v))) := by
  obtain ⟨c, hc, hdist⟩ := phase_alignment v w hv hw
  rw [← event_phase U w E c hc]
  have hcm : mass (c • w) = 1 := by rw [mass_smul, hc, hw, one_mul]
  let T := parallel n U
  have hT := parallel_unitary n hU
  have h := event_diff_bound E (T *ᵥ v) (T *ᵥ (c • w))
    ((unitary_mass T hT v).trans hv) ((unitary_mass T hT _).trans hcm)
  rw [← Matrix.mulVec_sub, unitary_mass T hT] at h
  simp only [eventProb, born_pure]
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdist) (by norm_num))

end
end D5.S3.Quantum.Measurement.UniformCertification
