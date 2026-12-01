/- GID: D5/S3/Quantum/Measurement/UniformCertification/ExactIdentification
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/UniformCertification/ExactIdentification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two uniform bases determine a six-qubit pure state whose full uniform data admit a mixed state. -/

import D5.S3.Quantum.Measurement.UniformCertification.ComplexDistances
import D5.S3.Quantum.Measurement.UniformCertification.SingletAction
import D5.S3.Quantum.Measurement.UniformCertification.SingletSupport
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Measurement.UniformCertification

open Matrix BigOperators
open scoped Matrix ComplexOrder

noncomputable section

private abbrev castRat := algebraMap ℚ ℂ

private def s : ℂ := (Real.sqrt 596 : ℝ)

private lemma s_sq : s ^ 2 = 596 := by
  rw [s, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma s_ne : s ≠ 0 := by
  intro h
  have hs := s_sq
  rw [h] at hs
  norm_num at hs

/-- Unit amplitude of the target state. -/
def target (b : Bits 6) : ℂ := castRat (targetNumerator b) / s

/-- Mixed density in complex computational coordinates. -/
def competitor : Matrix (Bits 6) (Bits 6) ℂ := mixedState.map castRat

/-- The squared fidelity to a pure target, as a trace. -/
def fidelity {B : Type*} [Fintype B] (v : B → ℂ) (ρ : Matrix B B ℂ) : ℝ :=
  (trace (pureMatrix v * ρ)).re

private lemma target_pure : pureMatrix target = pureState.map castRat := by
  ext i j
  have hstar : star s = s := by simp [s]
  simp only [pureMatrix, vecMulVec_apply, Pi.star_apply, target, star_div₀, hstar, pureState,
    Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, pureNumerator, map_mul, map_inv₀, map_ofNat]
  have hc : star (castRat (targetNumerator j)) = castRat (targetNumerator j) := star_ratCast _
  rw [hc]
  field_simp [s_ne]
  linear_combination -(castRat (targetNumerator i) * castRat (targetNumerator j)) * s_sq

private lemma trace_cast {B : Type*} [Fintype B] (M : Matrix B B ℚ) :
    trace (M.map castRat) = castRat (trace M) := by
  simp only [trace, diag, Matrix.map_apply, map_sum]

private lemma target_unit : star target ⬝ᵥ target = 1 := by
  rw [dotProduct_comm, ← trace_vecMulVec]
  change trace (pureMatrix target) = 1
  rw [target_pure, trace_cast, pureState, trace_smul, target_norm]
  norm_num

private lemma competitor_trace : trace competitor = 1 := by
  rw [competitor, trace_cast, mixedState, trace_smul, mixed_trace]
  norm_num

private lemma target_fidelity : fidelity target competitor = 19798 / 22201 := by
  unfold fidelity competitor
  rw [target_pure, ← Matrix.map_mul, trace_cast, exact_fidelity]
  norm_num

private lemma columns_transpose :
    singletColumnsᵀ.map castRat = columnsᴴ := by
  ext i j
  exact (star_ratCast _).symm

private lemma target_eq_columns :
    target = columns *ᵥ (fun j => castRat (targetCoefficients j) / s) := by
  funext b
  simp only [target, targetNumerator, Matrix.mulVec, dotProduct, map_sum, map_mul,
    columns, Matrix.map_apply]
  change (∑ i, castRat (singletColumns b i) * castRat (targetCoefficients i)) / s =
    ∑ i, castRat (singletColumns b i) * (castRat (targetCoefficients i) / s)
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma pure_conjugate (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    parallel 6 U * pureMatrix target * (parallel 6 U)ᴴ = pureMatrix target := by
  rw [target_eq_columns]
  let z : Fin 5 → ℂ := fun j => castRat (targetCoefficients j) / s
  change parallel 6 U * pureMatrix (columns *ᵥ z) * (parallel 6 U)ᴴ = pureMatrix (columns *ᵥ z)
  have h : pureMatrix (columns *ᵥ z) = columns * pureMatrix z * columnsᴴ := by
    rw [pureMatrix, pureMatrix, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  rw [h]
  exact parallel_conjugate U hU _

private lemma mixed_conjugate (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    parallel 6 U * competitor * (parallel 6 U)ᴴ = competitor := by
  have he : competitor = (596 : ℂ)⁻¹ • (columns * mixedCoefficients.map castRat * columnsᴴ) := by
    ext i j
    simp only [competitor, mixedState, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
      map_inv₀, map_ofNat]
    rw [← columns_transpose, columns, ← Matrix.map_mul, ← Matrix.map_mul]
    rfl
  rw [he, Matrix.mul_smul, Matrix.smul_mul, parallel_conjugate U hU]

private lemma matching_born (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (b : Bits 6) :
    born U (pureMatrix target) b = born U competitor b := by
  unfold born
  rw [pure_conjugate U hU, mixed_conjugate U hU, target_pure]
  simp [competitor, pureState, mixedState, matching_diagonal]

private def hval (i j : Fin 2) : ℂ := (-1) ^ (i.val * j.val)

/-- The X-basis change is the single-qubit Hadamard. -/
def hadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  (↑(Real.sqrt 2) : ℂ)⁻¹ • of hval

private lemma sqrt2_sq : (↑(Real.sqrt 2) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma sqrt2_ne : (↑(Real.sqrt 2) : ℂ) ≠ 0 := by
  intro h
  have h' := sqrt2_sq
  rw [h] at h'
  norm_num at h'

private lemma hadamard_unitary : hadamard ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard, hval, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [sqrt2_ne] <;> linear_combination -sqrt2_sq

private lemma parallel_hadamard : parallel 6 hadamard = (1 / 8 : ℂ) • walsh.map castRat := by
  ext b c
  change (∏ j : Fin 6, (↑(Real.sqrt 2) : ℂ)⁻¹ * hval (b j) (c j)) = _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  simp only [Fintype.card_fin, hval, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    walsh, Matrix.of_apply, ← Finset.prod_pow_eq_pow_sum, inv_pow]
  have h6 : (↑(Real.sqrt 2) : ℂ) ^ 6 = 8 := by
    calc
      _ = ((↑(Real.sqrt 2) : ℂ) ^ 2) ^ 3 := by ring
      _ = _ := by rw [sqrt2_sq]; norm_num
  rw [h6, map_prod]
  simp only [map_pow, map_neg, map_one, one_div]

private lemma measured_support (v : Bits 6 → ℂ)
    (hz : ∀ b, born 1 (pureMatrix v) b = born 1 (pureMatrix target) b)
    (hx : ∀ b, born hadamard (pureMatrix v) b = born hadamard (pureMatrix target) b) :
    ∃ z : Fin 5 → ℂ, columns *ᵥ z = v := by
  have ht (b : Bits 6) (hb : weight b ≠ 3) : target b = 0 := by
    simp [target, target_support b hb]
  apply singlet_span
  · intro b hb
    have h := hz b
    simp only [born_pure, parallel_one, Matrix.one_mulVec, ht b hb, Complex.normSq_zero] at h
    exact Complex.normSq_eq_zero.mp h
  · intro b hb
    have h := hx b
    unfold born at h
    rw [pure_conjugate hadamard hadamard_unitary] at h
    change born hadamard (pureMatrix v) b = _ at h
    rw [born_pure, parallel_hadamard, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      Complex.normSq_mul] at h
    have hz' : ((pureMatrix target) b b).re = 0 := by
      simp [vecMulVec_apply, ht b hb]
    rw [hz'] at h
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num [Complex.normSq_apply]))

private def label (b : ℕ) : Bits 6 := fun i => ⟨(b / 2 ^ i.val) % 2, Nat.mod_lt _ (by decide)⟩

private def nineLabels : Fin 9 → ℕ := ![49, 35, 7, 41, 37, 25, 13, 19, 11]

private def distances : Matrix (Fin 9) (Fin 5) ℚ :=
  !![0,1,0,0,0; 0,0,-1,0,0; 0,0,0,0,1;
    1,-1,0,0,0; -1,0,1,0,0; -1,0,0,0,1;
    0,1,0,-1,0; 0,0,1,-1,0; 0,0,0,1,-1]

private lemma selected_rows (i : Fin 9) (j : Fin 5) :
    singletColumns (label (nineLabels i)) j = distances i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private lemma selected_target (i : Fin 9) :
    targetNumerator (label (nineLabels i)) ^ 2 =
      (![16, 9, 25, 49, 36, 64, 16, 25, 9] : Fin 9 → ℚ) i := by
  fin_cases i <;> decide +kernel

/-- The computational and Hadamard laws determine the target projector among all complex pure states. -/
theorem two_basis_unique (v : Bits 6 → ℂ)
    (hz : ∀ b, born 1 (pureMatrix v) b = born 1 (pureMatrix target) b)
    (hx : ∀ b, born hadamard (pureMatrix v) b = born hadamard (pureMatrix target) b) :
    pureMatrix v = pureMatrix target := by
  obtain ⟨z, hzv⟩ := measured_support v hz hx
  let u (j : Fin 5) := s * z j
  have h (i : Fin 9) :
      Complex.normSq ((distances.map castRat *ᵥ u) i) =
        ((![16, 9, 25, 49, 36, 64, 16, 25, 9] : Fin 9 → ℚ) i : ℝ) := by
    let b := label (nineLabels i)
    have hv := congrFun hzv b
    have hrow : (distances.map castRat *ᵥ u) i = s * v b := by
      rw [← hv]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, columns, u, ← selected_rows, b,
        Finset.mul_sum]
      change (∑ j, castRat (singletColumns (label (nineLabels i)) j) * (s * z j)) =
        ∑ j, s * (castRat (singletColumns (label (nineLabels i)) j) * z j)
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hp := hz b
    simp only [born_pure, parallel_one, Matrix.one_mulVec] at hp
    rw [hrow, Complex.normSq_mul, hp, target, ← Complex.normSq_mul]
    have hcancel : s * (castRat (targetNumerator b) / s) = castRat (targetNumerator b) := by
      field_simp [s_ne]
    rw [hcancel]
    have hr := congrArg (fun q : ℚ => (q : ℝ)) (selected_target i)
    simpa [Complex.normSq_apply, pow_two, b] using hr
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  norm_num [distances, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sub_eq_add_neg,
    add_comm, Complex.normSq_neg] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have negSub (a b : ℂ) : Complex.normSq (-a + b) = Complex.normSq (a - b) := by
    rw [show -a + b = -(a - b) by ring, Complex.normSq_neg]
  have h3' : Complex.normSq (u 0 - u 1) = 49 := by rw [show u 0 - u 1 = -u 1 + u 0 by ring]; exact h3
  have h4' : Complex.normSq (u 0 - u 2) = 36 := by rw [← negSub, add_comm]; exact h4
  have h5' : Complex.normSq (u 0 - u 4) = 64 := by simpa [negSub, add_comm] using h5
  have h6' : Complex.normSq (u 3 - u 1) = 16 := by rw [← negSub, add_comm]; exact h6
  have h7' : Complex.normSq (u 3 - u 2) = 25 := by rw [← negSub, add_comm]; exact h7
  have h8' : Complex.normSq (u 3 - u 4) = 9 := by simpa [sub_eq_add_neg, add_comm] using h8
  obtain ⟨w, hw, ha, hb, hc, hd, he⟩ :=
    complex_distances _ _ _ _ _ h0 h1 h2 h3' h4' h5' h6' h7' h8'
  have hu (j : Fin 5) : u j = castRat (targetCoefficients j) * w := by
    fin_cases j <;> norm_num [targetCoefficients, ← neg_mul] <;> assumption
  have hv : v = w • target := by
    rw [← hzv, target_eq_columns, ← Matrix.mulVec_smul]
    congr 1
    funext j
    have hj := hu j
    change s * z j = _ at hj
    change z j = w * (castRat (targetCoefficients j) / s)
    field_simp [s_ne]
    simpa [mul_comm] using hj
  have hphase : w * star w = 1 := by
    rw [mul_comm]
    change starRingEnd ℂ w * w = 1
    rw [← Complex.normSq_eq_conj_mul_self, hw]
    norm_num
  rw [hv]
  ext b c
  simp only [pureMatrix, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_mul]
  calc
    _ = (w * star w) * (target b * star (target c)) := by ring
    _ = _ := by rw [hphase, one_mul]

/-- Six-qubit exact identification under the purity promise and mixed-state ambiguity
for every labelled uniform measurement, with exact squared fidelity. -/
theorem six_qubit_exact :
    star target ⬝ᵥ target = 1 ∧ competitor.PosSemidef ∧ trace competitor = 1 ∧
    (∀ v : Bits 6 → ℂ,
      (∀ b, born 1 (pureMatrix v) b = born 1 (pureMatrix target) b) →
      (∀ b, born hadamard (pureMatrix v) b = born hadamard (pureMatrix target) b) →
      pureMatrix v = pureMatrix target) ∧
    (∀ U : Matrix (Fin 2) (Fin 2) ℂ, U ∈ Matrix.unitaryGroup (Fin 2) ℂ →
      ∀ b : Bits 6, born U (pureMatrix target) b = born U competitor b) ∧
    fidelity target competitor = 19798 / 22201 :=
  ⟨target_unit, mixed_positive, competitor_trace, two_basis_unique, matching_born, target_fidelity⟩

end
end D5.S3.Quantum.Measurement.UniformCertification
