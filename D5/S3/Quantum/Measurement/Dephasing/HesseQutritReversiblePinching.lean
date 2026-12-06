/- GID: D5/S3/Quantum/Measurement/Dephasing/HesseQutritReversiblePinching
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/Dephasing/HesseQutritReversiblePinching
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A controlled mixed qutrit realizes and reverses eight-dimensional partial pinching. -/

import D5.S3.QuantumContext.HesseSicCertificate
import D5.S3.Quantum.Information.PartialTraceMutualInformation
import D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped Matrix Kronecker BigOperators
open D5.S3.Quantum.Information.PartialTraceMutualInformation (partialTraceLeft)
open D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination (dephase)
open D5.S3.QuantumContext.HesseSicCertificate

namespace D5.S3.Quantum.Measurement.Dephasing.HesseQutritReversiblePinching

noncomputable section

private abbrev Qutrit := Matrix (Fin 3) (Fin 3) ℂ

private def rotation (z : ℂ) (P : Qutrit) : Qutrit :=
  1 + (z - 1) • P

private theorem scalar_cancel (z : ℂ) (hz : star z * z = 1) :
    (star z - 1) + (z - 1) + (star z - 1) * (z - 1) = 0 := by
  linear_combination hz

private theorem phaseRotation_unitary (z : ℂ) (hz : star z * z = 1) (P : Qutrit)
    (hself : Pᴴ = P) (hproj : P * P = P) : (rotation z P)ᴴ * rotation z P = 1 := by
  unfold rotation
  simp only [conjTranspose_add, conjTranspose_one, conjTranspose_smul, star_sub, star_one,
    hself, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hproj, smul_smul]
  rw [add_assoc, ← add_smul, ← add_smul, mul_comm (z - 1) (star z - 1),
    ← add_assoc (star z - 1), scalar_cancel _ hz, zero_smul, add_zero]

private theorem phaseRotation_trace (z : ℂ) (hz : star z * z = 1) (P Q : Qutrit)
    (hP : trace P = 1) (hQ : trace Q = 1) (hself : Qᴴ = Q)
    (hpq : trace (Q * P) = 1 / 4) :
    trace ((rotation z Q)ᴴ * rotation z P) / 3 = (2 + z + star z) / 4 := by
  unfold rotation
  simp only [conjTranspose_add, conjTranspose_one, conjTranspose_smul, star_sub, star_one,
    hself, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    trace_add, trace_smul, hP, hQ, hpq, smul_eq_mul, trace_one, Fintype.card_fin, Nat.cast_ofNat]
  linear_combination (1 / 12 : ℂ) * hz

private def projector (i : Fin 9) : Qutrit :=
  vecMulVec (hesseVector i) (star (hesseVector i))

private theorem hesse_inner (i j : Fin 9) :
    inner ℂ (hesseKet i) (hesseKet j) =
      star (hesseVector i) ⬝ᵥ hesseVector j := by
  simp only [hesseKet, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
    dotProduct, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

private theorem hesse_dot_self (i : Fin 9) :
    star (hesseVector i) ⬝ᵥ hesseVector i = 1 := by
  rw [← hesse_inner, inner_self_eq_norm_sq_to_K]
  have h := congrArg (fun t : ℝ => (t : ℂ)) (hesse_sic_certificate.1 i)
  push_cast at h
  exact h

private theorem projector_adjoint (i : Fin 9) : (projector i)ᴴ = projector i := by
  simp [projector, conjTranspose_vecMulVec]

private theorem projector_idempotent (i : Fin 9) :
    projector i * projector i = projector i := by
  rw [projector, vecMulVec_mul_vecMulVec, hesse_dot_self, one_smul]

private theorem projector_trace (i : Fin 9) : trace (projector i) = 1 := by
  rw [projector, trace_vecMulVec, dotProduct_comm, hesse_dot_self]

private theorem hesse_dot_star (i j : Fin 9) :
    hesseVector i ⬝ᵥ star (hesseVector j) =
      star (star (hesseVector i) ⬝ᵥ hesseVector j) := by
  simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

private theorem projector_pair_trace (i j : Fin 9) (h : i ≠ j) :
    trace (projector i * projector j) = (1 : ℂ) / 4 := by
  rw [projector, projector, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul,
    hesse_dot_star, ← hesse_inner]
  calc
    _ = (Complex.normSq (inner ℂ (hesseKet i) (hesseKet j)) : ℂ) := by
      exact_mod_cast Complex.mul_conj _
    _ = 1 / 4 := by
      rw [Complex.normSq_eq_norm_sq, hesse_sic_certificate.2.1 i j h]
      norm_num

/-- The joint phase rotates nine Hesse rays; its normalized trace Gram has a constant
off-diagonal, which is the coefficient of the surviving system coherence. -/
private theorem hesse_phase_rotation_certificate (z : ℂ) (hz : star z * z = 1) :
    (∀ i : Fin 9, (rotation z (projector i))ᴴ * rotation z (projector i) = 1) ∧
    (∀ i j : Fin 9, trace ((rotation z (projector j))ᴴ * rotation z (projector i)) / 3 =
      if i = j then 1 else (2 + z + star z) / 4) := by
  have unitary (i : Fin 9) :=
    phaseRotation_unitary z hz (projector i) (projector_adjoint i) (projector_idempotent i)
  refine ⟨unitary, ?_⟩
  intro i j
  by_cases h : i = j
  · subst j
    rw [unitary, trace_one, Fintype.card_fin]
    norm_num
  · simp only [h, ↓reduceIte]
    exact phaseRotation_trace z hz (projector i) (projector j) (projector_trace i)
      (projector_trace j) (projector_adjoint j) (projector_pair_trace j i (Ne.symm h))

private abbrev Joint := Matrix (Fin 3 × Fin 8) (Fin 3 × Fin 8) ℂ
private abbrev System := Matrix (Fin 8) (Fin 8) ℂ

private def eightRotation (z : ℂ) (i : Fin 8) : Qutrit :=
  rotation z (projector (Fin.castLE (by decide : 8 ≤ 9) i))

/-- The direct sum of the controlled qutrit phase operations along the system basis. -/
def controlled (z : ℂ) : Joint := blockDiagonal (eightRotation z)

private theorem controlled_unitary (z : ℂ) (hz : star z * z = 1) :
    (controlled z)ᴴ * controlled z = 1 := by
  unfold controlled
  rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  have h (i : Fin 8) : (eightRotation z i)ᴴ * eightRotation z i = 1 :=
    (hesse_phase_rotation_certificate z hz).1 _
  simp_rw [h]
  exact blockDiagonal_one

/-- The controlled output with a maximally mixed qutrit initially adjoined. -/
def encoded (z : ℂ) (ρ : System) : Joint :=
  controlled z * (((1 / 3 : ℂ) • (1 : Qutrit)) ⊗ₖ ρ) * (controlled z)ᴴ

private theorem decoder_recovers (z : ℂ) (hz : star z * z = 1) (ρ : System) :
    partialTraceLeft ((controlled z)ᴴ * encoded z ρ * controlled z) = ρ := by
  have h := controlled_unitary z hz
  unfold encoded
  simp only [Matrix.mul_assoc, h, Matrix.mul_one]
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  ext i j
  simp [partialTraceLeft]

private theorem encoded_entry (z : ℂ) (ρ : System) (a b : Fin 3) (i j : Fin 8) :
    encoded z ρ (a, i) (b, j) =
      (1 / 3 : ℂ) * ρ i j * (eightRotation z i * (eightRotation z j)ᴴ) a b := by
  simp only [encoded, controlled, blockDiagonal_conjTranspose, Matrix.mul_apply,
    ← Finset.univ_product_univ, Finset.sum_product, Matrix.blockDiagonal_apply,
    Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul,
    ite_mul, mul_ite, zero_mul, mul_zero]
  simp_rw [Matrix.one_apply, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hsum :
      (∑ x : Fin 3, eightRotation z i a x * ((if x = k then 1 / 3 else 0) * ρ i j)) =
        eightRotation z i a k * (1 / 3) * ρ i j := by
    rw [Finset.sum_eq_single k]
    · simp [mul_assoc]
    · intro x _ hx
      simp [hx]
    · simp
  rw [hsum]
  ring

private theorem reduced_channel (z : ℂ) (hz : star z * z = 1) (ρ : System) :
    partialTraceLeft (encoded z ρ) =
      Matrix.of (fun i j => ρ i j * if i = j then 1 else (2 + z + star z) / 4) := by
  ext i j
  simp only [partialTraceLeft, Matrix.of_apply, encoded_entry]
  rw [← Finset.mul_sum]
  change (1 / 3 : ℂ) * ρ i j * trace (eightRotation z i * (eightRotation z j)ᴴ) = _
  rw [trace_mul_comm]
  have htrace := (hesse_phase_rotation_certificate z hz).2
    (Fin.castLE (by decide : 8 ≤ 9) i) (Fin.castLE (by decide : 8 ≤ 9) j)
  change trace ((eightRotation z j)ᴴ * eightRotation z i) / 3 = _ at htrace
  have hcast : (Fin.castLE (by decide : 8 ≤ 9) i) =
      Fin.castLE (by decide : 8 ≤ 9) j ↔ i = j := by
    constructor
    · intro h
      exact Fin.ext (congrArg (fun a : Fin 9 => a.val) h)
    · exact congrArg _
  rw [if_congr hcast (by rfl) (by rfl)] at htrace
  rw [← htrace]
  ring

/-- A unit complex phase whose real part gives the prescribed pinching strength. -/
def pinchPhase (η : ℝ) : ℂ :=
  ⟨1 - 2 * η, 2 * Real.sqrt (η * (1 - η))⟩

private theorem pinchPhase_unit (η : ℝ) (hlo : 0 ≤ η) (hhi : η ≤ 1) :
    star (pinchPhase η) * pinchPhase η = 1 := by
  have hs := Real.sq_sqrt (mul_nonneg hlo (sub_nonneg.mpr hhi))
  apply Complex.ext
  · simp [pinchPhase, Complex.mul_re]
    nlinarith only [hs]
  · simp [pinchPhase, Complex.mul_im]
    ring

private theorem pinchPhase_factor (η : ℝ) :
    (2 + pinchPhase η + star (pinchPhase η)) / 4 = ((1 - η : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [pinchPhase]
    ring
  · simp [pinchPhase]

/-- A mixed qutrit and a controlled unitary implement computational-basis partial pinching.
Access to the joint output allows exact reversal on all system matrices. -/
theorem qutrit_reversible_partial_pinching (η : ℝ) (hlo : 0 ≤ η) (hhi : η ≤ 1) :
    star (pinchPhase η) * pinchPhase η = 1 ∧
      (controlled (pinchPhase η))ᴴ * controlled (pinchPhase η) = 1 ∧
      (∀ ρ : System, partialTraceLeft (encoded (pinchPhase η) ρ) = dephase η ρ) ∧
      ∀ ρ : System, partialTraceLeft ((controlled (pinchPhase η))ᴴ *
        encoded (pinchPhase η) ρ * controlled (pinchPhase η)) = ρ := by
  let z := pinchPhase η
  have hz : star z * z = 1 := pinchPhase_unit η hlo hhi
  have hfactor : (2 + z + star z) / 4 = ((1 - η : ℝ) : ℂ) := pinchPhase_factor η
  refine ⟨hz, controlled_unitary z hz, ?_, decoder_recovers z hz⟩
  intro ρ
  rw [reduced_channel z hz]
  ext i j
  simp only [Matrix.of_apply, dephase, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_apply, hfactor]
  by_cases h : i = j
  · subst j
    simp
    ring
  · simp only [h, ↓reduceIte, mul_zero, add_zero]
    ring

end

end D5.S3.Quantum.Measurement.Dephasing.HesseQutritReversiblePinching
