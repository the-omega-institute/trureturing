/- GID: D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicPositiveQutritPositivity
   generality: I
   mirror-B: D5/B/S3/Quantum/QuantumChannels/CyclicPauli/CyclicPositiveQutritPositivity
   mirror-E: none(waiver:kernel-checked-inner-product-proof)
   anchors: []
   utility: none
   digest: A right-support estimate and an explicit rank-three witness give the sharp positive qutrit cutoff. -/

import D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicQubitPositivity

/-!
# Sharp positive qutrit-amplified positivity for the calibrated cyclic map
-/

open Matrix
open scoped ComplexOrder

set_option autoImplicit false

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli

private noncomputable def d : ℝ := (1 + Real.sqrt 33) / 2

private noncomputable def z : ℂ := Complex.I * (Real.sqrt 3 : ℂ)

/-- The positive endpoint block from the sector proof. -/
private noncomputable def positiveQutritEndpointSector : Matrix Site Site ℂ :=
  !![-1, z, 0, 0; z, 3, 0, 0; 0, 0, d, 0; 0, 0, 0, d]

private theorem d_pos : 0 < d := by
  unfold d
  positivity

private theorem d_sq : d ^ 2 = d + 8 := by
  unfold d
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 33 by norm_num)]

private theorem positiveQutritEndpointSector_rank : positiveQutritEndpointSector.rank = 3 := by
  let B : Matrix Site (Fin 3) ℂ := !![-1, 0, 0; z, 0, 0; 0, d, 0; 0, 0, d]
  let C : Matrix (Fin 3) Site ℂ := !![1, -z, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  have hz : z * z = -3 := by
    have h : (Real.sqrt 3 : ℂ)^2 = 3 := by
      exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    rw [← pow_two, z, mul_pow, Complex.I_sq, h]
    norm_num
  have hfactor : B * C = positiveQutritEndpointSector := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, C, positiveQutritEndpointSector, Matrix.mul_apply, Fin.sum_univ_three, hz]
  have hu : positiveQutritEndpointSector.rank ≤ 3 := by
    rw [← hfactor]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  let pick : Fin 3 → Site := ![0, 2, 3]
  have hdet : (positiveQutritEndpointSector.submatrix pick pick).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    have hd : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr d_pos.ne'
    simpa [positiveQutritEndpointSector, pick, Matrix.submatrix_apply] using
      (mul_ne_zero (neg_ne_zero.mpr hd) hd)
  have hl := Matrix.rank_submatrix_le positiveQutritEndpointSector pick pick
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hl
  exact le_antisymm hu hl

private theorem positiveQutritEndpointSector_frobSq :
    frobSq positiveQutritEndpointSector = 16 + 2 * d^2 := by
  norm_num [frobSq, positiveQutritEndpointSector, z, Fin.sum_univ_four, Complex.normSq_apply]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private theorem positiveQutritEndpointSector_pairing :
    (pairing sector2 positiveQutritEndpointSector).re =
      2 * ((7 + Real.sqrt 33) / 8) * frobSq positiveQutritEndpointSector := by
  rw [positiveQutritEndpointSector_frobSq]
  have h := sector_square_completion 0 positiveQutritEndpointSector
  norm_num [positiveQutritEndpointSector, weightedFrobSq, signedTrace, mixedSq, mixedSkewSq,
    tripletSkewSq, z, Complex.normSq_apply] at h
  change -((pairing sector2 positiveQutritEndpointSector).re / 2) =
    -4 - (4 + d + d) * (4 + d + d) / 2 at h
  have hx : (7 + Real.sqrt 33) / 8 = (d + 3) / 4 := by unfold d; ring
  rw [hx]
  have hs : (pairing sector2 positiveQutritEndpointSector).re = 8 + (4 + d + d)^2 := by
    linarith only [h]
  rw [hs]
  apply sub_eq_zero.mp
  calc
    _ = -(d * (d^2 - d - 8)) := by ring
    _ = 0 := by rw [d_sq]; ring

/-- A rank-exactly-three unit test realizes the positive endpoint pairing for every scale. -/
theorem positiveQutritEndpoint_unit (t : ℝ) :
    ∃ A : Matrix Site Site ℂ, A.rank = 3 ∧ frobSq A = 1 ∧
      pairing (normalizedChoi true t) A = (((1 - 4 * t * ((7 + Real.sqrt 33) / 8)) / 16 : ℝ) : ℂ) := by
  let A := unitFrame true * positiveQutritEndpointSector * (unitFrame true)ᴴ
  obtain ⟨hr, hn, hp⟩ := normalized_rank_test_transport true t positiveQutritEndpointSector
  change A.rank = positiveQutritEndpointSector.rank at hr
  change frobSq A = frobSq positiveQutritEndpointSector at hn
  rw [positiveQutritEndpointSector_pairing] at hp
  have hnpos : 0 < frobSq A := by rw [hn, positiveQutritEndpointSector_frobSq]; positivity
  have hpair : pairing (normalizedChoi true t) A =
      ((frobSq A * ((1 - 4 * t * ((7 + Real.sqrt 33) / 8)) / 16) : ℝ) : ℂ) := by
    change pairing (normalizedChoi true t) (unitFrame true * positiveQutritEndpointSector *
      (unitFrame true)ᴴ) = _
    rw [hp, hn]
    congr 1
    ring
  obtain ⟨B, hB, hunit, hvalue⟩ := exists_unit_rank_test_of_pos _ A _ hnpos hpair
  exact ⟨B, hB.trans (hr.trans positiveQutritEndpointSector_rank), hunit, hvalue⟩

theorem positiveQutritEndpoint_at_cutoff :
    ∃ A : Matrix Site Site ℂ, A.rank = 3 ∧ frobSq A = 1 ∧
      pairing (normalizedChoi true ((7 - Real.sqrt 33) / 8)) A = 0 := by
  obtain ⟨A, hr, hn, hp⟩ := positiveQutritEndpoint_unit ((7 - Real.sqrt 33) / 8)
  refine ⟨A, hr, hn, hp.trans ?_⟩
  rw [← Complex.ofReal_zero]
  congr 1
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 33 by norm_num)]

/-- The positive ray has this sharp Frobenius-scaled Choi floor on all rank-three tests. -/
theorem positive_normalizedChoi_rank_three_floor
    (t : ℝ) (ht : 0 ≤ t) (A : Matrix Site Site ℂ) (hr : A.rank ≤ 3) :
    ((frobSq A * ((1 - 4 * t * ((7 + Real.sqrt 33) / 8)) / 16) : ℝ) : ℂ) ≤
      pairing (normalizedChoi true t) A := by
  obtain ⟨B, hBrank, hnorm, hpair⟩ := normalized_rank_test true t A
  rw [hpair, hnorm, Complex.real_le_real]
  have hbound := Internal.positive_qutrit_sector_bound B (hBrank.trans hr)
  have hscaled := mul_nonneg ht (sub_nonneg.mpr hbound)
  nlinarith only [hscaled]

private theorem positive_qutrit_factor_nonneg_iff (t : ℝ) :
    0 ≤ (1 - 4 * t * ((7 + Real.sqrt 33) / 8)) / 16 ↔ t ≤ (7 - Real.sqrt 33) / 8 := by
  have hpos : 0 < 4 * ((7 + Real.sqrt 33) / 8) := by positivity
  have hproduct : 1 - 4 * t * ((7 + Real.sqrt 33) / 8) =
      (4 * ((7 + Real.sqrt 33) / 8)) * ((7 - Real.sqrt 33) / 8 - t) := by
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 33 by norm_num)]
  rw [le_div_iff₀ (show (0 : ℝ) < 16 by norm_num), zero_mul, hproduct,
    mul_nonneg_iff_of_pos_left hpos, sub_nonneg]

/-- For nonnegative scales, qutrit amplification preserves all PSD inputs exactly
through the positive cutoff. -/
theorem positive_qutrit_amplification_iff (t : ℝ) (ht : 0 ≤ t) :
    (∀ M, M.PosSemidef → (amplify 3 true t M).PosSemidef) ↔
      t ≤ (7 - Real.sqrt 33) / 8 := by
  rw [amplify_psd_iff_rank_test]
  constructor
  · intro h
    obtain ⟨A, hr, _, hpair⟩ := positiveQutritEndpoint_unit t
    have hvalue := h A hr.le
    rw [hpair] at hvalue
    exact (positive_qutrit_factor_nonneg_iff t).mp (Complex.zero_le_real.mp hvalue)
  · intro h A hr
    have hnorm : 0 ≤ frobSq A :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (A i j)
    have hfactor := (positive_qutrit_factor_nonneg_iff t).mpr h
    exact (Complex.zero_le_real.mpr (mul_nonneg hnorm hfactor)).trans
      (positive_normalizedChoi_rank_three_floor t ht A hr)

end D5.S3.Quantum.QuantumChannels.CyclicPauli
