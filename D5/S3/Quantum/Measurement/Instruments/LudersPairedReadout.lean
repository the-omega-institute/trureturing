/- GID: D5/S3/Quantum/Measurement/Instruments/LudersPairedReadout
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Instruments/LudersPairedReadout
   mirror-E: none(waiver:kernel-checked-proof)
   anchors: []
   utility: none
   digest: Two equatorial readout tables determine the Lüders strength. -/

/-
proof_shape: maximum_readout_quotient: content.
escape_witness: a coefficient vector annihilates the hidden longitudinal column.
The calibrated Gram keeps its denominator positive. The resulting maximum detects
the first measurement strength even when both observable branch differences vanish.
admission_basis: escape-witness for Quantum Geometry Chapter 10.2 (#43991).
direct_frozen_dependencies: LudersEquatorialStrength owns the conditional table and joint law.
-/

import D5.S3.Quantum.Measurement.Instruments.LudersEquatorialStrength

/-! The strength is the transverse maximum of two calibrated Lüders readout tables. -/

set_option autoImplicit false

open Matrix Unitary
open D5.S3.Quantum.FiniteDimensional (QubitMatrix)
open D5.S3.Quantum.Information.ActualPureQubitCostInfimum (blochMatrix)

noncomputable section

namespace D5.S3.Quantum.Measurement.Instruments.LudersPairedReadout

open LudersEquatorialStrength

/-- The Bloch Gram entry between two calibrated rank-one projectors. -/
def readoutOverlap (P Q : QubitMatrix) : ℝ :=
  2 * (P * Q).trace.re - 1

/-- Rayleigh quotients of the transverse table averages relative to the calibrated Gram. -/
def readoutQuotients (P Q : QubitMatrix) (m₁ m₂ : Bool → Bool → ℝ) : Set ℝ :=
  {r | ∃ k l : ℝ, (k ≠ 0 ∨ l ≠ 0) ∧
    r = ((k * mean m₁ false + l * mean m₂ false) ^ 2 +
          (k * mean m₁ true + l * mean m₂ true) ^ 2) /
        (k ^ 2 + 2 * readoutOverlap P Q * k * l + l ^ 2)}

private theorem overlap_bloch (u v : Axis) :
    readoutOverlap (blochMatrix 1 u) (blochMatrix 1 v) =
      u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [readoutOverlap, blochMatrix, Matrix.trace, Fin.sum_univ_two]
  ring

private theorem overlap_conjugate (P Q : QubitMatrix) (U : QubitUnitary) :
    readoutOverlap (star (U : QubitMatrix) * P * (U : QubitMatrix))
      (star (U : QubitMatrix) * Q * (U : QubitMatrix)) = readoutOverlap P Q := by
  have hU : (U : QubitMatrix) * star (U : QubitMatrix) = 1 :=
    Unitary.coe_mul_star_self U
  unfold readoutOverlap
  have hprod :
      (star (U : QubitMatrix) * P * (U : QubitMatrix)) *
        (star (U : QubitMatrix) * Q * (U : QubitMatrix)) =
      star (U : QubitMatrix) * (P * Q) * (U : QubitMatrix) := by
    calc
      _ = star (U : QubitMatrix) * P * ((U : QubitMatrix) * star (U : QubitMatrix)) *
          Q * (U : QubitMatrix) := by noncomm_ring
      _ = _ := by rw [hU, mul_one, mul_assoc (star (U : QubitMatrix))]
  rw [hprod, Matrix.trace_mul_cycle, hU, one_mul]

private theorem axis_norm_sq (u : Axis) (hu : ‖u‖ = 1) :
    u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
  have h := congrArg (fun t : ℝ => t ^ 2) hu
  rw [EuclideanSpace.norm_sq_eq] at h
  simpa [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs, add_assoc] using h

private theorem extract_readout (P : QubitMatrix) (hP : RankOneReadout P)
    (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) (U : QubitUnitary) :
    ∃ u : Axis, (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) ∧
      star (U : QubitMatrix) * P * (U : QubitMatrix) = blochMatrix 1 u ∧
      mean (table P η U) false = Real.sqrt (1 - η ^ 2) * u 0 ∧
      mean (table P η U) true = Real.sqrt (1 - η ^ 2) * u 1 := by
  obtain ⟨u, hu, hconj, hjoint⟩ := equatorial_joint_law P hP η hη U
  refine ⟨u, axis_norm_sq u hu, hconj, ?_, ?_⟩
  · simp [mean, table, sign, hjoint 1 0 (by norm_num)]
    ring
  · simp [mean, table, sign, hjoint 0 1 (by norm_num)]
    ring

private theorem gram_pos (g k l : ℝ) (hg : |g| < 1) (h : k ≠ 0 ∨ l ≠ 0) :
    0 < k ^ 2 + 2 * g * k * l + l ^ 2 := by
  obtain ⟨hneg, hpos⟩ := abs_lt.mp hg
  have hg' : 0 < 1 - g ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hpos) (show 0 < 1 + g by linarith)]
  by_cases hl : l = 0
  · simpa [hl] using sq_pos_of_ne_zero (h.resolve_right (not_ne_iff.mpr hl))
  · have hq := add_pos_of_nonneg_of_pos (sq_nonneg (k + g * l))
      (mul_pos hg' (sq_pos_of_ne_zero hl))
    convert hq using 1
    ring

/-- The largest calibrated transverse quotient recovers the squared Lüders strength.
A common post-unitary is used for both measurement outcomes and both readout settings. -/
theorem maximum_readout_quotient (P Q : QubitMatrix)
    (hP : RankOneReadout P) (hQ : RankOneReadout Q) (hn : |readoutOverlap P Q| < 1)
    (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) (U : QubitUnitary) :
    IsGreatest (readoutQuotients P Q (table P η U) (table Q η U)) (1 - η ^ 2) := by
  obtain ⟨u, hu, hU, hux, huy⟩ := extract_readout P hP η hη U
  obtain ⟨v, hv, hV, hvx, hvy⟩ := extract_readout Q hQ η hη U
  have hg : readoutOverlap P Q = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    rw [← overlap_conjugate P Q U, hU, hV, overlap_bloch]
  have ht : 0 ≤ 1 - η ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hη.2) (show 0 ≤ 1 + η by linarith [hη.1])]
  have hnum (k l : ℝ) :
      (k * mean (table P η U) false + l * mean (table Q η U) false) ^ 2 +
        (k * mean (table P η U) true + l * mean (table Q η U) true) ^ 2 =
      (1 - η ^ 2) * (k ^ 2 + 2 * readoutOverlap P Q * k * l + l ^ 2 -
        (k * u 2 + l * v 2) ^ 2) := by
    rw [hux, huy, hvx, hvy]
    have htrans :
        (k * u 0 + l * v 0) ^ 2 + (k * u 1 + l * v 1) ^ 2 =
        k ^ 2 + 2 * readoutOverlap P Q * k * l + l ^ 2 -
          (k * u 2 + l * v 2) ^ 2 := by
      rw [hg]
      linear_combination k ^ 2 * hu + l ^ 2 * hv
    calc
      _ = Real.sqrt (1 - η ^ 2) ^ 2 *
          ((k * u 0 + l * v 0) ^ 2 + (k * u 1 + l * v 1) ^ 2) := by ring
      _ = _ := by rw [Real.sq_sqrt ht, htrans]
  constructor
  · obtain ⟨k, l, hkl, hz⟩ : ∃ k l : ℝ, (k ≠ 0 ∨ l ≠ 0) ∧ k * u 2 + l * v 2 = 0 := by
      by_cases h : u 2 = 0 ∧ v 2 = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h.1]⟩
      · refine ⟨-(v 2), u 2, ?_, by ring⟩
        rcases ne_or_eq (v 2) 0 with h₂ | h₂
        · exact Or.inl (neg_ne_zero.mpr h₂)
        · exact Or.inr fun h₁ => h ⟨h₁, h₂⟩
    refine ⟨k, l, hkl, ?_⟩
    rw [hnum, hz, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero,
      mul_div_cancel_right₀ _ (gram_pos _ _ _ hn hkl).ne']
  · rintro r ⟨k, l, hkl, rfl⟩
    rw [hnum, div_le_iff₀ (gram_pos _ _ _ hn hkl)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) ht

end D5.S3.Quantum.Measurement.Instruments.LudersPairedReadout
