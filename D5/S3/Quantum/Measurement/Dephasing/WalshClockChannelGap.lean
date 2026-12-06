/- GID: D5/S3/Quantum/Measurement/Dephasing/WalshClockChannelGap
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Dephasing/WalshClockChannelGap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A sharp fixed-map approximation error for state-selected Walsh clock whitening. -/

import D5.S3.Quantum.Foundation.FiniteTraceDistance
import D5.S3.Quantum.Foundation.FiniteKrausChannel
import Mathlib.Data.Fin.Init
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! The success-weighted lower bound and a rate-independent Kraus optimizer. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped Matrix BigOperators ComplexOrder
open D5.S3.Quantum.Foundation.FiniteTraceDistance
  (act traceNorm traceNorm_eq_max_re_tr_U traceNorm_sub_orthogonal)
open D5.S3.Quantum.Foundation.FiniteKrausChannel (finite_kraus_quantum_channel)
open D5.S3.Quantum.Foundation.FiniteStateChannel (QuantumChannel)

namespace D5.S3.Quantum.Measurement.Dephasing.WalshClockChannelGap

noncomputable section

private abbrev Label := Fin 2 × Fin 4
private abbrev Op := Matrix Label Label ℂ

/-- Same-spin outcomes that miss the spectator label. -/
def miss (a i : Label) : Prop := a.1 = i.1 ∧ a.2 ≠ i.2

private instance missDecidable (a i : Label) : Decidable (miss a i) := by
  unfold miss
  infer_instance

/-- The Walsh basis projector for one label. -/
def point (a : Label) : Op := diagonal fun i => if i = a then 1 else 0

/-- Original partially pinched states, written in the orthonormal product Walsh basis. -/
def pinched (η : ℝ) (a : Label) : Op :=
  (1 - (η : ℂ)) • point a + ((η : ℂ) / 8) • 1

/-- Scalar weight for a correct spin label and an incorrect spectator label. -/
def wrongWeight (η : ℝ) : ℝ := η / (8 * (2 - η))

/-- The target Born state given by reduced-spin whitening in the common basis. -/
def target (η : ℝ) (a : Label) : Op :=
  diagonal fun i =>
    if i = a then (((8 - 7 * η) / (8 * (2 - η)) : ℝ) : ℂ)
    else if miss a i then (wrongWeight η : ℂ)
    else 1 / 8

/-- The finite exact minimax trace-distance gap. -/
def gap (η : ℝ) : ℝ := 3 * (η / 8 - wrongWeight η)

private def missReadout (a : Label) (M : Op) : ℝ :=
  ∑ i, if miss a i then (M i i).re else 0

private def reflection (a : Label) : Op :=
  diagonal fun i => if miss a i then 1 else -1

private theorem reflection_unitary (a : Label) : reflection a ∈ unitaryGroup Label ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  simp only [reflection, diagonal_conjTranspose, diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    by_cases hm : miss a i <;> simp [hm]
  · simp [h]

private theorem reflection_readout (a : Label) (M : Op) :
    (trace (reflection a * M)).re = 2 * missReadout a M - (trace M).re := by
  simp only [reflection, trace, diag, diagonal_mul, Complex.re_sum, missReadout]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : miss a i
  · simp [h]
    ring
  · simp [h]

private theorem missReadout_le_traceNorm (a : Label) (M : Op) (hM : (trace M).re = 0) :
    missReadout a M ≤ traceNorm M / 2 := by
  have h := (traceNorm_eq_max_re_tr_U M).2 ⟨⟨reflection a, reflection_unitary a⟩, rfl⟩
  change (trace (reflection a * M)).re ≤ traceNorm M at h
  rw [reflection_readout, hM, sub_zero] at h
  linarith

private theorem missReadout_sub (a : Label) (A B : Op) :
    missReadout a (A - B) = missReadout a A - missReadout a B := by
  simp only [missReadout, Matrix.sub_apply, Complex.sub_re, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : miss a i <;> simp [h]

private theorem missReadout_smul (a : Label) (p : ℝ) (A : Op) :
    missReadout a ((p : ℂ) • A) = p * missReadout a A := by
  simp only [missReadout, Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : miss a i <;> simp [h]

private theorem missReadout_mono (a : Label) (A B : Op) (h : (B - A).PosSemidef) :
    missReadout a A ≤ missReadout a B := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hm : miss a i
  · simp only [ite_eq_left hm]
    have hi := h.diag_nonneg (i := i)
    exact sub_nonneg.mp (by
      simpa only [Matrix.sub_apply, Complex.sub_re, Complex.zero_re] using hi.1)
  · simp [hm]

private theorem blind_count (a : Label) (c : ℝ) :
    (∑ i, if miss a i then c else 0) = 3 * c := by
  rcases a with ⟨s, t⟩
  fin_cases s <;> fin_cases t <;>
    simp [miss, Fintype.sum_prod_type, Fin.sum_univ_succ] <;> ring

private theorem blind_count_left (i : Label) (c : ℝ) :
    (∑ a, if miss a i then c else 0) = 3 * c := by
  have h (a : Label) : miss a i ↔ miss i a := by
    simp only [miss]
    exact and_congr eq_comm (not_congr eq_comm)
  simpa only [h] using blind_count i c

private theorem blind_sum (M : Op) :
    ∑ a, missReadout a M = 3 * (trace M).re := by
  simp only [missReadout, trace, diag, Complex.re_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => blind_count_left i (M i i).re

private theorem target_blind (η : ℝ) (a : Label) :
    missReadout a (target η a) = 3 * wrongWeight η := by
  rw [missReadout, ← blind_count a (wrongWeight η)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hm : miss a i
  · have hi : i ≠ a := fun h => hm.2 (congrArg Prod.snd h.symm)
    simp [hm, hi, target]
  · simp [hm]

/-- Each calibrated target has trace one. -/
theorem target_trace (η : ℝ) (hη : η ≤ 1) (a : Label) :
    (trace (target η a)).re = 1 := by
  have hden : 2 - η ≠ 0 := by linarith
  have hre (i : Label) : ((target η a) i i).re =
      if i = a then (8 - 7 * η) / (8 * (2 - η))
      else if miss a i then wrongWeight η else 1 / 8 := by
    rw [target, diagonal_apply_eq]
    by_cases hi : i = a
    · rw [ite_eq_left hi, ite_eq_left hi, Complex.ofReal_re]
    rw [ite_eq_right hi, ite_eq_right hi]
    by_cases hm : miss a i
    · rw [ite_eq_left hm, ite_eq_left hm, Complex.ofReal_re]
    rw [ite_eq_right hm, ite_eq_right hm]
    norm_num [Complex.div_re]
  simp only [trace, diag, Complex.re_sum, hre]
  rcases a with ⟨s, t⟩
  fin_cases s <;> fin_cases t <;>
    simp [miss, wrongWeight, Fintype.sum_prod_type, Fin.sum_univ_succ] <;>
    field_simp <;> ring

private theorem pinched_sum (η : ℝ) : ∑ a, pinched η a = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [pinched, point, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
    ring
  · simp [pinched, point, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, h]

private theorem pinched_floor (η : ℝ) (hη : η ≤ 1) (a : Label) :
    (pinched η a - (((η / 8 : ℝ) : ℂ) • 1)).PosSemidef := by
  have hc : (η : ℂ) ≤ 1 := by exact_mod_cast hη
  unfold pinched
  rw [Complex.ofReal_div, Complex.ofReal_ofNat, add_sub_cancel_right, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, point, ← diagonal_smul]
  apply PosSemidef.diagonal
  intro i
  by_cases hi : i = a <;> simp [hi, Pi.smul_apply, smul_eq_mul, hc]

/-- Total conditional error weighted by success, without dividing by success probabilities. -/
def weightedError (η : ℝ) (Φ : Op →ₗ[ℂ] Op) : ℝ :=
  ∑ a, traceNorm (Φ (pinched η a) -
    ((trace (Φ (pinched η a))).re : ℂ) • target η a) / 2

/-- Every positive fixed branch has at least the sharp success-weighted error. -/
theorem walsh_clock_channel_lower (η : ℝ) (hη : η ≤ 1)
    (Φ : Op →ₗ[ℂ] Op) (hpos : ∀ A : Op, A.PosSemidef → (Φ A).PosSemidef) :
    gap η * (trace (Φ 1)).re ≤ weightedError η Φ := by
  unfold weightedError
  let p (a : Label) := (trace (Φ (pinched η a))).re
  have hp : ∑ a, p a = (trace (Φ 1)).re := by
    simp only [p, ← Complex.re_sum, ← trace_sum, ← map_sum, pinched_sum]
  have htest (a : Label) : η / 8 * missReadout a (Φ 1) - p a * (3 * wrongWeight η) ≤
      traceNorm (Φ (pinched η a) - (p a : ℂ) • target η a) / 2 := by
    have hfloor := hpos _ (pinched_floor η hη a)
    have hmono : missReadout a (((η / 8 : ℝ) : ℂ) • Φ 1) ≤
        missReadout a (Φ (pinched η a)) :=
      missReadout_mono _ _ _ (by simpa only [map_sub, map_smul] using hfloor)
    rw [missReadout_smul] at hmono
    have ht : (trace (Φ (pinched η a) - (p a : ℂ) • target η a)).re = 0 := by
      simp [trace_sub, trace_smul, Complex.sub_re, Complex.mul_re, target_trace η hη, p]
    have hr := missReadout_le_traceNorm a _ ht
    rw [missReadout_sub, missReadout_smul, target_blind] at hr
    linarith
  have sumTest := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset Label)) => htest a
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, blind_sum, ← Finset.sum_mul, hp] at sumTest
  unfold gap
  linarith

private def spectatorXor (k : Fin 4) : Fin 4 ≃ Fin 4 where
  toFun i := i ^^^ k
  invFun i := i ^^^ k
  left_inv i := by
    change (i ^^^ k) ^^^ k = i
    rw [Fin.xor_assoc (n := 2) (by decide), Fin.xor_self, Fin.xor_zero]
  right_inv i := by
    change (i ^^^ k) ^^^ k = i
    rw [Fin.xor_assoc (n := 2) (by decide), Fin.xor_self, Fin.xor_zero]

private def flipShift (k : Fin 4) : Label ≃ Label :=
  (Equiv.swap (0 : Fin 2) 1).prodCongr (spectatorXor k)

/-- The fixed mixture of the identity and four spin-flipping permutations. -/
def fixedMix : Op →ₗ[ℂ] Op :=
  (1 / 2 : ℂ) • LinearMap.id +
    (1 / 8 : ℂ) • ∑ k : Fin 4, (Matrix.reindexAlgEquiv ℂ ℂ (flipShift k)).toLinearMap

private def mixWeight : Option (Fin 4) → ℝ
  | none => 1 / 2
  | some _ => 1 / 8

private def mixUnitary : Option (Fin 4) → Op
  | none => 1
  | some k => Equiv.Perm.permMatrix ℂ (flipShift k).symm

private def mixKraus (j : Option (Fin 4)) : Op :=
  (Real.sqrt (mixWeight j) : ℂ) • mixUnitary j

private theorem mixWeight_nonneg (j : Option (Fin 4)) : 0 ≤ mixWeight j := by
  cases j <;> norm_num [mixWeight]

private theorem mixUnitary_adjoint_mul (j : Option (Fin 4)) :
    (mixUnitary j)ᴴ * mixUnitary j = 1 := by
  cases j with
  | none => simp [mixUnitary]
  | some k =>
    simp only [mixUnitary, conjTranspose_permMatrix]
    rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one]

private theorem mixKraus_complete : ∑ j, (mixKraus j)ᴴ * mixKraus j = 1 := by
  have h (j : Option (Fin 4)) : (mixKraus j)ᴴ * mixKraus j =
      (mixWeight j : ℂ) • (1 : Op) := by
    simp only [mixKraus, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mixUnitary_adjoint_mul]
    rw [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (mixWeight_nonneg j)]
  have hsum : ∑ j, mixWeight j = 1 := by norm_num [Fintype.sum_option, mixWeight]
  simp only [h, ← Finset.sum_smul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul]

/-- The rate-independent attaining channel, certified by its complete Kraus family. -/
def attainingChannel : QuantumChannel Label Label :=
  (finite_kraus_quantum_channel mixKraus mixKraus_complete).choose

private theorem flipShift_conjugation (k : Fin 4) (A : Op) :
    mixUnitary (some k) * A * (mixUnitary (some k))ᴴ =
      Matrix.reindexAlgEquiv ℂ ℂ (flipShift k) A := by
  simp only [mixUnitary, conjTranspose_permMatrix, Matrix.coe_reindexAlgEquiv,
    Matrix.reindex_apply, Equiv.Perm.inv_def, Equiv.symm_symm]
  rw [Equiv.Perm.permMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_submatrix]
  rfl

private theorem attainingChannel_action (A : Op) :
    act attainingChannel A = fixedMix A := by
  have hK (j : Option (Fin 4)) : mixKraus j * A * (mixKraus j)ᴴ =
      (mixWeight j : ℂ) • (mixUnitary j * A * (mixUnitary j)ᴴ) := by
    simp only [mixKraus, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (mixWeight_nonneg j)]
  have hAct : act attainingChannel A = ∑ j, mixKraus j * A * (mixKraus j)ᴴ :=
    (finite_kraus_quantum_channel mixKraus mixKraus_complete).choose_spec A
  rw [hAct]
  simp only [hK, Fintype.sum_option, flipShift_conjugation]
  simp [fixedMix, mixWeight, mixUnitary, LinearMap.sum_apply, ← Finset.smul_sum]

private def positiveMiss (a : Label) (c : ℝ) : Op :=
  diagonal fun i => if miss a i then (c : ℂ) else 0

private def negativeHit (a : Label) (c : ℝ) : Op :=
  diagonal fun i => if i = a then ((3 * c : ℝ) : ℂ) else 0

private theorem miss_hit_orthogonal (a : Label) (c : ℝ) :
    positiveMiss a c * negativeHit a c = 0 := by
  rw [positiveMiss, negativeHit, diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    by_cases hi : i = a
    · subst i
      simp [miss]
    · simp [hi]
  · simp [h]

private theorem reindex_pinched (e : Label ≃ Label) (η : ℝ) (a : Label) :
    Matrix.reindexAlgEquiv ℂ ℂ e (pinched η a) = pinched η (e a) := by
  have hp : Matrix.reindexAlgEquiv ℂ ℂ e (point a) = point (e a) := by
    ext i j
    simp [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, point, Matrix.diagonal_apply,
      Equiv.symm_apply_eq]
  unfold pinched
  rw [map_add, map_smul, hp, map_smul, map_one]

private theorem shift_point_sum (a : Label) :
    ∑ k : Fin 4, point (flipShift k a) =
      diagonal (fun i : Label => if i.1 ≠ a.1 then 1 else 0) := by
  ext i j
  by_cases hij : i = j
  · subst j
    rcases i with ⟨s, t⟩
    rcases a with ⟨u, v⟩
    fin_cases s <;> fin_cases u <;> fin_cases t <;> fin_cases v <;>
      norm_num [point, Matrix.sum_apply, flipShift, Equiv.swap_apply_def,
        spectatorXor, Fin.sum_univ_succ] <;> decide
  · simp [Matrix.sum_apply, point, hij]

private theorem fixedMix_error_diagonal (η : ℝ) (hη : η ≤ 1) (a : Label) :
    fixedMix (pinched η a) - target η a =
      positiveMiss a (η / 8 - wrongWeight η) - negativeHit a (η / 8 - wrongWeight η) := by
  have hden : (2 : ℂ) - η ≠ 0 := by
    have h : (2 : ℝ) - η ≠ 0 := by linarith
    exact_mod_cast h
  have mix :
      fixedMix (pinched η a) = (1 / 2 : ℂ) • pinched η a +
        (1 / 8 : ℂ) • ∑ k : Fin 4, pinched η (flipShift k a) := by
    simp [fixedMix, LinearMap.sum_apply, reindex_pinched]
  have hs : ∑ k : Fin 4, pinched η (flipShift k a) =
      (1 - (η : ℂ)) • diagonal (fun i : Label => if i.1 ≠ a.1 then 1 else 0) +
        ((η : ℂ) / 8) • (4 : Op) := by
    simp [pinched, Finset.sum_add_distrib, ← Finset.smul_sum, shift_point_sum, nsmul_eq_mul]
  rw [mix, hs]
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases ha : i = a
    · subst i
      simp [pinched, point, target, positiveMiss, negativeHit, miss, wrongWeight,
        Matrix.smul_apply, smul_eq_mul, Matrix.ofNat_apply]
      field_simp
      ring
    · by_cases hsi : i.1 = a.1
      · have hm : miss a i := ⟨hsi.symm, fun h => ha (Prod.ext hsi h.symm)⟩
        simp [pinched, point, target, positiveMiss, negativeHit, ha, hm, hsi, wrongWeight,
          Matrix.smul_apply, smul_eq_mul, Matrix.ofNat_apply]
        ring
      · have hm : ¬miss a i := fun h => hsi h.1.symm
        simp [pinched, point, target, positiveMiss, negativeHit, ha, hm, hsi,
          Matrix.smul_apply, smul_eq_mul, Matrix.ofNat_apply]
        ring
  · simp [pinched, point, target, positiveMiss, negativeHit,
      Matrix.smul_apply, smul_eq_mul, Matrix.ofNat_apply, hij]

/-- The trace distance between an attaining-channel output and the calibrated target. -/
def attainingError (a : Label) (η : ℝ) : ℝ :=
  traceNorm (act attainingChannel (pinched η a) - target η a) / 2

/-- The same fixed mixed-unitary prescription attains the lower bound at every input label. -/
theorem walsh_clock_channel_attained (a : Label) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    attainingError a η = gap η := by
  unfold attainingError
  rw [attainingChannel_action]
  let c := η / 8 - wrongWeight η
  have hd : 0 < 8 * (2 - η) := by linarith
  have hc : 0 ≤ c := by
    dsimp [c, wrongWeight]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg hη0 (sub_nonneg.mpr hη1)]
  have hm : (positiveMiss a c).PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    by_cases h : miss a i <;> simp [h, hc]
  have hh : (negativeHit a c).PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    have hc' : (0 : ℂ) ≤ 3 * (c : ℂ) := by
      exact_mod_cast (show 0 ≤ 3 * c by positivity)
    by_cases h : i = a <;> simp [h, hc']
  rw [fixedMix_error_diagonal η hη1 a, traceNorm_sub_orthogonal _ _ hm hh
    (miss_hit_orthogonal a c)]
  have htMiss : (trace (positiveMiss a c)).re = 3 * c := by
    simp only [trace, diag, positiveMiss, diagonal_apply_eq, Complex.re_sum]
    convert blind_count a c using 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : miss a i <;> simp [h]
  have htHit : (trace (negativeHit a c)).re = 3 * c := by
    simp [trace, diag, negativeHit, Finset.sum_ite_eq']
  rw [htMiss, htHit]
  dsimp [gap, c]
  ring

end

end D5.S3.Quantum.Measurement.Dephasing.WalshClockChannelGap
