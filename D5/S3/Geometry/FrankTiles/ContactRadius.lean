/- GID: D5/S3/Geometry/FrankTiles/ContactRadius
   generality: I
   mirror-B: D5/B/S3/Geometry/FrankTiles/ContactRadius
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Spectral estimates for the contact matrix and its all-orders convergence to three. -/

import D5.S3.Geometry.FrankTiles.ContactGraph
import D5.S1.Digit.Infinite.ResetCodebookGrowth
import Mathlib.Analysis.Matrix.Spectrum

/-! Spectral estimates for the contact matrix and its all-orders convergence to three. -/

section

set_option autoImplicit false
open scoped BigOperators Matrix.Norms.Operator Topology ENNReal NNReal
open Filter

namespace FrankContact

noncomputable section

open FrankAbsorption
open D5.S1.Digit.Infinite.ResetCodebook.Spectral

/-- Spectral radius after extending the coefficients to the complex numbers. -/
def realRadius {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : ℝ :=
  (spectralRadius ℂ (Complex.ofRealHom.mapMatrix A)).toReal

private theorem realRadius_pow {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (n : ℕ) (hn : 0 < n) :
    realRadius (A ^ n) = realRadius A ^ n := by
  have hmap := map_pow Complex.ofRealHom.mapMatrix A n
  have hsub : Tendsto (fun m : ℕ => n * m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m hn) tendsto_id
  have hlimit := ((gelfand A).comp hsub).pow n
  apply tendsto_nhds_unique (gelfand (A ^ n))
  apply hlimit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  dsimp only [Function.comp_def]
  rw [hmap, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  push_cast
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

private def asReal {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℕ) :
    Matrix ι ι ℝ := (Nat.castRingHom ℝ).mapMatrix A

/-- The chain with uniform choice of the three input digits and zero omitted. -/
private def normalizedTransition (k : ℕ) : Matrix (State k) (State k) ℝ :=
  (1 / 3 : ℝ) • asReal (transition k)

private theorem normalized_power_row_lower (k n : ℕ) (hn : 0 < n)
    (hM : (3 : ℤ) ^ n ≤ modulus k) (i : State k) :
    (2 / 3 : ℝ) ≤ ∑ j, (normalizedTransition k ^ n) i j := by
  have hraw : (2 : ℝ) * 3 ^ (n - 1) ≤ ∑ j, ((transition k ^ n) i j : ℝ) := by
    exact_mod_cast power_row_sum_lower k n hn hM i
  unfold normalizedTransition asReal
  rw [smul_pow, ← map_pow]
  change (2 / 3 : ℝ) ≤ ∑ j : State k, (1 / 3 : ℝ) ^ n * ((transition k ^ n) i j : ℝ)
  rw [← Finset.mul_sum]
  have hpow : (3 : ℝ) ^ n = 3 * 3 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 from by omega, pow_succ']
  calc
    (2 / 3 : ℝ) = (1 / 3) ^ n * (2 * 3 ^ (n - 1)) := by
      rw [div_pow, one_pow, hpow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hraw (by positivity)

private theorem normalizedRadius_lower (k n : ℕ) (hk : 0 < k) (hn : 0 < n)
    (hM : (3 : ℤ) ^ n ≤ modulus k) :
    (2 / 3 : ℝ) ^ (1 / (n : ℝ)) ≤ realRadius (normalizedTransition k) := by
  let : Nonempty (State k) := ⟨⟨0, size_pos hk⟩⟩
  have hnonneg (i j : State k) : 0 ≤ normalizedTransition k i j := by
    change 0 ≤ (1 / 3 : ℝ) * ((transition k i j : ℕ) : ℝ)
    positivity
  have hpower : (2 / 3 : ℝ) ≤ realRadius (normalizedTransition k ^ n) :=
    row_lower_radius _ (positive_pow _ hnonneg n) _ (by norm_num)
      (normalized_power_row_lower k n hn hM)
  rw [realRadius_pow _ n hn] at hpower
  have hroot := Real.rpow_le_rpow (by norm_num : 0 ≤ (2 / 3 : ℝ)) hpower
    (by positivity : 0 ≤ 1 / (n : ℝ))
  have hr : 0 ≤ realRadius (normalizedTransition k) := ENNReal.toReal_nonneg
  rw [one_div, Real.pow_rpow_inv_natCast hr hn.ne'] at hroot
  simpa only [one_div] using hroot

/-- The paper's pair-count contact matrix has the same spectral radius as its transpose. -/
def contactRadius (k : ℕ) : ℝ := realRadius (asReal (contact k))

private theorem normalizedRadius_eq (k : ℕ) (hk : 0 < k) :
    realRadius (normalizedTransition k) = (1 / 3 : ℝ) * contactRadius k := by
  let : Nonempty (State k) := ⟨⟨0, size_pos hk⟩⟩
  unfold normalizedTransition contactRadius
  change realRadius ((1 / 3 : ℝ) • asReal (transition k)) = _
  have hscale : realRadius ((1 / 3 : ℝ) • asReal (transition k)) =
      (1 / 3 : ℝ) * realRadius (asReal (transition k)) :=
    radius_smul _ _ (by norm_num)
  rw [hscale, realRadius, realRadius, transition_eq_contact_transpose]
  have htranspose :
      Complex.ofRealHom.mapMatrix (asReal (contact k).transpose) =
        (Complex.ofRealHom.mapMatrix (asReal (contact k))).transpose := by
    ext i j
    rfl
  rw [htranspose, Matrix.spectralRadius_transpose]

/-- Uniform spectral lower bound for every admissible positive block length. -/
theorem contactRadius_lower (k n : ℕ) (hk : 0 < k) (hn : 0 < n)
    (hM : (3 : ℤ) ^ n ≤ modulus k) :
    3 * (2 / 3 : ℝ) ^ (1 / (n : ℝ)) ≤ contactRadius k := by
  have h := normalizedRadius_lower k n hk hn hM
  rw [normalizedRadius_eq k hk] at h
  linarith

/-- Uniform spectral lower bound at the preregistered length `⌊log₃(3k + 1)⌋`. -/
private theorem contactRadius_lower_blockLength (k : ℕ) (hk : 0 < k) :
    3 * (2 / 3 : ℝ) ^ (1 / (blockLength k : ℝ)) ≤ contactRadius k :=
  contactRadius_lower k (blockLength k) hk (blockLength_pos hk) (blockLength_admissible k)

/-- The three letters also give a uniform upper bound on the contact radius. -/
private theorem contactRadius_le_three (k : ℕ) (hk : 0 < k) : contactRadius k ≤ 3 := by
  let A := normalizedTransition k
  let B := Complex.ofRealHom.mapMatrix A
  have hB (i j : State k) : ‖B i j‖ = (1 / 3 : ℝ) * (transition k i j : ℝ) := by
    rw [show B i j = Complex.ofReal (A i j) from rfl, Complex.norm_real, Real.norm_eq_abs]
    change |(1 / 3 : ℝ) * (transition k i j : ℝ)| = _
    exact abs_of_nonneg (by positivity)
  have hnorm : ‖B‖ ≤ 1 := by
    rw [Matrix.linfty_opNorm_def]
    have hrow (i : State k) : (∑ j : State k, ‖B i j‖₊) ≤ 1 := by
      apply NNReal.coe_le_coe.mp
      simp only [NNReal.coe_sum, coe_nnnorm, NNReal.coe_one, hB, ← Finset.mul_sum]
      have hcount : (∑ j, (transition k i j : ℝ)) ≤ 3 := by
        exact_mod_cast transition_row_sum_le_three k i
      linarith
    have hsup : (Finset.univ.sup fun i : State k => ∑ j : State k, ‖B i j‖₊) ≤ 1 :=
      Finset.sup_le fun i _ => hrow i
    exact_mod_cast hsup
  have hr : realRadius A ≤ 1 := by
    unfold realRadius
    change (spectralRadius ℂ B).toReal ≤ 1
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top (spectralRadius_le_nnnorm B)).trans
      (by simpa using hnorm)
  change realRadius (normalizedTransition k) ≤ 1 at hr
  rw [normalizedRadius_eq k hk] at hr
  linarith

private theorem blockLength_tendsto : Tendsto blockLength atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (3 ^ n : ℕ)] with k hk
  apply (Nat.le_log_iff_pow_le (by decide) (by omega : 3 * k + 1 ≠ 0)).2
  omega

/-- Both parity subsequences have contact spectral radius tending to the base. -/
theorem contactRadius_tendsto : Tendsto contactRadius atTop (𝓝 3) := by
  have hn : Tendsto (fun k : ℕ => (blockLength k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp blockLength_tendsto
  have hinv : Tendsto (fun k : ℕ => 1 / (blockLength k : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hn
  have hroot : Tendsto (fun k : ℕ => (2 / 3 : ℝ) ^ (1 / (blockLength k : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuous_const_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)).continuousAt.tendsto.comp hinv
  have hlower : Tendsto (fun k : ℕ => 3 * (2 / 3 : ℝ) ^ (1 / (blockLength k : ℝ))) atTop (𝓝 3) := by
    simpa only [mul_one] using hroot.const_mul 3
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    exact contactRadius_lower_blockLength k hk
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    exact contactRadius_le_three k hk

end

end FrankContact

end

section

set_option autoImplicit false
open scoped BigOperators Matrix.Norms.Operator Topology ENNReal NNReal
open Filter FrankAbsorption
open D5.S1.Digit.Infinite.ResetCodebook.Spectral

namespace FrankContact

/-- Every integer in the length-`n` balanced ternary interval admits an absorbing
input word using only the digits zero and minus one. -/
private theorem exists_absorbing_word (k n : ℕ) (s : ℤ)
    (hlo : 1 - (3 : ℤ) ^ n ≤ 2 * s) (hhi : 2 * s ≤ (3 : ℤ) ^ n - 1) :
    ∃ w : Word n, (∀ i, w i = 0 ∨ w i = 2) ∧ (run k s w).1 = 0 := by
  induction n generalizing s with
  | zero =>
    simp only [pow_zero] at hlo hhi
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by change s = 0; omega⟩
  | succ n ih =>
    let b := (s + 1) % 3 - 1
    let t := (s + 1) / 3
    have hb : -1 ≤ b ∧ b ≤ 1 := by dsimp [b]; omega
    have hst : s = 3 * t + b := by dsimp [t, b]; omega
    obtain ⟨m, hm⟩ : Odd ((3 : ℤ) ^ n) := (by decide : Odd (3 : ℤ)).pow
    rw [pow_succ, hm] at hlo hhi
    obtain ⟨w, hw, hend⟩ := ih t (by omega) (by omega)
    obtain ⟨h0, _, h2⟩ := digitValue_alphabet k
    obtain ⟨d, e, hd, hde⟩ : ∃ d e : Digit, (d = 0 ∨ d = 2) ∧
        digitValue k e - digitValue k d = b := by
      rcases (show b = -1 ∨ b = 0 ∨ b = 1 by omega) with h | h | h
      · exact ⟨0, 2, Or.inl rfl, by omega⟩
      · exact ⟨0, 0, Or.inl rfl, by omega⟩
      · exact ⟨2, 0, Or.inr rfl, by omega⟩
    have hout : outputDigit k s d = e := (outputDigit_eq_iff k s d e).2 (by omega)
    have hstep : step k s d = t := by
      have h := step_spec k s d
      rw [hout] at h
      omega
    refine ⟨Fin.cons d w, ?_, ?_⟩
    · exact Fin.cases hd hw
    · simpa [run, hstep] using hend

theorem surviving_card_le (k n : ℕ) (s : ℤ)
    (hlo : 1 - (3 : ℤ) ^ n ≤ 2 * s) (hhi : 2 * s ≤ (3 : ℤ) ^ n - 1) :
    (Finset.univ.filter fun w : Word n => (run k s w).1 ≠ 0).card ≤ 3 ^ n - 1 := by
  obtain ⟨w, _, hw⟩ := exists_absorbing_word k n s hlo hhi
  let survivors := Finset.univ.filter fun v : Word n => (run k s v).1 ≠ 0
  change survivors.card ≤ _
  have hproper : survivors ⊂ Finset.univ := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.subset_univ _, fun he => ?_⟩
    have hm : w ∈ survivors := he.symm ▸ Finset.mem_univ w
    exact (Finset.mem_filter.mp hm).2 hw
  have hc := Finset.card_lt_card hproper
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hc
  omega

private theorem power_row_sum_upper (k n : ℕ) (hn : 2 * size k + 1 ≤ 3 ^ n) (i : State k) :
    (∑ j, (transition k ^ n) i j) ≤ 3 ^ n - 1 := by
  have hi : height i ≤ size k := Nat.succ_le_of_lt i.isLt
  have hn' : (2 : ℤ) * size k + 1 ≤ 3 ^ n := by exact_mod_cast hn
  have hi' : (height i : ℤ) ≤ size k := by exact_mod_cast hi
  rw [power_row_sum_surviving]
  exact surviving_card_le k n (displacement i)
    (by unfold displacement; omega) (by unfold displacement; omega)

private theorem normalized_pow_apply (k n : ℕ) (i j : State k) :
    (normalizedTransition k ^ n) i j = (1 / 3 : ℝ) ^ n * ((transition k ^ n) i j : ℝ) := by
  change ((((1 / 3 : ℝ) • (Nat.castRingHom ℝ).mapMatrix (transition k)) ^ n) i j) = _
  rw [smul_pow, ← map_pow]
  rfl

/-- Any length that spans the retained integer states loses a full word from each row. -/
private theorem normalized_power_row_upper (k n : ℕ) (hn : 2 * size k + 1 ≤ 3 ^ n) (i : State k) :
    (∑ j, (normalizedTransition k ^ n) i j) ≤ 1 - (1 / 3 : ℝ) ^ n := by
  have hc : (∑ j, ((transition k ^ n) i j : ℝ)) + 1 ≤ (3 : ℝ) ^ n := by
    exact_mod_cast (show (∑ j, (transition k ^ n) i j) + 1 ≤ 3 ^ n from by
      have h := power_row_sum_upper k n hn i
      omega)
  simp only [normalized_pow_apply]
  rw [← Finset.mul_sum]
  have hp : (1 / 3 : ℝ) ^ n * (3 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have h := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (1 / 3 : ℝ) ^ n)
  rw [mul_add, mul_one, hp] at h
  linarith

private theorem normalized_radius_eq (k : ℕ) (hk : 0 < k) :
    realRadius (normalizedTransition k) = (1 / 3 : ℝ) * contactRadius k := by
  let : Nonempty (State k) := ⟨⟨0, size_pos hk⟩⟩
  let R : Matrix (State k) (State k) ℕ → Matrix (State k) (State k) ℝ := (Nat.castRingHom
    ℝ).mapMatrix
  change realRadius ((1 / 3 : ℝ) • R (transition k)) = (1 / 3 : ℝ) * realRadius (R (contact k))
  have hscale : realRadius ((1 / 3 : ℝ) • R (transition k)) =
      (1 / 3 : ℝ) * realRadius (R (transition k)) :=
    radius_smul _ _ (by norm_num)
  rw [hscale, realRadius, realRadius, transition_eq_contact_transpose]
  have htranspose :
      Complex.ofRealHom.mapMatrix (R (contact k).transpose) =
        (Complex.ofRealHom.mapMatrix (R (contact k))).transpose := by
    ext i j
    rfl
  rw [htranspose, Matrix.spectralRadius_transpose]

private theorem retained_block_exists (k : ℕ) :
    ∃ n : ℕ, 0 < n ∧ 2 * size k + 1 ≤ 3 ^ n := by
  refine ⟨(Nat.log 3 (2 * size k + 1)).succ, Nat.succ_pos _, ?_⟩
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 3) _).le

/-- The normalized transition drops a definite fraction of mass in one block. -/
private theorem normalized_radius_power_upper (k n : ℕ) (hk : 0 < k) (hn : 0 < n)
    (hspan : 2 * size k + 1 ≤ 3 ^ n) :
    realRadius (normalizedTransition k) ^ n ≤ 1 - (1 / 3 : ℝ) ^ n := by
  let : Nonempty (State k) := ⟨⟨0, size_pos hk⟩⟩
  let B := Complex.ofRealHom.mapMatrix (normalizedTransition k ^ n)
  have hB (i j : State k) : ‖B i j‖ = (normalizedTransition k ^ n) i j := by
    change ‖Complex.ofReal ((normalizedTransition k ^ n) i j)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs]
    apply abs_of_nonneg
    rw [normalized_pow_apply]
    positivity
  let q := (1 - (1 / 3 : ℝ) ^ n).toNNReal
  have hq : (q : ℝ) = 1 - (1 / 3 : ℝ) ^ n :=
    Real.coe_toNNReal _ (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
  have hnorm : ‖B‖₊ ≤ q := by
    apply NNReal.coe_le_coe.mp
    rw [coe_nnnorm, Matrix.linfty_opNorm_def]
    apply NNReal.coe_le_coe.mpr
    apply Finset.sup_le
    intro i _
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_sum, coe_nnnorm, hB, hq]
    exact normalized_power_row_upper k n hspan i
  rw [realRadius, ← ENNReal.toReal_pow]
  have hpow := spectrum.spectralRadius_pow_le (𝕜 := ℂ)
    (Complex.ofRealHom.mapMatrix (normalizedTransition k)) n hn.ne'
  rw [← map_pow] at hpow
  calc
    _ ≤ (q : ℝ) := ENNReal.toReal_mono ENNReal.coe_ne_top
      (hpow.trans ((spectralRadius_le_nnnorm B).trans (ENNReal.coe_le_coe.mpr hnorm)))
    _ = _ := hq

/-- Every positive parameter has contact spectral radius strictly below three. -/
private theorem contactRadius_lt_three (k : ℕ) (hk : 0 < k) : contactRadius k < 3 := by
  obtain ⟨n, hn, hspan⟩ := retained_block_exists k
  have h := normalized_radius_power_upper k n hk hn hspan
  by_contra! hbad
  have hr : 1 ≤ realRadius (normalizedTransition k) := by rw [normalized_radius_eq k hk]; linarith
  have hp := one_le_pow₀ hr (n := n)
  have hpos : 0 < (1 / 3 : ℝ) ^ n := by positivity
  linarith

theorem contactRadius_lt_three_all (k : ℕ) : contactRadius k < 3 := by
  by_cases hk : k = 0
  · subst k
    let : IsEmpty (State 0) := by change IsEmpty (Fin 0); infer_instance
    unfold contactRadius realRadius
    rw [spectrum.SpectralRadius.of_subsingleton]
    norm_num
  · exact contactRadius_lt_three k (Nat.pos_of_ne_zero hk)

end FrankContact

end
