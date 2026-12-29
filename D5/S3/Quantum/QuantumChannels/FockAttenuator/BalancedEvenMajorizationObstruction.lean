/- GID: D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction
   generality: I
   mirror-B: D5/B/S3/Quantum/QuantumChannels/FockAttenuator/BalancedEvenMajorizationObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fixed 2-photon state beats vacuum Ky Fan 2-sum for positive even Fock channels. -/

import D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedAttainment
import D5.S3.Quantum.QuantumChannels.FockAttenuator.OccupationCoefficients

/-!
# Universal vacuum-majorization obstruction for positive even balanced Fock attenuators

For every positive even environment occupation `n = 2 k` (`k ≥ 1`) at balanced
transmissivity `η = 1 / 2`, the vacuum output of the Fock attenuator has
binomial spectrum `p_a = C(2k, a) / 2^(2k)` with Ky Fan 2-sum
`b (1 + r)` where `b = C(2k, k) / 2^(2k)` and `r = k / (k + 1)`.
For the single fixed pure input `ψ = (3 |0⟩ + |2⟩) / √10`, evaluating the
actual infinite-dimensional attenuator output on the orthonormal pair
`v₁ = |k⟩` and `v₂ = (|k - 1⟩ - |k + 1⟩) / √2` exceeds `b (1 + r)` by at least
`b / 40 > 0` for every `k ≥ 1` (at `k = 1`, the lower bound gives `61 / 80 > 3 / 4`).
-/

noncomputable section

open scoped BigOperators InnerProductSpace ENNReal NNReal ComplexOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedEvenMajorizationObstruction

open Bargmann BeamSplitter Attenuator DisplacementCovariance BalancedHalfCap

private abbrev e (n : ℕ) : Fock := lp.single 2 n (1 : ℂ)
private def proj (x : Fock) : Fock →L[ℂ] Fock := InnerProductSpace.rankOne ℂ x x

/-- Fixed normalized superposition `(3 |0⟩ + |2⟩) / √10`. -/
def obstructionInput : Fock :=
  ((3 / Real.sqrt 10 : ℝ) : ℂ) • e 0 + ((1 / Real.sqrt 10 : ℝ) : ℂ) • e 2

/-- First orthonormal probe vector `|k⟩`. -/
def probeOne (k : ℕ) : Fock := e k

/-- Second probe vector `(|k - 1⟩ - |k + 1⟩) / √2`, orthonormal to `probeOne k` for `k ≥ 1`. -/
def probeTwo (k : ℕ) : Fock :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (e (k - 1) - e (k + 1))

private lemma e_apply (n j : ℕ) : e n j = if j = n then 1 else 0 := by
  simp [e, lp.single_apply, Pi.single_apply]

private lemma e_norm (n : ℕ) : ‖e n‖ = 1 := by
  simp [e, lp.norm_single]

private lemma inner_e_self (n : ℕ) : ⟪e n, e n⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, e_norm]; simp

private lemma inner_e_ne {m n : ℕ} (h : m ≠ n) : ⟪e m, e n⟫_ℂ = 0 := by
  simp [e, lp.inner_single_left, lp.single_apply, h]

private lemma inner_e_right (x : Fock) (n : ℕ) : ⟪e n, x⟫_ℂ = x n := by
  simp [e, lp.inner_single_left]

lemma obstructionInput_norm : ‖obstructionInput‖ = 1 := by
  have hsq : ‖obstructionInput‖ ^ 2 = 1 := by
    have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    have hreal : (3 / Real.sqrt 10) * (3 / Real.sqrt 10) +
        (1 / Real.sqrt 10) * (1 / Real.sqrt 10) = 1 := by
      have hs : Real.sqrt 10 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs]
      nlinarith [h10]
    have hinner : (⟪obstructionInput, obstructionInput⟫_ℂ).re = 1 := by
      unfold obstructionInput
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        inner_e_self, inner_e_ne (by decide : (0 : ℕ) ≠ 2), inner_e_ne (by decide : (2 : ℕ) ≠ 0),
        mul_zero, add_zero, zero_add, mul_one, Complex.conj_ofReal]
      exact_mod_cast hreal
    have hn : (⟪obstructionInput, obstructionInput⟫_ℂ).re = ‖obstructionInput‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    linarith
  nlinarith [norm_nonneg obstructionInput]

lemma probe_orthonormal {k : ℕ} (hk : 1 ≤ k) :
    ‖probeOne k‖ = 1 ∧ ‖probeTwo k‖ = 1 ∧ ⟪probeOne k, probeTwo k⟫_ℂ = 0 := by
  refine ⟨e_norm k, ?_, ?_⟩
  · have hsq : ‖probeTwo k‖ ^ 2 = 1 := by
      have hne1 : k - 1 ≠ k + 1 := by omega
      have hne2 : k + 1 ≠ k - 1 := by omega
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hreal : (1 / Real.sqrt 2) * ((1 / Real.sqrt 2) * (1 + 1)) = 1 := by
        have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hs]
        nlinarith [h2]
      have hinner : (⟪probeTwo k, probeTwo k⟫_ℂ).re = 1 := by
        unfold probeTwo
        simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
          inner_e_self, inner_e_ne hne1, inner_e_ne hne2, sub_zero, zero_sub,
          Complex.conj_ofReal, mul_neg, sub_neg_eq_add, mul_one]
        rw [← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]
        linarith [hreal]
      have hn : (⟪probeTwo k, probeTwo k⟫_ℂ).re = ‖probeTwo k‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      linarith
    nlinarith [norm_nonneg (probeTwo k)]
  · unfold probeOne probeTwo
    rw [inner_smul_right, inner_sub_right, inner_e_ne (by omega), inner_e_ne (by omega),
      sub_self, mul_zero]

private lemma lp_sq_hasSum (x : Fock) : HasSum (fun j : ℕ => ‖x j‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) x)

private lemma inner_pureAttenuator_eq_tsum (n : ℕ) (x v : Fock) :
    (⟪v, pureAttenuatorOperator (1 / 2) balanced (pointMassEnvironment n) x v⟫_ℂ).re =
      ∑' j : ℕ, ‖⟪v, beamSplitter (1 / 2) balanced (tensor x (e n)) j⟫_ℂ‖ ^ 2 := by
  rw [point_mass_pure_attenuator]
  let V := beamSplitter (1 / 2) balanced (tensor x (e n))
  have hVsq : HasSum (fun j : ℕ => ‖V j‖ ^ 2) (‖V‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) V)
  have hV : Summable (fun j => proj (V j)) := by
    apply Summable.of_norm
    simpa only [proj, InnerProductSpace.norm_rankOne, ← sq] using hVsq.summable
  let φ : (Fock →L[ℂ] Fock) →L[ℝ] ℝ :=
    Complex.reCLM.comp
      (((innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ Fock v)).restrictScalars ℝ)
  have hs : HasSum (fun j : ℕ => (⟪v, proj (V j) v⟫_ℂ).re)
      (⟪v, (∑' j : ℕ, proj (V j)) v⟫_ℂ).re := hV.hasSum.mapL φ
  change (⟪v, (∑' j : ℕ, proj (V j)) v⟫_ℂ).re = _
  rw [← hs.tsum_eq]
  apply tsum_congr; intro j
  simp only [proj, InnerProductSpace.rankOne_apply, inner_smul_right]
  rw [← inner_conj_symm v (V j), Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    Complex.norm_conj]

private lemma choose_adj_mul {k : ℕ} (hk : 1 ≤ k) :
    (2 * k).choose (k + 1) * (k + 1) = (2 * k).choose k * k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * k by omega)
  rw [show 2 * k - k = k by omega] at h1
  rw [show 2 * k - (k + 1) = k - 1 by omega] at h2
  have hk_fac : k.factorial = k * (k - 1).factorial := by
    cases k with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  have hpos : 0 < k.factorial * (k - 1).factorial :=
    mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have heq : (2 * k).choose (k + 1) * (k + 1) * (k.factorial * (k - 1).factorial) =
      (2 * k).choose k * k * (k.factorial * (k - 1).factorial) := by
    have hL : (2 * k).choose (k + 1) * (k + 1).factorial * (k - 1).factorial =
        (2 * k).factorial := h2
    have hR : (2 * k).choose k * k.factorial * k.factorial = (2 * k).factorial := h1
    rw [Nat.factorial_succ] at hL
    have hR' : (2 * k).choose k * k.factorial * (k * (k - 1).factorial) = (2 * k).factorial := by
      rw [← hk_fac]; exact hR
    linarith [hL, hR']
  exact Nat.eq_of_mul_eq_mul_right hpos heq

private lemma choose_le_choose_half {n a b : ℕ} (hab : a ≤ b) (hb : 2 * b ≤ n) :
    n.choose a ≤ n.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m ham ih =>
    have hstep : n.choose m ≤ n.choose (m + 1) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show m ≤ n by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ n by omega)
      have hnm : n - m = (n - (m + 1)) + 1 := by omega
      rw [hnm, Nat.factorial_succ] at h1
      rw [Nat.factorial_succ] at h2
      have hpos : 0 < m.factorial * (n - (m + 1)).factorial :=
        mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      have hmul : n.choose m * (n - (m + 1) + 1) * (m.factorial * (n - (m + 1)).factorial) =
          n.choose (m + 1) * (m + 1) * (m.factorial * (n - (m + 1)).factorial) := by
        linarith [h1, h2]
      have heq := Nat.eq_of_mul_eq_mul_right hpos hmul
      have hle_fac : m + 1 ≤ n - (m + 1) + 1 := by omega
      have hle_prod : n.choose m * (m + 1) ≤ n.choose (m + 1) * (m + 1) := by
        calc
          n.choose m * (m + 1) ≤ n.choose m * (n - (m + 1) + 1) :=
            Nat.mul_le_mul_left _ hle_fac
          _ = n.choose (m + 1) * (m + 1) := heq
      exact Nat.le_of_mul_le_mul_right hle_prod (Nat.succ_pos m)
    exact (ih (by omega)).trans hstep

private lemma balanced_zero_photon_amp (n i j : ℕ) (hN : i + j = n) :
    fockExpansion (Real.sqrt (1 / 2)) (Real.sqrt (1 / 2)) 0 n j i =
      (((-1 : ℝ) ^ i * Real.sqrt ((n.choose i : ℝ) / 2 ^ n) : ℝ) : ℂ) := by
  classical
  have hcard : i ≤ n := by omega
  let t : ℝ := Real.sqrt (1 / 2 : ℝ)
  have ht2 : t ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  simp only [fockExpansion, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, fock_pair_coordinate]
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero,
    one_mul, Nat.factorial_zero, Real.sqrt_one, zero_add]
  rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin (n + 1))]
  · have hj : j = n - i := by omega
    simp only [hj, true_and, ↓reduceIte, mul_one]
    apply congrArg Complex.ofReal
    have hpow : (-t) ^ i * t ^ (n - i) = (-1 : ℝ) ^ i * t ^ n := by
      rw [neg_pow, mul_assoc, ← pow_add, show i + (n - i) = n by omega]
    have hpos : 0 ≤ (n.choose i : ℝ) * t ^ n * Real.sqrt (i.factorial : ℝ) *
        Real.sqrt ((n - i).factorial : ℝ) / Real.sqrt (n.factorial : ℝ) := by positivity
    have hsqrt_eq : (n.choose i : ℝ) * t ^ n * Real.sqrt (i.factorial : ℝ) *
        Real.sqrt ((n - i).factorial : ℝ) / Real.sqrt (n.factorial : ℝ) =
        Real.sqrt ((n.choose i : ℝ) / 2 ^ n) := by
      apply (sq_eq_sq₀ hpos (Real.sqrt_nonneg _)).mp
      have hfact := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_mul_factorial_mul_factorial hcard)
      simp only [Nat.cast_mul] at hfact
      have hf : (n.factorial : ℝ) ≠ 0 := by positivity
      have htn : (t ^ n) ^ 2 = 1 / 2 ^ n := by
        rw [pow_right_comm t n 2, ht2, one_div, inv_pow, one_div]
      rw [div_pow, mul_pow, mul_pow, mul_pow, htn, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (by positivity)]
      field_simp [hf]
      linear_combination (n.choose i : ℝ) * hfact
    calc
      (n.choose i : ℝ) * (-t) ^ i * t ^ (n - i) * Real.sqrt (i.factorial : ℝ) *
          Real.sqrt ((n - i).factorial : ℝ) / Real.sqrt (n.factorial : ℝ)
        = (-1 : ℝ) ^ i * ((n.choose i : ℝ) * t ^ n * Real.sqrt (i.factorial : ℝ) *
            Real.sqrt ((n - i).factorial : ℝ) / Real.sqrt (n.factorial : ℝ)) := by
          rw [mul_assoc (n.choose i : ℝ), hpow]; ring
      _ = (-1 : ℝ) ^ i * Real.sqrt ((n.choose i : ℝ) / 2 ^ n) := by rw [hsqrt_eq]
  · intro b _ hb
    have hbi : (b : ℕ) ≠ i := fun h => hb (Fin.ext h)
    have hne : ¬ (j = n - (b : ℕ) ∧ i = (b : ℕ)) := fun h => hbi h.2.symm
    simp only [hne, ↓reduceIte, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma balanced_two_center_amp {k : ℕ} (hk : 1 ≤ k) :
    fockExpansion (Real.sqrt (1 / 2)) (Real.sqrt (1 / 2)) 2 (2 * k) (k + 1) (k + 1) =
      (((-1 : ℝ) ^ k * Real.sqrt (((2 * k).choose k : ℝ) / (2 * 2 ^ (2 * k))) : ℝ) : ℂ) := by
  classical
  let t : ℝ := Real.sqrt (1 / 2 : ℝ)
  have ht2 : t ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hterm (a : Fin 3) :
      (∑ b : Fin (2 * k + 1),
        ((((Nat.choose 2 a : ℝ) * ((2 * k).choose b : ℝ) * t ^ (a : ℕ) * t ^ (2 - (a : ℕ)) *
          (-t) ^ (b : ℕ) * t ^ (2 * k - (b : ℕ)) *
          Real.sqrt (((a : ℕ) + (b : ℕ)).factorial : ℝ) *
          Real.sqrt ((2 - (a : ℕ) + (2 * k - (b : ℕ))).factorial : ℝ) /
          (Real.sqrt ((2 : ℕ).factorial : ℝ) * Real.sqrt ((2 * k).factorial : ℝ)) : ℝ) : ℂ) *
          (if k + 1 = 2 - (a : ℕ) + (2 * k - (b : ℕ)) ∧ k + 1 = (a : ℕ) + (b : ℕ) then 1 else 0))) =
      ((((Nat.choose 2 a : ℝ) * ((2 * k).choose (k + 1 - (a : ℕ)) : ℝ) *
        (-1 : ℝ) ^ (k + 1 - (a : ℕ)) *
        t ^ (2 * k + 2) * ((k + 1).factorial : ℝ) /
        (Real.sqrt 2 * Real.sqrt ((2 * k).factorial : ℝ)) : ℝ) : ℂ)) := by
    let b0 : Fin (2 * k + 1) := ⟨k + 1 - (a : ℕ), by omega⟩
    rw [Finset.sum_eq_single b0]
    · have ha : (a : ℕ) ≤ 2 := by omega
      have hb0 : (b0 : ℕ) = k + 1 - (a : ℕ) := rfl
      have h1 : (a : ℕ) + (b0 : ℕ) = k + 1 := by omega
      have h2 : 2 - (a : ℕ) + (2 * k - (b0 : ℕ)) = k + 1 := by omega
      rw [h1, h2, ite_eq_left ⟨rfl, rfl⟩, mul_one]
      apply congrArg Complex.ofReal
      have hsqf : Real.sqrt ((k + 1).factorial : ℝ) * Real.sqrt ((k + 1).factorial : ℝ) =
          ((k + 1).factorial : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
      have hpow : t ^ (a : ℕ) * t ^ (2 - (a : ℕ)) * (-t) ^ (b0 : ℕ) * t ^ (2 * k - (b0 : ℕ)) =
          (-1 : ℝ) ^ (b0 : ℕ) * t ^ (2 * k + 2) := by
        rw [neg_pow]
        have he1 : t ^ (a : ℕ) * t ^ (2 - (a : ℕ)) = t ^ 2 := by
          rw [← pow_add, show (a : ℕ) + (2 - (a : ℕ)) = 2 by omega]
        have he2 : t ^ (b0 : ℕ) * t ^ (2 * k - (b0 : ℕ)) = t ^ (2 * k) := by
          rw [← pow_add, show (b0 : ℕ) + (2 * k - (b0 : ℕ)) = 2 * k by omega]
        have he3 : t ^ 2 * t ^ (2 * k) = t ^ (2 * k + 2) := by rw [← pow_add, add_comm]
        calc
          t ^ (a : ℕ) * t ^ (2 - (a : ℕ)) * ((-1 : ℝ) ^ (b0 : ℕ) * t ^ (b0 : ℕ)) *
              t ^ (2 * k - (b0 : ℕ))
            = (-1 : ℝ) ^ (b0 : ℕ) * ((t ^ (a : ℕ) * t ^ (2 - (a : ℕ))) *
                (t ^ (b0 : ℕ) * t ^ (2 * k - (b0 : ℕ)))) := by ring
          _ = (-1 : ℝ) ^ (b0 : ℕ) * t ^ (2 * k + 2) := by rw [he1, he2, he3]
      simp only [Nat.factorial_two, Nat.cast_ofNat]
      calc
        (Nat.choose 2 a : ℝ) * ((2 * k).choose (b0 : ℕ) : ℝ) * t ^ (a : ℕ) * t ^ (2 - (a : ℕ)) *
            (-t) ^ (b0 : ℕ) * t ^ (2 * k - (b0 : ℕ)) *
            Real.sqrt ((k + 1).factorial : ℝ) * Real.sqrt ((k + 1).factorial : ℝ) /
            (Real.sqrt 2 * Real.sqrt ((2 * k).factorial : ℝ))
          = (Nat.choose 2 a : ℝ) * ((2 * k).choose (b0 : ℕ) : ℝ) *
              (t ^ (a : ℕ) * t ^ (2 - (a : ℕ)) * (-t) ^ (b0 : ℕ) * t ^ (2 * k - (b0 : ℕ))) *
              (Real.sqrt ((k + 1).factorial : ℝ) * Real.sqrt ((k + 1).factorial : ℝ)) /
              (Real.sqrt 2 * Real.sqrt ((2 * k).factorial : ℝ)) := by ring
        _ = _ := by rw [hpow, hsqf, hb0]; ring
    · intro b _ hb
      have hne : ¬ (k + 1 = 2 - (a : ℕ) + (2 * k - (b : ℕ)) ∧ k + 1 = (a : ℕ) + (b : ℕ)) := by
        rintro ⟨_, heq⟩; apply hb; apply Fin.ext; dsimp only [b0]; omega
      simp only [hne, ↓reduceIte, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hstep : fockExpansion (Real.sqrt (1 / 2)) (Real.sqrt (1 / 2)) 2 (2 * k) (k + 1) (k + 1) =
      ∑ a : Fin 3, (((Nat.choose 2 a : ℝ) * ((2 * k).choose (k + 1 - (a : ℕ)) : ℝ) *
        (-1 : ℝ) ^ (k + 1 - (a : ℕ)) *
        t ^ (2 * k + 2) * ((k + 1).factorial : ℝ) /
        (Real.sqrt 2 * Real.sqrt ((2 * k).factorial : ℝ)) : ℝ) : ℂ) := by
    simp only [fockExpansion, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, fock_pair_coordinate]
    exact Finset.sum_congr rfl fun a _ => hterm a
  rw [hstep, Fin.sum_univ_three]
  have hv0 : ((0 : Fin 3) : ℕ) = 0 := rfl
  have hv1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have hv2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  have hc0 : Nat.choose 2 0 = 1 := by decide
  have hc1 : Nat.choose 2 1 = 2 := by decide
  have hc2 : Nat.choose 2 2 = 1 := by decide
  simp only [hv0, hv1, hv2, hc0, hc1, hc2, Nat.sub_zero,
    show k + 1 - 1 = k by omega, show k + 1 - 2 = k - 1 by omega, Nat.cast_one, Nat.cast_ofNat]
  rw [← Complex.ofReal_add, ← Complex.ofReal_add]
  apply congrArg Complex.ofReal
  have hsym : (2 * k).choose (k + 1) = (2 * k).choose (k - 1) := by
    rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k), show 2 * k - (k + 1) = k - 1 by omega]
  have hratio : ((k + 1 : ℝ)) * ((2 * k).choose (k + 1) : ℝ) =
      (k : ℝ) * ((2 * k).choose k : ℝ) := by
    have h2 := choose_adj_mul hk
    exact_mod_cast (by linarith [h2] : (k + 1) * (2 * k).choose (k + 1) = k * (2 * k).choose k)
  have hpow_neg1 : (-1 : ℝ) ^ (k + 1) = -(-1 : ℝ) ^ k := by rw [pow_succ]; ring
  have hpow_neg2 : (-1 : ℝ) ^ (k - 1) = -(-1 : ℝ) ^ k := by
    have h1 : (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) = (-1 : ℝ) ^ k := by
      rw [← pow_succ, show k - 1 + 1 = k by omega]
    linarith
  have hcomb :
      ((2 * k).choose (k + 1) : ℝ) * (-1 : ℝ) ^ (k + 1) +
        2 * ((2 * k).choose k : ℝ) * (-1 : ℝ) ^ k +
        ((2 * k).choose (k - 1) : ℝ) * (-1 : ℝ) ^ (k - 1) =
      (-1 : ℝ) ^ k * (2 / (k + 1 : ℝ)) * ((2 * k).choose k : ℝ) := by
    rw [← hsym, hpow_neg1, hpow_neg2]
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hk1]
    linear_combination -2 * hratio
  have hmag :
      (2 / (k + 1 : ℝ)) * ((2 * k).choose k : ℝ) * t ^ (2 * k + 2) * ((k + 1).factorial : ℝ) /
        (Real.sqrt 2 * Real.sqrt ((2 * k).factorial : ℝ)) =
      Real.sqrt (((2 * k).choose k : ℝ) / (2 * 2 ^ (2 * k))) := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    have hfact := congrArg (fun m : ℕ => (m : ℝ))
      (Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega))
    rw [show 2 * k - k = k by omega] at hfact
    simp only [Nat.cast_mul] at hfact
    have hk1f : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have htp : (t ^ (2 * k + 2)) ^ 2 = 1 / (4 * 2 ^ (2 * k)) := by
      rw [pow_right_comm t (2 * k + 2) 2, ht2, pow_add, pow_two]
      simp only [one_div, inv_pow, mul_inv]
      norm_num
      ring
    have h2kf : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
    have hk1ne : (k + 1 : ℝ) ≠ 0 := by positivity
    rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, htp, hk1f,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (by positivity)]
    field_simp [h2kf, hk1ne]
    linear_combination 4 * ((2 * k).choose k : ℝ) * hfact
  calc
    1 * ((2 * k).choose (k + 1) : ℝ) * (-1 : ℝ) ^ (k + 1) * t ^ (2 * k + 2) *
        ((k + 1).factorial : ℝ) / (Real.sqrt 2 * Real.sqrt ((2 * k).factorial : ℝ)) +
      2 * ((2 * k).choose k : ℝ) * (-1 : ℝ) ^ k * t ^ (2 * k + 2) *
        ((k + 1).factorial : ℝ) / (Real.sqrt 2 * Real.sqrt ((2 * k).factorial : ℝ)) +
      1 * ((2 * k).choose (k - 1) : ℝ) * (-1 : ℝ) ^ (k - 1) * t ^ (2 * k + 2) *
        ((k + 1).factorial : ℝ) / (Real.sqrt 2 * Real.sqrt ((2 * k).factorial : ℝ))
      = (((2 * k).choose (k + 1) : ℝ) * (-1 : ℝ) ^ (k + 1) +
          2 * ((2 * k).choose k : ℝ) * (-1 : ℝ) ^ k +
          ((2 * k).choose (k - 1) : ℝ) * (-1 : ℝ) ^ (k - 1)) *
        t ^ (2 * k + 2) * ((k + 1).factorial : ℝ) /
        (Real.sqrt 2 * Real.sqrt ((2 * k).factorial : ℝ)) := by ring
    _ = (-1 : ℝ) ^ k * ((2 / (k + 1 : ℝ)) * ((2 * k).choose k : ℝ) * t ^ (2 * k + 2) *
        ((k + 1).factorial : ℝ) / (Real.sqrt 2 * Real.sqrt ((2 * k).factorial : ℝ))) := by
      rw [hcomb]; ring
    _ = (-1 : ℝ) ^ k * Real.sqrt (((2 * k).choose k : ℝ) / (2 * 2 ^ (2 * k))) := by rw [hmag]

/-- Exact Ky Fan 2-norm upper bound for the vacuum output at positive even occupation `2 k ≥ 2`:
for every orthonormal pair `(u₁, u₂)` in Fock space,
`Re ⟪u₁, A_vac u₁⟫ + Re ⟪u₂, A_vac u₂⟫ ≤ b (1 + r)`. -/
theorem balanced_even_vacuum_kyfan2_le {k : ℕ} (hk : 1 ≤ k)
    (u₁ u₂ : Fock) (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) (horth : ⟪u₁, u₂⟫_ℂ = 0) :
    let b : ℝ := ((2 * k).choose k : ℝ) / 2 ^ (2 * k)
    let r : ℝ := (k : ℝ) / (k + 1 : ℝ)
    let Avac := attenuatorOperator (1 / 2) balanced (pointMassEnvironment (2 * k)) (fockDensity 0)
    (⟪u₁, Avac u₁⟫_ℂ).re + (⟪u₂, Avac u₂⟫_ℂ).re ≤ b * (1 + r) := by
  dsimp only
  let b : ℝ := ((2 * k).choose k : ℝ) / 2 ^ (2 * k)
  let r : ℝ := (k : ℝ) / (k + 1 : ℝ)
  have hunit0 : ‖e 0‖ = 1 := e_norm 0
  change (⟪u₁, attenuatorOperator (1 / 2) balanced (pointMassEnvironment (2 * k))
      (pureDensity (e 0) hunit0) u₁⟫_ℂ).re +
    (⟪u₂, attenuatorOperator (1 / 2) balanced (pointMassEnvironment (2 * k))
      (pureDensity (e 0) hunit0) u₂⟫_ℂ).re ≤ b * (1 + r)
  rw [attenuator_pureDensity_eq, inner_pureAttenuator_eq_tsum, inner_pureAttenuator_eq_tsum]
  let p : ℕ → ℝ := fun a => ((2 * k).choose a : ℝ) / 2 ^ (2 * k)
  have hslice (v : Fock) (j : ℕ) :
      ‖⟪v, beamSplitter (1 / 2) balanced (tensor (e 0) (e (2 * k))) j⟫_ℂ‖ ^ 2 =
        if j ≤ 2 * k then p (2 * k - j) * ‖v (2 * k - j)‖ ^ 2 else 0 := by
    by_cases hj : j ≤ 2 * k
    · simp only [hj, ↓reduceIte]
      let a := 2 * k - j
      have hvec : beamSplitter (1 / 2) balanced (tensor (e 0) (e (2 * k))) j =
          (((-1 : ℝ) ^ a * Real.sqrt (p a) : ℝ) : ℂ) • e a := by
        apply lp.ext; funext i
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, e_apply]
        by_cases hlt : i + j < 2 * k
        · have hne : i ≠ a := by omega
          simp only [hne, ↓reduceIte, mul_zero]
          exact occupation_coefficient_below_environment (1 / 2) balanced (2 * k) j i hlt (e 0)
        · rw [occupation_coefficient_of_total (1 / 2) balanced (2 * k) j i (by omega) (e 0),
            e_apply]
          by_cases hia : i = a
          · subst hia
            have hm : a + j - 2 * k = 0 := by omega
            simp only [hm, ↓reduceIte, one_mul, mul_one]
            rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
            exact balanced_zero_photon_amp (2 * k) a j (by omega)
          · have hnz : i + j - 2 * k ≠ 0 := by omega
            simp only [hnz, hia, ↓reduceIte, zero_mul, mul_zero]
      rw [hvec, inner_smul_right, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, mul_pow, abs_pow, abs_neg, abs_one]
      simp only [one_pow, one_mul]
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by dsimp [p]; positivity),
        ← inner_conj_symm, Complex.norm_conj, inner_e_right]
    · simp only [hj, ↓reduceIte]
      have hvec : beamSplitter (1 / 2) balanced (tensor (e 0) (e (2 * k))) j = 0 := by
        apply lp.ext; funext i
        rw [occupation_coefficient_of_total (1 / 2) balanced (2 * k) j i (by omega) (e 0),
          e_apply]
        have hnz : i + j - 2 * k ≠ 0 := by omega
        simp only [hnz, ↓reduceIte, zero_mul]; rfl
      rw [hvec, inner_zero_right, norm_zero, zero_pow two_ne_zero]
  simp_rw [hslice]
  -- Reindex finite sum `j ≤ 2k` to `a ∈ range (2k + 1)`.
  have hsum_eq (v : Fock) :
      (∑' j : ℕ, if j ≤ 2 * k then p (2 * k - j) * ‖v (2 * k - j)‖ ^ 2 else 0) =
        ∑ a ∈ Finset.range (2 * k + 1), p a * ‖v a‖ ^ 2 := by
    rw [tsum_eq_sum (s := Finset.range (2 * k + 1))]
    · refine Finset.sum_bij (fun j _ => 2 * k - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_range] at hj₁ hj₂; omega
      · intro a ha; simp only [Finset.mem_range] at ha
        exact ⟨2 * k - a, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj; simp only [Finset.mem_range] at hj
        have hle : j ≤ 2 * k := by omega
        simp only [hle, ↓reduceIte]
    · intro j hj; simp only [Finset.mem_range, not_lt] at hj
      have hgt : ¬ j ≤ 2 * k := by omega
      simp only [hgt, ↓reduceIte]
  rw [hsum_eq u₁, hsum_eq u₂, ← Finset.sum_add_distrib]
  let w : ℕ → ℝ := fun a => ‖u₁ a‖ ^ 2 + ‖u₂ a‖ ^ 2
  have hw_le1 (a : ℕ) : w a ≤ 1 := by
    -- Bessel's inequality for orthonormal `{u₁, u₂}` applied to `e a`.
    have hnn : 0 ≤ ‖e a - (⟪u₁, e a⟫_ℂ • u₁ + ⟪u₂, e a⟫_ℂ • u₂)‖ ^ 2 := sq_nonneg _
    have hexp : ‖e a - (⟪u₁, e a⟫_ℂ • u₁ + ⟪u₂, e a⟫_ℂ • u₂)‖ ^ 2 = 1 - w a := by
      have h1_self : ⟪u₁, u₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h1]; simp
      have h2_self : ⟪u₂, u₂⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h2]; simp
      have h21 : ⟪u₂, u₁⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
      have hc1 : ‖⟪u₁, e a⟫_ℂ‖ ^ 2 = ‖u₁ a‖ ^ 2 := by
        rw [← inner_conj_symm, Complex.norm_conj, inner_e_right]
      have hc2 : ‖⟪u₂, e a⟫_ℂ‖ ^ 2 = ‖u₂ a‖ ^ 2 := by
        rw [← inner_conj_symm, Complex.norm_conj, inner_e_right]
      have hre : (⟪e a - (⟪u₁, e a⟫_ℂ • u₁ + ⟪u₂, e a⟫_ℂ • u₂),
          e a - (⟪u₁, e a⟫_ℂ • u₁ + ⟪u₂, e a⟫_ℂ • u₂)⟫_ℂ).re = 1 - w a := by
        simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
          inner_smul_left, inner_smul_right, inner_e_self, h1_self, h2_self, horth, h21,
          mul_zero, add_zero, zero_add, mul_one]
        have hm1 : (starRingEnd ℂ) (⟪u₁, e a⟫_ℂ) * ⟪u₁, e a⟫_ℂ = ((‖u₁ a‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc1]
        have hm2 : (starRingEnd ℂ) (⟪u₂, e a⟫_ℂ) * ⟪u₂, e a⟫_ℂ = ((‖u₂ a‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc2]
        have hm1' : ⟪e a, u₁⟫_ℂ = (starRingEnd ℂ) ⟪u₁, e a⟫_ℂ := (inner_conj_symm _ _).symm
        have hm2' : ⟪e a, u₂⟫_ℂ = (starRingEnd ℂ) ⟪u₂, e a⟫_ℂ := (inner_conj_symm _ _).symm
        rw [hm1', hm2', sub_self, sub_self, mul_zero, mul_zero, add_zero, sub_zero, hm1, hm2]
        simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re, w]
      have hn : (⟪e a - (⟪u₁, e a⟫_ℂ • u₁ + ⟪u₂, e a⟫_ℂ • u₂),
          e a - (⟪u₁, e a⟫_ℂ • u₁ + ⟪u₂, e a⟫_ℂ • u₂)⟫_ℂ).re =
          ‖e a - (⟪u₁, e a⟫_ℂ • u₁ + ⟪u₂, e a⟫_ℂ • u₂)‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      linarith
    linarith
  have hw_sum : ∑ a ∈ Finset.range (2 * k + 1), w a ≤ 2 := by
    have hle1 : ∑ a ∈ Finset.range (2 * k + 1), ‖u₁ a‖ ^ 2 ≤ 1 := by
      have hs := lp_sq_hasSum u₁
      have hle := hs.summable.sum_le_tsum (Finset.range (2 * k + 1)) (fun _ _ => sq_nonneg _)
      rw [hs.tsum_eq, h1, one_pow] at hle; exact hle
    have hle2 : ∑ a ∈ Finset.range (2 * k + 1), ‖u₂ a‖ ^ 2 ≤ 1 := by
      have hs := lp_sq_hasSum u₂
      have hle := hs.summable.sum_le_tsum (Finset.range (2 * k + 1)) (fun _ _ => sq_nonneg _)
      rw [hs.tsum_eq, h2, one_pow] at hle; exact hle
    dsimp only [w]
    rw [Finset.sum_add_distrib]; linarith
  have hp_le (a : ℕ) (hne : a ≠ k) : p a ≤ b * r := by
    have hchoose_le : (2 * k).choose a ≤ (2 * k).choose (k - 1) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact choose_le_choose_half (by omega) (by omega)
      · by_cases hle2k : a ≤ 2 * k
        · rw [← Nat.choose_symm hle2k]
          exact choose_le_choose_half (by omega) (by omega)
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
    have hratio : ((2 * k).choose (k - 1) : ℝ) = ((2 * k).choose k : ℝ) * r := by
      have hsym : (2 * k).choose (k + 1) = (2 * k).choose (k - 1) := by
        rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k), show 2 * k - (k + 1) = k - 1 by omega]
      have h2 := choose_adj_mul hk
      rw [← hsym]; dsimp only [r]
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      rw [← mul_div_assoc, eq_div_iff hk1]
      exact_mod_cast h2
    dsimp only [p, b]
    calc
      ((2 * k).choose a : ℝ) / 2 ^ (2 * k)
        ≤ ((2 * k).choose (k - 1) : ℝ) / 2 ^ (2 * k) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hchoose_le) (by positivity)
      _ = ((2 * k).choose k : ℝ) / 2 ^ (2 * k) * r := by rw [hratio]; ring
  have hbr_le : b * r ≤ b := by
    have hr1 : r ≤ 1 := by dsimp only [r]; rw [div_le_one (by positivity)]; linarith
    exact mul_le_of_le_one_right (by dsimp [b]; positivity) hr1
  have hbound : ∑ a ∈ Finset.range (2 * k + 1), (p a * ‖u₁ a‖ ^ 2 + p a * ‖u₂ a‖ ^ 2) ≤
      (b - b * r) * w k + b * r * ∑ a ∈ Finset.range (2 * k + 1), w a := by
    have hsplit : ∑ a ∈ Finset.range (2 * k + 1), p a * w a =
        (b - b * r) * w k + b * r * ∑ a ∈ Finset.range (2 * k + 1), w a +
          ∑ a ∈ (Finset.range (2 * k + 1)).erase k, (p a - b * r) * w a := by
      have hkmem : k ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ (fun a => p a * w a) hkmem,
        ← Finset.add_sum_erase _ (fun a => w a) hkmem, mul_add (b * r), Finset.mul_sum]
      have hpk : p k = b := rfl
      rw [hpk]
      have htail : ∑ a ∈ (Finset.range (2 * k + 1)).erase k, p a * w a =
          ∑ a ∈ (Finset.range (2 * k + 1)).erase k, (b * r * w a + (p a - b * r) * w a) :=
        Finset.sum_congr rfl fun a _ => by ring
      rw [htail, Finset.sum_add_distrib]; ring
    have hnonpos : ∑ a ∈ (Finset.range (2 * k + 1)).erase k, (p a - b * r) * w a ≤ 0 :=
      Finset.sum_nonpos fun a ha =>
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hp_le a (Finset.ne_of_mem_erase ha)))
          (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hlhs : ∑ a ∈ Finset.range (2 * k + 1), (p a * ‖u₁ a‖ ^ 2 + p a * ‖u₂ a‖ ^ 2) =
        ∑ a ∈ Finset.range (2 * k + 1), p a * w a :=
      Finset.sum_congr rfl fun a _ => by dsimp only [w]; ring
    linarith
  have h1' : (b - b * r) * w k ≤ b - b * r :=
    mul_le_of_le_one_right (sub_nonneg.mpr hbr_le) (hw_le1 k)
  have h2' : b * r * ∑ a ∈ Finset.range (2 * k + 1), w a ≤ b * r * 2 :=
    mul_le_mul_of_nonneg_left hw_sum (by dsimp [b, r]; positivity)
  linarith

/-- Universal strict Ky Fan 2-sum excess for every positive even balanced Fock attenuator:
the fixed pure superposition `(3 |0⟩ + |2⟩) / √10` exceeds the vacuum Ky Fan 2-sum
`b (1 + r)` by at least `b / 40 > 0` for every `k ≥ 1`. -/
theorem balanced_even_obstruction_kyfan2_gt {k : ℕ} (hk : 1 ≤ k) :
    let b : ℝ := ((2 * k).choose k : ℝ) / 2 ^ (2 * k)
    let r : ℝ := (k : ℝ) / (k + 1 : ℝ)
    let Aout := attenuatorOperator (1 / 2) balanced (pointMassEnvironment (2 * k))
      (pureDensity obstructionInput obstructionInput_norm)
    b * (1 + r) + b / 40 ≤
      (⟪probeOne k, Aout (probeOne k)⟫_ℂ).re + (⟪probeTwo k, Aout (probeTwo k)⟫_ℂ).re := by
  dsimp only
  let b : ℝ := ((2 * k).choose k : ℝ) / 2 ^ (2 * k)
  let r : ℝ := (k : ℝ) / (k + 1 : ℝ)
  have hb_pos : 0 < b := by
    dsimp only [b]
    exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)
  have hr_ge : (1 / 2 : ℝ) ≤ r := by
    dsimp only [r]; rw [div_le_div_iff₀ two_pos (by positivity)]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hr_lt : r < 1 := by
    dsimp only [r]; rw [div_lt_one (by positivity)]; linarith
  have hchoose_sym : (2 * k).choose (k + 1) = (2 * k).choose (k - 1) := by
    rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k), show 2 * k - (k + 1) = k - 1 by omega]
  have hchoose_ratio : ((2 * k).choose (k - 1) : ℝ) / 2 ^ (2 * k) = b * r := by
    have h2 := choose_adj_mul hk
    rw [← hchoose_sym]; dsimp only [b, r]
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hk1]
    exact_mod_cast h2
  rw [attenuator_pureDensity_eq, inner_pureAttenuator_eq_tsum, inner_pureAttenuator_eq_tsum]
  let V := beamSplitter (1 / 2) balanced (tensor obstructionInput (e (2 * k)))
  have hsumm (v : Fock) : Summable (fun j : ℕ => ‖⟪v, V j⟫_ℂ‖ ^ 2) := by
    have hVsq : HasSum (fun j : ℕ => ‖V j‖ ^ 2) (‖V‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) V)
    refine (hVsq.summable.mul_left (‖v‖ ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) fun j => ?_
    have hcs := norm_inner_le_norm (𝕜 := ℂ) v (V j)
    calc
      ‖⟪v, V j⟫_ℂ‖ ^ 2 ≤ (‖v‖ * ‖V j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
      _ = ‖v‖ ^ 2 * ‖V j‖ ^ 2 := by ring
  have h1_lb : 9 / 10 * b ≤ ∑' j : ℕ, ‖⟪probeOne k, V j⟫_ℂ‖ ^ 2 := by
    have hsingle : ‖⟪probeOne k, V k⟫_ℂ‖ ^ 2 ≤ ∑' j : ℕ, ‖⟪probeOne k, V j⟫_ℂ‖ ^ 2 := by
      simpa only [Finset.sum_singleton] using
        (hsumm (probeOne k)).sum_le_tsum ({k} : Finset ℕ) (fun _ _ => sq_nonneg _)
    have hval : ‖⟪probeOne k, V k⟫_ℂ‖ ^ 2 = 9 / 10 * b := by
      unfold probeOne
      rw [inner_e_right]
      dsimp only [V]
      rw [occupation_coefficient_of_total (1 / 2) balanced (2 * k) k k (by omega) obstructionInput,
        show k + k - 2 * k = 0 by omega,
        show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
        balanced_zero_photon_amp (2 * k) k k (by omega)]
      have hpsi0 : obstructionInput 0 = ((3 / Real.sqrt 10 : ℝ) : ℂ) := by
        simp [obstructionInput]
      rw [hpsi0, norm_mul, mul_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow, abs_pow, abs_neg, abs_one]
      simp only [one_pow, one_mul]
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (Real.sqrt_nonneg _),
        div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
      norm_num [b]
    linarith
  have h2_lb : 9 / 10 * b * r + 3 / 10 * b * Real.sqrt (r / 2) + b / 40 ≤
      ∑' j : ℕ, ‖⟪probeTwo k, V j⟫_ℂ‖ ^ 2 := by
    have hpair : ‖⟪probeTwo k, V (k - 1)⟫_ℂ‖ ^ 2 + ‖⟪probeTwo k, V (k + 1)⟫_ℂ‖ ^ 2 ≤
        ∑' j : ℕ, ‖⟪probeTwo k, V j⟫_ℂ‖ ^ 2 := by
      have h := (hsumm (probeTwo k)).sum_le_tsum {k - 1, k + 1} (fun _ _ => sq_nonneg _)
      rw [Finset.sum_pair (by omega : k - 1 ≠ k + 1)] at h
      exact h
    have hpsi0 : obstructionInput 0 = ((3 / Real.sqrt 10 : ℝ) : ℂ) := by
      simp [obstructionInput]
    have hpsi2 : obstructionInput 2 = ((1 / Real.sqrt 10 : ℝ) : ℂ) := by
      simp [obstructionInput]
    have hkm1 : ‖⟪probeTwo k, V (k - 1)⟫_ℂ‖ ^ 2 = 9 / 20 * (b * r) := by
      unfold probeTwo
      rw [inner_smul_left, inner_sub_left, inner_e_right, inner_e_right]
      have hzero : V (k - 1) (k - 1) = 0 :=
        occupation_coefficient_below_environment (1 / 2) balanced (2 * k) (k - 1) (k - 1)
          (by omega) obstructionInput
      have hkp1 : V (k - 1) (k + 1) =
          ((3 / Real.sqrt 10 : ℝ) : ℂ) *
            (((-1 : ℝ) ^ (k + 1) * Real.sqrt (b * r) : ℝ) : ℂ) := by
        dsimp only [V]
        rw [occupation_coefficient_of_total (1 / 2) balanced (2 * k) (k - 1) (k + 1)
          (by omega) obstructionInput, show k + 1 + (k - 1) - 2 * k = 0 by omega, hpsi0,
          show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
          balanced_zero_photon_amp (2 * k) (k + 1) (k - 1) (by omega),
          hchoose_sym, hchoose_ratio]
      rw [hzero, hkp1, zero_sub, Complex.conj_ofReal, norm_mul, norm_neg, norm_mul,
        Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, div_pow, div_pow,
        Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by dsimp [b, r]; positivity)]
      ring
    have hkp1 : ‖⟪probeTwo k, V (k + 1)⟫_ℂ‖ ^ 2 =
        9 / 20 * (b * r) + 3 / 10 * b * Real.sqrt (r / 2) + b / 40 := by
      unfold probeTwo
      rw [inner_smul_left, inner_sub_left, inner_e_right, inner_e_right]
      have hleft : V (k + 1) (k - 1) =
          ((3 / Real.sqrt 10 : ℝ) : ℂ) *
            (((-1 : ℝ) ^ (k - 1) * Real.sqrt (b * r) : ℝ) : ℂ) := by
        dsimp only [V]
        rw [occupation_coefficient_of_total (1 / 2) balanced (2 * k) (k + 1) (k - 1)
          (by omega) obstructionInput, show k - 1 + (k + 1) - 2 * k = 0 by omega, hpsi0,
          show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
          balanced_zero_photon_amp (2 * k) (k - 1) (k + 1) (by omega), hchoose_ratio]
      have hright : V (k + 1) (k + 1) =
          ((1 / Real.sqrt 10 : ℝ) : ℂ) *
            (((-1 : ℝ) ^ k * Real.sqrt (b / 2) : ℝ) : ℂ) := by
        dsimp only [V]
        have hrad : ((2 * k).choose k : ℝ) / (2 * 2 ^ (2 * k)) = b / 2 := by
          dsimp only [b]; rw [div_div, mul_comm (2 ^ (2 * k)) 2]
        rw [occupation_coefficient_of_total (1 / 2) balanced (2 * k) (k + 1) (k + 1)
          (by omega) obstructionInput, show k + 1 + (k + 1) - 2 * k = 2 by omega, hpsi2,
          show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, balanced_two_center_amp hk, hrad]
      have hpow_m1 : (-1 : ℝ) ^ (k - 1) = -(-1 : ℝ) ^ k := by
        have h1 : (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) = (-1 : ℝ) ^ k := by
          rw [← pow_succ, show k - 1 + 1 = k by omega]
        linarith
      rw [hleft, hright, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hpow_m1]
      have hinner_sq :
          (1 / Real.sqrt 2 *
            (3 / Real.sqrt 10 * (-(-1 : ℝ) ^ k * Real.sqrt (b * r)) -
             1 / Real.sqrt 10 * ((-1 : ℝ) ^ k * Real.sqrt (b / 2)))) ^ 2 =
          (1 / 20) * (3 * Real.sqrt (b * r) + Real.sqrt (b / 2)) ^ 2 := by
        have hneg1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
        have hfac : 1 / Real.sqrt 2 *
            (3 / Real.sqrt 10 * (-(-1 : ℝ) ^ k * Real.sqrt (b * r)) -
             1 / Real.sqrt 10 * ((-1 : ℝ) ^ k * Real.sqrt (b / 2))) =
            -((-1 : ℝ) ^ k) * (1 / (Real.sqrt 2 * Real.sqrt 10)) *
              (3 * Real.sqrt (b * r) + Real.sqrt (b / 2)) := by ring
        rw [hfac, mul_pow, mul_pow, neg_sq, hneg1, one_mul, div_pow, one_pow, mul_pow, h2, h10]
        norm_num
      rw [hinner_sq]
      have hprod_sqrt : Real.sqrt (b * r) * Real.sqrt (b / 2) = b * Real.sqrt (r / 2) := by
        rw [← Real.sqrt_mul (by dsimp [b, r]; positivity),
          show b * r * (b / 2) = b ^ 2 * (r / 2) by ring,
          Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb_pos.le]
      have hsq1 : Real.sqrt (b * r) ^ 2 = b * r := Real.sq_sqrt (by dsimp [b, r]; positivity)
      have hsq2 : Real.sqrt (b / 2) ^ 2 = b / 2 := Real.sq_sqrt (by positivity)
      nlinarith [hprod_sqrt, hsq1, hsq2]
    linarith
  have hroot : 1 + r ≤ 3 * Real.sqrt (r / 2) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr_ge) (show 0 ≤ 2 - r by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hroot hb_pos.le]

/-- Universal strict separation: for every even occupation `2 k ≥ 2`, the fixed pure
superposition strictly beats the vacuum Ky Fan 2-sum over all orthonormal pairs. -/
theorem balanced_even_strict_kyfan2_separation {k : ℕ} (hk : 1 ≤ k)
    (u₁ u₂ : Fock) (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) (horth : ⟪u₁, u₂⟫_ℂ = 0) :
    let Avac := attenuatorOperator (1 / 2) balanced (pointMassEnvironment (2 * k)) (fockDensity 0)
    let Aout := attenuatorOperator (1 / 2) balanced (pointMassEnvironment (2 * k))
      (pureDensity obstructionInput obstructionInput_norm)
    (⟪u₁, Avac u₁⟫_ℂ).re + (⟪u₂, Avac u₂⟫_ℂ).re <
      (⟪probeOne k, Aout (probeOne k)⟫_ℂ).re + (⟪probeTwo k, Aout (probeTwo k)⟫_ℂ).re := by
  have hvac := balanced_even_vacuum_kyfan2_le hk u₁ u₂ h1 h2 horth
  have hout := balanced_even_obstruction_kyfan2_gt hk
  have hb_pos : 0 < ((2 * k).choose k : ℝ) / 2 ^ (2 * k) :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)
  linarith

example :
    let Avac := attenuatorOperator (1 / 2) balanced (pointMassEnvironment 2) (fockDensity 0)
    let Aout := attenuatorOperator (1 / 2) balanced (pointMassEnvironment 2)
      (pureDensity obstructionInput obstructionInput_norm)
    (⟪probeOne 1, Avac (probeOne 1)⟫_ℂ).re + (⟪probeTwo 1, Avac (probeTwo 1)⟫_ℂ).re <
      (⟪probeOne 1, Aout (probeOne 1)⟫_ℂ).re + (⟪probeTwo 1, Aout (probeTwo 1)⟫_ℂ).re := by
  have ho := probe_orthonormal (k := 1) le_rfl
  exact balanced_even_strict_kyfan2_separation (k := 1) le_rfl
    (probeOne 1) (probeTwo 1) ho.1 ho.2.1 ho.2.2

#print axioms balanced_even_vacuum_kyfan2_le
#print axioms balanced_even_obstruction_kyfan2_gt
#print axioms balanced_even_strict_kyfan2_separation

end D5.S3.Quantum.QuantumChannels.FockAttenuator.BalancedEvenMajorizationObstruction
