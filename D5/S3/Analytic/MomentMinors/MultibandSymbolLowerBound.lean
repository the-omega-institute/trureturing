/- GID: D5/S3/Analytic/MomentMinors/MultibandSymbolLowerBound
   generality: I
   mirror-B: D5/B/S3/Analytic/MomentMinors/MultibandSymbolLowerBound
   mirror-E: none(waiver:multiband-symbol-lower-bound)
   anchors: []
   utility: none
   digest: Finite probe positivity bounds the negative part of the multiband symbol. -/
import D5.S3.Analytic.MomentMinors.MultibandProbePositivity
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # A finite-probe lower bound for the multiband symbol -/

namespace D5.S3.Analytic.MomentMinors.MultibandSymbolLowerBound

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ComplexConjugate ComplexOrder RealInnerProductSpace

open D5.S3.Analytic.MomentMinors.MultibandProbePositivity
open D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity (normalization)

private theorem iterate_displacement_le {E : Type*} [NormedAddCommGroup E]
    (T : E → E) (hT : Isometry T) (v : E) (j : ℕ) :
    dist ((T^[j]) v) v ≤ j * dist (T v) v := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      dist ((T^[j + 1]) v) v = dist (T ((T^[j]) v)) v := by
        rw [Function.iterate_succ_apply']
      _ ≤ dist (T ((T^[j]) v)) (T v) + dist (T v) v := dist_triangle _ _ _
      _ = dist ((T^[j]) v) v + dist (T v) v := by rw [hT.dist_eq]
      _ ≤ (j + 1 : ℕ) * dist (T v) v := by
        push_cast
        rw [add_mul, one_mul]
        exact add_le_add ih le_rfl

-- For a unit vector, a squared displacement is twice its inner product deficit.
private theorem lag_deficit_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E ≃ₗᵢ[ℝ] E) (v : E) (hv : ‖v‖ = 1) (j : ℕ) :
    0 ≤ 1 - ⟪v, (T^[j]) v⟫ ∧
    1 - ⟪v, (T^[j]) v⟫ ≤ (j : ℝ)^2 * (1 - ⟪v, T v⟫) := by
  have hnorm₁ : ‖T v‖ = ‖v‖ := T.norm_map v
  have hnorm : ‖(T^[j]) v‖ = ‖v‖ := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', T.norm_map, ih]
  have hsq₁ : dist (T v) v ^ 2 = 2 * (1 - ⟪v, T v⟫) := by
    rw [dist_eq_norm, norm_sub_sq_real, hnorm₁, hv, real_inner_comm]
    ring
  have hsq : dist ((T^[j]) v) v ^ 2 = 2 * (1 - ⟪v, (T^[j]) v⟫) := by
    rw [dist_eq_norm, norm_sub_sq_real, hnorm, hv, real_inner_comm]
    ring
  have hpow := (sq_le_sq₀ dist_nonneg
    (mul_nonneg (Nat.cast_nonneg _) dist_nonneg)).mpr (iterate_displacement_le T T.isometry v j)
  rw [mul_pow, hsq, hsq₁] at hpow
  constructor
  · nlinarith [sq_nonneg (dist ((T^[j]) v) v)]
  · nlinarith only [hpow]



private theorem symbol_of_weighted_lags (q : ℕ) (a : ℤ → ℂ) (z : ℂ) (hz : ‖z‖ = 1)
    (w : ℕ → ℝ) (δ : ℝ)
    (hw : ∀ j ∈ Finset.Icc 1 q, 0 ≤ 1 - w j ∧ 1 - w j ≤ (j : ℝ) ^ 2 * δ)
    (hpsd : 0 ≤ (a 0).re + 2 * ∑ j ∈ Finset.Icc 1 q, w j * (a j * z ^ j).re) :
    -2 * δ * (∑ j ∈ Finset.Icc 1 q, (j : ℝ) ^ 2 * ‖a j‖) ≤
      (a 0).re + 2 * ∑ j ∈ Finset.Icc 1 q, (a j * z ^ j).re := by
  have hterm (j : ℕ) (hj : j ∈ Finset.Icc 1 q) :
      -(δ * ((j : ℝ) ^ 2 * ‖a j‖)) ≤ (1 - w j) * (a j * z ^ j).re := by
    have hn : ‖a j * z ^ j‖ = ‖a j‖ := by rw [norm_mul, norm_pow, hz, one_pow, mul_one]
    have hr : -‖a j‖ ≤ (a j * z ^ j).re := by
      rw [← hn]
      exact (abs_le.mp (Complex.abs_re_le_norm _)).1
    have hmul₁ := mul_le_mul_of_nonneg_left hr (hw j hj).1
    have hmul₂ := mul_le_mul_of_nonneg_right (hw j hj).2 (norm_nonneg (a j))
    nlinarith only [hmul₁, hmul₂]
  have hsum := Finset.sum_le_sum hterm
  simp_rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
  simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib] at hsum
  linarith only [hsum, hpsd]

private def rotate {m : ℕ} [NeZero m] (j : Fin m) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.addRight j).symm

private theorem rotate_apply {m : ℕ} [NeZero m] (j i : Fin m) (v : EuclideanSpace ℝ (Fin m)) :
    (rotate j v).ofLp i = v.ofLp (i + j) := by
  simp [rotate]

private theorem rotate_iterate_apply {m : ℕ} [NeZero m] (v : EuclideanSpace ℝ (Fin m))
    (j : ℕ) (i : Fin m) :
    (((rotate (1 : Fin m))^[j]) v).ofLp i = v.ofLp (i + Fin.ofNat m j) := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', rotate_apply, ih, add_assoc]
    have hj : (1 : Fin m) + Fin.ofNat m j = Fin.ofNat m (j + 1) := by
      change Fin.ofNat m 1 + Fin.ofNat m j = Fin.ofNat m (j + 1)
      rw [Fin.ofNat_add]
      apply Fin.ext
      simp [Fin.ofNat, Nat.add_comm]
    rw [hj]

private def pad {n m : ℕ} (v : Fin n → ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m => if hi : i.val < n then v ⟨i.val, hi⟩ else 0)

private theorem padded_norm_sq {n : ℕ} (v : Fin n → ℝ) :
    ‖(pad v : EuclideanSpace ℝ (Fin (n + n)))‖ ^ 2 = ∑ i : Fin n, v i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp_rw [Real.norm_eq_abs, sq_abs]
  rw [Fin.sum_univ_add]
  have hleft (i : Fin n) : (pad v : EuclideanSpace ℝ (Fin (n + n))).ofLp (i.castAdd n) = v i := by
    simp [pad, i.isLt]
  have hright (i : Fin n) : (pad v : EuclideanSpace ℝ (Fin (n + n))).ofLp (i.natAdd n) = 0 := by
    simp [pad]
  simp only [hleft, hright, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, add_zero]

-- In the first half of the padded cycle, a shift shorter than n never wraps.
private theorem padded_lag {n : ℕ} [NeZero (n + n)]
    (v : Fin n → ℝ) (j : ℕ) (hj : j < n) :
    ⟪(pad v : EuclideanSpace ℝ (Fin (n + n))),
      ((rotate (1 : Fin (n + n)))^[j]) (pad v)⟫ =
      ∑ i : Fin n, v i * if hij : i.val + j < n then v ⟨i.val + j, hij⟩ else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, star_trivial, rotate_iterate_apply]
  rw [Fin.sum_univ_add]
  have hzero (i : Fin n) : (pad v : EuclideanSpace ℝ (Fin (n + n))).ofLp (i.natAdd n) = 0 := by
    simp [pad]
  simp only [hzero, mul_zero, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have hval : ((i.castAdd n) + Fin.ofNat (n + n) j).val = i.val + j := by
    change (i.val + j % (n + n)) % (n + n) = i.val + j
    rw [Nat.mod_eq_of_lt (by omega : j < n + n), Nat.mod_eq_of_lt (by omega)]
  simp only [pad, WithLp.ofLp_toLp, hval, Fin.val_castAdd, dite_eq_left i.isLt, mul_comm]

private def sineWave (n : ℕ) (i : Fin n) : ℝ :=
  Real.sin ((i.val + 1) * (Real.pi / (n + 1 : ℝ)))

private theorem backward_rotate {n : ℕ} [NeZero (n + n)] (v : Fin n → ℝ) (i : Fin n) :
    ((rotate (1 : Fin (n + n))).symm (pad v)).ofLp (i.castAdd n) =
      if _hi : 0 < i.val then
        v ⟨i.val - 1, (Nat.sub_le ..).trans_lt i.isLt⟩ else 0 := by
  have heq : (rotate (1 : Fin (n + n))).symm = rotate (-1) := by
    simp [rotate, Equiv.addRight_symm]
  rw [heq, rotate_apply]
  have hiN : i.val < n := i.isLt
  have hn : 0 < n := by omega
  by_cases hi : 0 < i.val
  · have hne : i.castAdd n ≠ 0 := by
      intro he
      have := congrArg Fin.val he
      change i.val = 0 at this
      omega
    have hm : ((i.castAdd n) + (-1 : Fin (n + n))).val = i.val - 1 := by
      rw [← sub_eq_add_neg, Fin.val_sub_one_of_ne_zero hne]
      rfl
    simp only [pad, WithLp.ofLp_toLp, hm, dite_eq_left hi,
      dite_eq_left ((Nat.sub_le ..).trans_lt i.isLt)]
  · have hz : i.castAdd n = 0 := Fin.ext (by change i.val = 0; omega)
    have hm : ((i.castAdd n) + (-1 : Fin (n + n))).val = n + n - 1 := by
      have ht : ((1 : Fin (n + n))).val = 1 := by
        change 1 % (n + n) = 1
        exact Nat.mod_eq_of_lt (by omega)
      rw [hz, zero_add, Fin.val_neg', ht, Nat.mod_eq_of_lt (by omega)]
    simp only [pad, WithLp.ofLp_toLp, hm, dite_eq_right hi,
      dite_eq_right (show ¬ n + n - 1 < n by omega)]

private theorem forward_rotate {n : ℕ} [NeZero (n + n)] (v : Fin n → ℝ) (i : Fin n) :
    (rotate (1 : Fin (n + n)) (pad v)).ofLp (i.castAdd n) =
      if hi : i.val + 1 < n then v ⟨i.val + 1, hi⟩ else 0 := by
  have hiN := i.isLt
  have hval : ((i.castAdd n) + (1 : Fin (n + n))).val = i.val + 1 := by
    change (i.val + 1 % (n + n)) % (n + n) = i.val + 1
    rw [Nat.mod_eq_of_lt (by omega : 1 < n + n), Nat.mod_eq_of_lt (by omega)]
  rw [rotate_apply]
  simp only [pad, WithLp.ofLp_toLp, hval]

private theorem sine_first_lag (n : ℕ) [NeZero (n + n)] :
    ⟪(pad (sineWave n) : EuclideanSpace ℝ (Fin (n + n))), rotate 1 (pad (sineWave n))⟫ =
      Real.cos (Real.pi / (n + 1 : ℝ)) * ∑ i : Fin n, sineWave n i ^ 2 := by
  let T := rotate (1 : Fin (n + n))
  let w : EuclideanSpace ℝ (Fin (n + n)) := pad (sineWave n)
  have hrev : ⟪w, T.symm w⟫ = ⟪w, T w⟫ := by
    rw [← T.inner_map_map w (T.symm w), T.apply_symm_apply, real_inner_comm]
  have hsum : ⟪w, T w⟫ + ⟪w, T.symm w⟫ =
      (2 * Real.cos (Real.pi / (n + 1 : ℝ))) * ∑ i : Fin n, (sineWave n i) ^ 2 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial]
    rw [← Finset.sum_add_distrib, Fin.sum_univ_add]
    have hzero (i : Fin n) : w.ofLp (i.natAdd n) = 0 := by simp [w, pad]
    simp only [hzero, mul_zero, add_zero, Finset.sum_const_zero]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    have hw : w.ofLp (i.castAdd n) = sineWave n i := by simp [w, pad, i.isLt]
    simp only [hw]
    change (rotate (1 : Fin (n + n)) (pad (sineWave n))).ofLp (i.castAdd n) * _ +
      ((rotate (1 : Fin (n + n))).symm (pad (sineWave n))).ofLp (i.castAdd n) * _ = _
    rw [forward_rotate, backward_rotate]
    have h := D5.S3.QuantumBounds.ReferenceFrameTax.sine_reference_eigenvector n i
    dsimp [sineWave] at h ⊢
    linear_combination (2 * Real.sin ((i.val + 1) * (Real.pi / (n + 1 : ℝ)))) * h
  change ⟪w, T w⟫ = _
  rw [hrev] at hsum
  linarith only [hsum]

private def lag {n : ℕ} (v : Fin n → ℝ) (j : ℕ) : ℝ :=
  ∑ i : Fin n, v i * if h : i.val + j < n then v ⟨i.val + j, h⟩ else 0

private theorem exists_sine_lag_bounds (n : ℕ) (hn : 0 < n) :
    ∃ v : Fin n → ℝ, (∑ i, v i ^ 2) = 1 ∧
      ∀ j < n, 0 ≤ 1 - lag v j ∧
        1 - lag v j ≤ (j : ℝ) ^ 2 * (1 - Real.cos (Real.pi / (n + 1 : ℝ))) := by
  have : NeZero (n + n) := ⟨by omega⟩
  let M : ℝ := ∑ i : Fin n, sineWave n i ^ 2
  have hM : 0 < M := by
    unfold M
    refine Finset.sum_pos' (fun i _ => sq_nonneg _) ?_
    let i0 : Fin n := ⟨0, hn⟩
    have hθpos : 0 < Real.pi / (n + 1 : ℝ) := by positivity
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hθpi : Real.pi / (n + 1 : ℝ) < Real.pi :=
      div_lt_self Real.pi_pos (by linarith)
    exact ⟨i0, Finset.mem_univ _, by
      simpa [sineWave, i0] using sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθpos hθpi)⟩
  let r : ℝ := (Real.sqrt M)⁻¹
  let c : Fin n → ℝ := fun i => r * sineWave n i
  let w : EuclideanSpace ℝ (Fin (n + n)) := pad c
  let w0 : EuclideanSpace ℝ (Fin (n + n)) := pad (sineWave n)
  let T := rotate (1 : Fin (n + n))
  have hw : w = r • w0 := by
    ext i
    by_cases hi : i.val < n <;> simp [w, w0, pad, hi, c]
  have hscale : r ^ 2 * M = 1 := by
    dsimp only [r]
    rw [inv_pow, Real.sq_sqrt hM.le, inv_mul_cancel₀ hM.ne']
  have hmass : ‖w‖ ^ 2 = 1 := by
    rw [hw, norm_smul, mul_pow, padded_norm_sq]
    simpa [Real.norm_eq_abs, sq_abs, M, w0] using hscale
  have hunit : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
  have hfirst : ⟪w, T w⟫ = Real.cos (Real.pi / (n + 1 : ℝ)) := by
    have h : ⟪w0, T w0⟫ = Real.cos (Real.pi / (n + 1 : ℝ)) * M := sine_first_lag n
    rw [hw, T.map_smul, real_inner_smul_left, real_inner_smul_right, h]
    linear_combination Real.cos (Real.pi / (n + 1 : ℝ)) * hscale
  refine ⟨c, ?_, fun j hj => ?_⟩
  · exact (padded_norm_sq c).symm.trans hmass
  · have h := lag_deficit_le T w hunit j
    rw [hfirst] at h
    simpa only [w, T, padded_lag c j hj, lag] using h


-- Symmetry pairs the two strict triangles of the real quadratic form.
private theorem sum_symm_diagonal_upper {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hs : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) + 2 * ∑ i, ∑ j, if i < j then f i j else 0 := by
  have hpart (i j : Fin n) : f i j =
      (if j = i then f i j else 0) + (if i < j then f i j else 0) +
        (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne', h.not_gt]
    · simp
    · simp [h, h.ne, h.not_gt]
  have hsum : (∑ i : Fin n, ∑ j : Fin n, f i j) =
      ∑ i : Fin n, ∑ j : Fin n,
        ((if j = i then f i j else 0) + (if i < j then f i j else 0) +
          (if j < i then f i j else 0)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpart i j
  rw [hsum]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [hs j i]
  rw [hswap]
  ring

private theorem phase_pow_cancel (z : ℂ) (hz : ‖z‖ = 1) (i j : ℕ) (hij : i ≤ j) :
    conj (z ^ i) * z ^ j = z ^ (j - i) := by
  have hzz : conj z * z = 1 := by rw [Complex.conj_mul', hz]; norm_num
  have hpow : z ^ j = z ^ i * z ^ (j - i) := by rw [← pow_add, Nat.add_sub_of_le hij]
  rw [hpow, ← mul_assoc, map_pow, ← mul_pow, hzz, one_pow, one_mul]

private def phasedEntry {n : ℕ} (a : ℤ → ℂ) (z : ℂ) (v : Fin n → ℝ)
    (i j : Fin n) : ℂ := conj ((v i : ℂ) * z ^ i.val) * a ((j.val : ℤ) - i.val) *
      ((v j : ℂ) * z ^ j.val)

private theorem phasedEntry_symm_re {n : ℕ} (a : ℤ → ℂ)
    (hconj : ∀ d, a (-d) = conj (a d)) (z : ℂ) (v : Fin n → ℝ) (i j : Fin n) :
    (phasedEntry a z v i j).re = (phasedEntry a z v j i).re := by
  have heq : conj (phasedEntry a z v i j) = phasedEntry a z v j i := by
    unfold phasedEntry
    simp only [map_mul, Complex.conj_conj]
    rw [← hconj, neg_sub]
    ring
  rw [← heq, Complex.conj_re]

private theorem phasedEntry_upper_re {n : ℕ} (a : ℤ → ℂ) (z : ℂ) (hz : ‖z‖ = 1)
    (v : Fin n → ℝ) (i j : Fin n) (hij : i.val ≤ j.val) :
    (phasedEntry a z v i j).re =
      v i * v j * (a (Int.ofNat (j.val - i.val)) * z ^ (j.val - i.val)).re := by
  have hCast : Int.ofNat (j.val - i.val) = (j.val : ℤ) - i.val := Int.ofNat_sub hij
  rw [hCast]
  unfold phasedEntry
  simp only [map_mul, Complex.conj_ofReal]
  have heq : (v i : ℂ) * conj (z ^ i.val) * a ((j.val : ℤ) - i.val) *
      ((v j : ℂ) * z ^ j.val) =
      (v i : ℂ) * (v j : ℂ) * (a ((j.val : ℤ) - i.val) * z ^ (j.val - i.val)) := by
    rw [← phase_pow_cancel z hz i.val j.val hij]
    ring
  rw [heq, ← Complex.ofReal_mul, Complex.mul_re]
  simp

private theorem upper_row_reindex {n : ℕ} (q : ℕ) (a : ℤ → ℂ)
    (ha : ∀ d, (q : ℤ) < |d| → a d = 0) (z : ℂ) (hz : ‖z‖ = 1)
    (v : Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n, if i < j then (phasedEntry a z v i j).re else 0) =
      ∑ d ∈ Finset.Icc 1 q,
        (v i * if h : i.val + d < n then v ⟨i.val + d, h⟩ else 0) * (a d * z ^ d).re := by
  let s := Finset.univ.filter (fun j : Fin n => i < j ∧ j.val - i.val ≤ q)
  let t := (Finset.Icc 1 q).filter (fun d => i.val + d < n)
  have hs : (∑ j : Fin n, if i < j then (phasedEntry a z v i j).re else 0) =
      ∑ j ∈ s, (phasedEntry a z v i j).re := by
    rw [show s = Finset.univ.filter (fun j : Fin n => i < j ∧ j.val - i.val ≤ q) from rfl,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _hj
    by_cases hlt : i < j
    · by_cases hgap : j.val - i.val ≤ q
      · simp [hlt, hgap]
      · have hlt' : i.val ≤ j.val := hlt.le
        have hd : (q : ℤ) < |(j.val : ℤ) - i.val| := by
          rw [← Int.ofNat_sub hlt', abs_of_nonneg (by positivity)]
          exact_mod_cast Nat.lt_of_not_le hgap
        simp [hlt, hgap, phasedEntry, ha _ hd]
    · simp [hlt]
  have ht : (∑ d ∈ t,
      v i * (if h : i.val + d < n then v ⟨i.val + d, h⟩ else 0) * (a d * z ^ d).re) =
      ∑ d ∈ Finset.Icc 1 q,
        (v i * if h : i.val + d < n then v ⟨i.val + d, h⟩ else 0) * (a d * z ^ d).re := by
    rw [show t = (Finset.Icc 1 q).filter (fun d => i.val + d < n) from rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _hd
    by_cases h : i.val + d < n <;> simp [h]
  rw [hs, ← ht]
  have hs' {j : Fin n} (hj : j ∈ s) : i.val < j.val ∧ j.val - i.val ≤ q := by
    exact (Finset.mem_filter.mp hj).2
  have ht' {d : ℕ} (hd : d ∈ t) : (1 ≤ d ∧ d ≤ q) ∧ i.val + d < n := by
    exact ⟨Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2⟩
  refine Finset.sum_bij (fun j _ => j.val - i.val) (fun j hj => ?_)
    (fun j₁ hj₁ j₂ hj₂ he => ?_) (fun d hd => ?_) (fun j hj => ?_)
  · obtain ⟨hlt, hgap⟩ := hs' hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hgap⟩, by omega⟩
  · have hlt₁ := (hs' hj₁).1
    have hlt₂ := (hs' hj₂).1
    apply Fin.ext
    omega
  · obtain ⟨⟨hd₁, hd₂⟩, hd₃⟩ := ht' hd
    let j : Fin n := ⟨i.val + d, hd₃⟩
    have hlt : i < j := show i.val < i.val + d by omega
    have he : j.val - i.val = d := by simp [j]
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by omega⟩, he⟩
  · have hlt := (hs' hj).1
    have he : i.val + (j.val - i.val) = j.val := by omega
    have hvalid : i.val + (j.val - i.val) < n := by simpa only [he] using j.isLt
    have hFin : (⟨i.val + (j.val - i.val), hvalid⟩ : Fin n) = j := Fin.ext he
    rw [phasedEntry_upper_re a z hz v i j hlt.le, dite_eq_left hvalid, hFin]
    rfl

private theorem weighted_lags_nonneg {n : ℕ} (q : ℕ) (a : ℤ → ℂ)
    (ha : ∀ d, (q : ℤ) < |d| → a d = 0) (hc : ∀ d, a (-d) = conj (a d))
    (z : ℂ) (hz : ‖z‖ = 1) (v : Fin n → ℝ) (hv : (∑ i, v i ^ 2) = 1)
    (hPSD : (sectionMatrix a (fun i : Fin n => (i.val : ℤ))).PosSemidef) :
    0 ≤ (a 0).re + 2 * ∑ j ∈ Finset.Icc 1 q, lag v j * (a j * z ^ j).re := by
  let c (i : Fin n) : ℂ := (v i : ℂ) * z ^ i.val
  have hraw := (Complex.nonneg_iff.mp (hPSD.dotProduct_mulVec_nonneg c)).1
  have hsum : 0 ≤ ∑ i, ∑ j, (phasedEntry a z v i j).re := by
    simpa [dotProduct, mulVec, Pi.star_apply, sectionMatrix, Finset.mul_sum, mul_assoc,
      c, phasedEntry, Complex.re_sum] using hraw
  rw [sum_symm_diagonal_upper _ (phasedEntry_symm_re a hc z v)] at hsum
  have hdiag : (∑ i, (phasedEntry a z v i i).re) = (a 0).re := by
    have heq (i : Fin n) : (phasedEntry a z v i i).re = v i ^ 2 * (a 0).re := by
      simpa [pow_two] using phasedEntry_upper_re a z hz v i i le_rfl
    simp_rw [heq, ← Finset.sum_mul, hv, one_mul]
  rw [hdiag] at hsum
  simp_rw [upper_row_reindex q a ha z hz v] at hsum
  rw [Finset.sum_comm] at hsum
  simpa only [← Finset.sum_mul, lag] using hsum

/-- Uniformly in phase, the full band symbol can fall below zero by at most the
sine-window deficit weighted by the squared band offsets. -/
theorem symbol_lower_of_all_probes {n q : ℕ} (hnq : q < n) {u : ℝ → ℂ}
    (hu : MemLp u 2 volume) (hU : 0 < normalization u)
    {L w b : ℝ} (hL : 0 < L) (hw : w < L)
    (hsupp : ∀ᵐ x : ℝ, x ∉ Set.Icc b (b + w) → u x = 0)
    (a : ℤ → ℂ) (ha : ∀ d, (q : ℤ) < |d| → a d = 0)
    (hc : ∀ d, a (-d) = conj (a d))
    (hPSD : ∀ t : Fin n → ℝ, (gram u L q a t).PosSemidef) (z : ℂ) (hz : ‖z‖ = 1) :
    -2 * (1 - Real.cos (Real.pi / (n + 1 : ℝ))) *
        (∑ j ∈ Finset.Icc 1 q, (j : ℝ) ^ 2 * ‖a j‖) ≤
      (a 0).re + 2 * ∑ j ∈ Finset.Icc 1 q, (a j * z ^ j).re := by
  have hn : 0 < n := by omega
  let p (i : Fin n) : ℤ := i.val
  have hmono : StrictMono p := by
    intro i j hij
    change (i.val : ℤ) < (j.val : ℤ)
    exact_mod_cast (show i.val < j.val from hij)
  have hgap (i j : Fin n) (hij : j.val = i.val + 1) : p j - p i ≤ (q : ℤ) + 1 := by
    dsimp [p]
    omega
  have hlattice : (sectionMatrix a p).PosSemidef :=
    (all_probes_posSemidef_iff_bounded_patterns hn hu hU hL hw hsupp q a ha hc).mp hPSD
      p rfl hmono hgap
  obtain ⟨v, hv, hlags⟩ := exists_sine_lag_bounds n hn
  apply symbol_of_weighted_lags q a z hz (lag v)
  · intro j hj
    exact hlags j ((Finset.mem_Icc.mp hj).2.trans_lt hnq)
  · exact weighted_lags_nonneg q a ha hc z hz v hv hlattice

end

end D5.S3.Analytic.MomentMinors.MultibandSymbolLowerBound
