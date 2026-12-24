/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/NormalizedSpectra
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/NormalizedSpectra
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Spectral normalization for adjacency and Laplacian traces. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral.TopEigenvalue

/-! Spectral normalization for adjacency and Laplacian traces. -/

open Matrix Finset
namespace Jadav42427
noncomputable section

variable {n : ℕ}

def scale (p : ℝ) (n : ℕ) : ℝ := Real.sqrt (p * (1 - p)) * Real.sqrt n

theorem scale_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1) {n : ℕ} (hn : n ≠ 0) :
    0 < scale p n := by
  unfold scale
  exact mul_pos (Real.sqrt_pos.2 (mul_pos hp (sub_pos.2 hp')))
    (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)))

theorem scale_sq {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) :
    scale p n ^ 2 = p * (1 - p) * n := by
  rw [scale, mul_pow, Real.sq_sqrt (mul_nonneg hp (sub_nonneg.2 hp')),
    Real.sq_sqrt (Nat.cast_nonneg n)]

def scaledMoment (M : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) (k : ℕ) : ℝ :=
  ((((s⁻¹ : ℝ) : ℂ) • M) ^ k).trace.re / n

theorem scaledMoment_eq (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian)
    (s : ℝ) (hs : 0 ≤ s) (k : ℕ) :
    scaledMoment M s k = moment (fun i => sortedEig hM i / s) k / n := by
  let h := isHermitian_real_smul hM s⁻¹
  unfold scaledMoment
  change RCLike.re ((((s⁻¹ : ℝ) : ℂ) • M) ^ k).trace / (n : ℝ) = _
  rw [trace_pow_eq_sortedMoment h]
  congr 1
  unfold moment
  apply Finset.sum_congr rfl
  intro i _
  rw [matrix_affine_eigenvalues hM h s⁻¹ 0 (inv_nonneg.mpr hs) (by simp),
    add_zero]
  simp only [div_eq_inv_mul]

theorem scaledMoment_fourth_raw (M : Matrix (Fin n) (Fin n) ℂ)
    (s : ℝ) (hs : s ≠ 0) (hn : n ≠ 0) :
    (M^4).trace.re = s^4 * (n : ℝ) * scaledMoment M s 4 := by
  unfold scaledMoment
  rw [smul_pow, trace_smul]
  have h (x : ℝ) (z : ℂ) : (((x : ℂ)^4) • z).re = x^4 * z.re := by
    simp [smul_eq_mul, Complex.mul_re, ← Complex.ofReal_pow]
  rw [h]
  field_simp [hs, Nat.cast_ne_zero.mpr hn]

def tAdj (G : SimpleGraph (Fin n)) (p : ℝ) (k : ℕ) : ℝ :=
  scaledMoment (centeredAdj G p) (scale p n) k

def tLap (G : SimpleGraph (Fin n)) (p : ℝ) (k : ℕ) : ℝ :=
  scaledMoment (centeredLap G p) (scale p n) k

theorem lap_shift_eq (G : SimpleGraph (Fin n)) (p : ℝ) (hn : n ≠ 0)
    (hs : scale p n ≠ 0) :
    (avgDegree G - (n : ℝ) * p) / scale p n = tLap G p 1 - p / scale p n := by
  rw [tLap, scaledMoment, pow_one, trace_smul]
  have h (x : ℝ) (z : ℂ) : ((x : ℂ) • z).re = x * z.re := by
    simp [smul_eq_mul, Complex.mul_re]
  rw [h, trace_centeredLap, avgDegree_eq_trace]
  field_simp [hs, Nat.cast_ne_zero.mpr hn]
  ring

def spectralPositive (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian) (s : ℝ) : ℝ :=
  energy (fun i => sortedEig hM i / s) / n

def spectralNegative (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian) (s : ℝ) : ℝ :=
  energy (fun i => -(sortedEig hM i / s)) / n

theorem certificate_normalized (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian)
    {s : ℝ} (hs : 0 ≤ s) (hn : n ≠ 0) :
    let m := scaledMoment M s
    |2 * spectralPositive M hM s - (m 2 + (3/5)*m 1 + (3/10)*m 3)| ≤
        1/10 + m 2/8 + m 4/40 ∧
    |2 * spectralNegative M hM s - (m 2 - (3/5)*m 1 - (3/10)*m 3)| ≤
        1/10 + m 2/8 + m 4/40 := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  obtain ⟨hp, hm⟩ := twice_energy_bounds (fun i => sortedEig hM i / s)
  simp only [Fintype.card_fin] at hp hm
  unfold spectralPositive spectralNegative
  simp only [scaledMoment_eq M hM s hs]
  have hdiv (x y : ℝ) (h : |x| ≤ y) : |x / (n : ℝ)| ≤ y / n := by
    rw [abs_div, abs_of_nonneg hN.le]
    exact div_le_div_of_nonneg_right h hN.le
  constructor
  · convert hdiv _ _ hp using 1 <;> congr 1 <;> field_simp [hN.ne']
  · convert hdiv _ _ hm using 1 <;> congr 1 <;> field_simp [hN.ne']

theorem spectralNegative_le_second (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian)
    {s : ℝ} (hs : 0 ≤ s) :
    spectralNegative M hM s ≤ scaledMoment M s 2 := by
  rw [scaledMoment_eq M hM s hs, spectralNegative]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  convert energy_le_second_moment (fun i => -(sortedEig hM i / s)) using 1
  simp only [moment, neg_sq]

theorem normalized_shift_and_endpoint {n : ℕ} (x : Fin (n + 1) → ℝ) (a : ℝ)
    (i : Fin (n + 1)) :
    |energy (fun j => x j + a) / ((n+1 : ℕ) : ℝ) -
      energy x / ((n+1 : ℕ) : ℝ)| ≤
        2 * |a| * Real.sqrt (moment x 2 / ((n+1 : ℕ) : ℝ)) + a^2 ∧
    posSq (x i + a) / ((n+1 : ℕ) : ℝ) ≤
      2 * Real.sqrt ((moment x 4 / ((n+1 : ℕ) : ℝ)) / ((n+1 : ℕ) : ℝ)) + 2 * a^2 := by
  let N := ((n+1 : ℕ) : ℝ)
  have hN : 0 < N := by positivity
  constructor
  · simpa only [Fintype.card_fin] using normalized_energy_shift x a
  · have h4 : x i ^ 4 ≤ moment x 4 :=
      Finset.single_le_sum (fun j _ => by positivity : ∀ j ∈ Finset.univ, 0 ≤ x j ^ 4)
        (Finset.mem_univ i)
    have hS : (x i)^2 / N ≤ Real.sqrt ((moment x 4 / N) / N) := by
      apply Real.le_sqrt_of_sq_le
      have : ((x i)^2 / N)^2 = (x i)^4 / N / N := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h4 hN.le) hN.le
    have hOne : (1 : ℝ) ≤ N :=
      Nat.one_le_cast.mpr (Nat.succ_le_succ (Nat.zero_le n))
    have ha : a^2 / N ≤ a^2 := div_le_self (sq_nonneg _) hOne
    have hlin : posSq (x i + a) / N ≤ (2 * (x i)^2 + 2 * a^2) / N :=
      div_le_div_of_nonneg_right ((posSq_le_sq _).trans (by nlinarith [sq_nonneg (x i-a)])) hN.le
    rw [add_div, mul_div_assoc, mul_div_assoc] at hlin
    linarith

theorem energy_scale {n : ℕ} (x : Fin n → ℝ) (s : ℝ) (hs : 0 ≤ s) :
    energy (fun i => s * x i) = s^2 * energy x := by
  simp only [energy, posSq_mul_nonneg _ _ hs, Finset.mul_sum]

end
end Jadav42427
