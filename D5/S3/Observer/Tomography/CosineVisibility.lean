/- GID: D5/S3/Observer/Tomography/CosineVisibility
   generality: G
   mirror-B: D5/B/S3/Observer/Tomography/CosineVisibility
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Recover a signed cosine visibility by its median and prove the sharp deterministic noise and gain limits. -/

import D5.S3.Observer.Tomography.HermitianMedianPerturbation
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Signed visibility from finite cosine readings
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Finset Matrix D5.S3.Observer.Tomography.HermitianMedianPerturbation

namespace D5.S3.Observer.Tomography.CosineVisibility

private def phaseFeature {m : ℕ} (θ : Fin m → ℝ) (j : ℕ) : Fin m ⊕ Fin m → ℝ
  | .inl i => Real.cos ((j : ℝ) * θ i)
  | .inr i => Real.sin ((j : ℝ) * θ i)

private def phaseWeight {m : ℕ} (w : Fin m → ℝ) : Fin m ⊕ Fin m → ℝ := Sum.elim w w

private def cosineGram {m N : ℕ} (θ w : Fin m → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => ↑(∑ k, w k * Real.cos (((i.val : ℝ) - j.val) * θ k))

private theorem gram_factorization {m N : ℕ} (θ w : Fin m → ℝ) (u : ℝ) :
    (u : ℂ) • (cosineGram θ w : Matrix (Fin N) (Fin N) ℂ) =
      (of fun i k => ↑(u * phaseWeight w k * phaseFeature θ i.val k) :
        Matrix (Fin N) (Fin m ⊕ Fin m) ℂ) *
      (of fun k j => ↑(phaseFeature θ j.val k) :
        Matrix (Fin m ⊕ Fin m) (Fin N) ℂ) := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, cosineGram, Matrix.mul_apply, Matrix.of_apply,
    Fintype.sum_sum_type, phaseWeight, phaseFeature, Sum.elim_inl, Sum.elim_inr,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_inj]
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [sub_mul, Real.cos_sub]
  ring

private theorem gram_rank {m N : ℕ} (θ w : Fin m → ℝ) (u : ℝ) :
    ((u : ℂ) • (cosineGram θ w : Matrix (Fin N) (Fin N) ℂ)).rank ≤ 2 * m := by
  rw [gram_factorization]
  exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)).trans
    (by rw [Fintype.card_sum, Fintype.card_fin, two_mul])

private def gainDistance (i j : ℕ) : ℕ := max i j - min i j

def readingMatrix {N : ℕ} (y : ℕ → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => if i = j then 0 else (y (gainDistance i.val j.val) : ℂ)

private theorem readingMatrix_hermitian {N : ℕ} (y : ℕ → ℝ) :
    (readingMatrix y : Matrix (Fin N) (Fin N) ℂ).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  by_cases h : i = j
  · subst j
    simp [readingMatrix]
  · simp [readingMatrix, h, Ne.symm h, gainDistance, max_comm, min_comm]

private theorem cos_real_sub_eq_cos_dist (i j : ℕ) (θ : ℝ) :
    Real.cos (((i : ℝ) - j) * θ) = Real.cos ((gainDistance i j : ℝ) * θ) := by
  rcases le_total j i with h | h
  · rw [gainDistance, max_eq_left h, min_eq_right h, Nat.cast_sub h]
  · rw [gainDistance, max_eq_right h, min_eq_left h, Nat.cast_sub h]
    rw [show ((i : ℝ) - (j : ℝ)) * θ = -(((j : ℝ) - (i : ℝ)) * θ) by ring, Real.cos_neg]

def cosineReading {m : ℕ} (θ w : Fin m → ℝ) (u : ℝ) (k : ℕ) : ℝ :=
  u * ∑ l, w l * Real.cos ((k : ℝ) * θ l)

private theorem readingMatrix_shift_eq_gram {m N : ℕ} (θ w : Fin m → ℝ)
    (normalized : ∑ l, w l = 1) (u : ℝ) :
    (readingMatrix (cosineReading θ w u) : Matrix (Fin N) (Fin N) ℂ) -
      algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) ((-u : ℝ) : ℂ) =
      (u : ℂ) • cosineGram θ w := by
  ext i j
  simp only [Matrix.sub_apply, algebraMap_eq_diagonal, Matrix.diagonal_apply,
    Matrix.smul_apply, smul_eq_mul, readingMatrix, cosineGram, cosineReading]
  by_cases h : i = j
  · subst j
    simp [normalized]
  · simp [h, cos_real_sub_eq_cos_dist, Complex.ofReal_mul]

/-- The signed visibility is the negative middle eigenvalue of the noiseless
zero-diagonal reading matrix for m cosine phases. -/
theorem recover_visibility_as_negative_median {m : ℕ} (θ w : Fin m → ℝ)
    (normalized : ∑ l, w l = 1) (u : ℝ) :
    -(readingMatrix_hermitian (N := 2 * (2*m) + 1) (cosineReading θ w u)).eigenvalues₀
      ⟨2*m, by rw [Fintype.card_fin]; omega⟩ = u := by
  have rank : ((readingMatrix (cosineReading θ w u) :
      Matrix (Fin (2 * (2*m) + 1)) (Fin (2 * (2*m) + 1)) ℂ) -
      algebraMap ℂ (Matrix (Fin (2 * (2*m) + 1)) (Fin (2 * (2*m) + 1)) ℂ)
        ((-u : ℝ) : ℂ)).rank ≤ 2*m := by
    rw [readingMatrix_shift_eq_gram θ w normalized u]
    exact gram_rank θ w u
  let h := readingMatrix_hermitian (N := 2 * (2*m) + 1) (cosineReading θ w u)
  have noNoise := median_noise_of_rank_shift h (Matrix.isHermitian_zero) (-u) 0 rank
    (by simp) (by simp)
  have hmid : h.eigenvalues₀ ⟨2*m, by rw [Fintype.card_fin]; omega⟩ = -u := by
    simpa only [add_zero, mul_zero, sub_zero, Set.Icc_self, Set.mem_singleton_iff] using noNoise
  rw [hmid, neg_neg]

private theorem power_sum_zero {n k : ℕ} {ζ : ℂ} (primitive : IsPrimitiveRoot ζ n)
    (positive : 0 < k) (below : k < n) : ∑ i ∈ range n, (ζ ^ i) ^ k = 0 := by
  have nontrivial : ζ ^ k ≠ 1 := by
    intro eq
    exact (not_le_of_gt below) (Nat.le_of_dvd positive ((primitive.pow_eq_one_iff_dvd k).1 eq))
  have qn : (ζ ^ k) ^ n = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, primitive.pow_eq_one, one_pow]
  have factored : (1 - ζ ^ k) * (∑ i ∈ range n, (ζ ^ k) ^ i) = 0 := by
    rw [mul_neg_geom_sum, qn, sub_self]
  have zero : (∑ i ∈ range n, (ζ ^ k) ^ i) = 0 :=
    (mul_eq_zero.mp factored).resolve_left (sub_ne_zero.mpr nontrivial.symm)
  convert zero using 1
  apply sum_congr rfl
  intro i _
  rw [← pow_mul, ← pow_mul, Nat.mul_comm i k]

private theorem nontrivial_roots_power_sum (n k : ℕ) (positive : 0 < k) (below : k < n + 1) :
    ∑ i ∈ range n, (Complex.exp (2 * Real.pi * Complex.I / (n+1)) ^ (i+1)) ^ k = -1 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n+1))
  have primitive : IsPrimitiveRoot ζ (n+1) := by
    simpa only [ζ, Nat.cast_add, Nat.cast_one] using Complex.isPrimitiveRoot_exp (n+1) (by omega)
  have h := power_sum_zero primitive positive below
  rw [sum_range_succ'] at h
  simp only [pow_zero, one_pow, add_eq_zero_iff_eq_neg] at h
  exact h

private theorem half_step_rotated_roots_power_sum (n k : ℕ) (positive : 0 < k) (below : k < n) :
    ∑ i ∈ range n,
      (Complex.exp (Real.pi * Complex.I / n) * (Complex.exp (2 * Real.pi * Complex.I / n)) ^ i) ^ k = 0 := by
  simp only [mul_pow, ← mul_sum]
  rw [power_sum_zero (Complex.isPrimitiveRoot_exp n (by omega)) positive below, mul_zero]

private def equallySpaced (n : ℕ) (offset : ℝ) (j : ℕ) : ℝ :=
  2 * Real.pi * ((j : ℝ) + offset) / n

private theorem reflected_pair_sum (f : ℕ → ℝ) (l : ℕ)
    (mirror : ∀ j < l, f (l + (l - 1 - j)) = f j) :
    ∑ j ∈ range (2*l), f j = 2 * ∑ j ∈ range l, f j := by
  rw [two_mul l, sum_range_add]
  rw [← sum_range_reflect (fun j => f (l+j)) l]
  have same : (∑ j ∈ range l, f (l + (l - 1 - j))) = ∑ j ∈ range l, f j := by
    apply sum_congr rfl
    intro j hj
    exact mirror j (mem_range.mp hj)
  rw [same, two_mul]

private theorem cosine_reflected (l n k : ℕ) (offset : ℝ)
    (npos : n ≠ 0) (hn : (n : ℝ) = 2*(l : ℝ)-1+2*offset) :
    ∑ j ∈ range (2*l), Real.cos (k * equallySpaced n offset j) =
      2 * ∑ j ∈ range l, Real.cos (k * equallySpaced n offset j) := by
  apply reflected_pair_sum
  intro j hj
  have indexSum : l + (l-1-j) + j + 1 = 2*l := by omega
  have hsum : (((l + (l-1-j) : ℕ) : ℝ) + (j : ℝ) + 1) = (2 : ℝ)*(l : ℝ) := by exact_mod_cast indexSum
  have pair : (((l + (l-1-j) : ℕ) : ℝ) + (j : ℝ)) + 2*offset = (n : ℝ) := by
    linarith
  have arg : (((l + (l-1-j) : ℕ) : ℝ) + offset) = (n : ℝ) - ((j : ℝ) + offset) := by
    linarith
  have denom : (n : ℝ) ≠ 0 := by exact_mod_cast npos
  rw [show (k : ℝ) * equallySpaced n offset (l + (l-1-j)) =
      (k : ℝ)*(2*Real.pi) - (k : ℝ)*equallySpaced n offset j by
        unfold equallySpaced
        rw [arg]
        field_simp]
  exact Real.cos_nat_mul_two_pi_sub _ _

private theorem odd_cosine_sum (n k : ℕ) (positive : 0 < k) (below : k < n + 1) :
    ∑ i ∈ range n, Real.cos (k * equallySpaced (n+1) 1 i) = -1 := by
  have h := congrArg Complex.re (nontrivial_roots_power_sum n k positive below)
  simp only [Complex.re_sum, Complex.neg_re, Complex.one_re] at h
  rw [← h]
  apply sum_congr rfl
  intro i _
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  rw [← Complex.exp_ofReal_mul_I_re]
  congr 2
  unfold equallySpaced
  push_cast
  ring

private theorem rotated_cosine_sum (n k : ℕ) (positive : 0 < k) (below : k < n) :
    ∑ i ∈ range n, Real.cos (k * equallySpaced n (1/2) i) = 0 := by
  have h := congrArg Complex.re (half_step_rotated_roots_power_sum n k positive below)
  simp only [Complex.re_sum, Complex.zero_re] at h
  rw [← h]
  apply sum_congr rfl
  intro i _
  rw [← Complex.exp_nat_mul (2 * Real.pi * Complex.I / n), ← Complex.exp_add,
    ← Complex.exp_nat_mul, ← Complex.exp_ofReal_mul_I_re]
  congr 2
  unfold equallySpaced
  push_cast
  ring

private theorem paired_odd_cosine_sum (m k : ℕ) (positive : 0 < k) (below : k ≤ 4*m) :
    ∑ i ∈ range (2*m), Real.cos (k * equallySpaced (4*m+1) 1 i) = -1/2 := by
  have h := odd_cosine_sum (4*m) k positive (by omega)
  have hhalf := cosine_reflected (2*m) (4*m+1) k 1 (by omega) (by push_cast; ring)
  rw [show 2*(2*m) = 4*m by omega] at hhalf
  linarith

private theorem paired_rotated_cosine_sum (m k : ℕ) (positive : 0 < k) (below : k < 4*m) :
    ∑ i ∈ range (2*m), Real.cos (k * equallySpaced (4*m) (1/2) i) = 0 := by
  have h := rotated_cosine_sum (4*m) k positive below
  have hhalf := cosine_reflected (2*m) (4*m) k (1/2) (by omega) (by push_cast; ring)
  rw [show 2*(2*m) = 4*m by omega] at hhalf
  linarith

private def uniformMoment (m : ℕ) (phase : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ range m, Real.cos (k * phase i)) / m

private theorem odd_uniform_readout_difference (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (upper : k ≤ 4*m) (h : ℝ) :
    h * uniformMoment m (equallySpaced (4*m+1) 1) k -
      (-h) * uniformMoment m (fun j => equallySpaced (4*m+1) 1 (m+j)) k = -h/(2*(m : ℝ)) := by
  let f (i : ℕ) := Real.cos ((k : ℝ) * equallySpaced (4*m+1) 1 i)
  have sum : (∑ j ∈ range m, f j) + (∑ j ∈ range m, f (m+j)) = -1/2 := by
    have hsum := paired_odd_cosine_sum m k hk upper
    change ∑ j ∈ range (2*m), f j = -1/2 at hsum
    rwa [two_mul m, sum_range_add] at hsum
  change h * ((∑ j ∈ range m, f j) / m) - (-h) * ((∑ j ∈ range m, f (m+j)) / m) = _
  have hn : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, neg_mul, sub_neg_eq_add, ← mul_add, sum]
  field_simp

private theorem rotated_uniform_readout_collision (m k : ℕ) (hk : 0 < k) (upper : k < 4*m) :
    uniformMoment m (equallySpaced (4*m) (1/2)) k =
      (-1) * uniformMoment m (fun j => equallySpaced (4*m) (1/2) (m+j)) k := by
  let f (i : ℕ) := Real.cos ((k : ℝ) * equallySpaced (4*m) (1/2) i)
  have sum : (∑ j ∈ range m, f j) + (∑ j ∈ range m, f (m+j)) = 0 := by
    have hsum := paired_rotated_cosine_sum m k hk upper
    change ∑ j ∈ range (2*m), f j = 0 at hsum
    rwa [two_mul m, sum_range_add] at hsum
  have cancel : (∑ j ∈ range m, f j) = -(∑ j ∈ range m, f (m+j)) := add_eq_zero_iff_eq_neg.mp sum
  change (∑ j ∈ range m, f j) / m = (-1) * ((∑ j ∈ range m, f (m+j)) / m)
  rw [cancel, neg_div, neg_one_mul]

/-- A deterministic estimator on the positive gains has an adversarial pair
of fixed, uniformly weighted, physically admissible phase laws. -/
private theorem uniform_visibility_minimax_lower (m : ℕ) (hm : 0 < m) (ε : ℝ) (hε : 0 ≤ ε)
    (estimate : (Fin (4*m) → ℝ) → ℝ) :
    ∃ (θ : ℕ → ℝ) (u : ℝ) (obs : Fin (4*m) → ℝ),
      u ∈ Set.Icc (-1) 1 ∧
        (∀ i, |obs i - u * uniformMoment m θ (i.val+1)| ≤ ε) ∧
          min (4 * (m : ℝ) * ε) 1 ≤ |estimate obs - u| := by
  let h : ℝ := min (4 * (m : ℝ) * ε) 1
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h0 : 0 ≤ h := le_min (by positivity) zero_le_one
  have h1 : h ≤ 1 := min_le_right _ _
  have hε' : h ≤ 4 * (m : ℝ) * ε := min_le_left _ _
  let θ : ℕ → ℝ := equallySpaced (4*m+1) 1
  let ψ : ℕ → ℝ := fun j => θ (m+j)
  let a (i : Fin (4*m)) : ℝ := h * uniformMoment m θ (i.val+1)
  let b (i : Fin (4*m)) : ℝ := (-h) * uniformMoment m ψ (i.val+1)
  let obs (i : Fin (4*m)) : ℝ := (a i+b i)/2
  have diff (i : Fin (4*m)) : a i - b i = -h/(2*(m : ℝ)) :=
    odd_uniform_readout_difference m (i.val+1) hm (by omega) (by omega) h
  have radius : h/(4*(m : ℝ)) ≤ ε :=
    (div_le_iff₀ (by positivity)).2 (by linarith [hε'])
  have left (i : Fin (4*m)) : |obs i - a i| ≤ ε := by
    rw [show obs i - a i = h/(4*(m : ℝ)) by
      change (a i+b i)/2 - a i = _
      calc
        _ = -(a i-b i)/2 := by ring
        _ = _ := by rw [diff]; ring]
    rwa [abs_of_nonneg (by positivity)]
  have right (i : Fin (4*m)) : |obs i - b i| ≤ ε := by
    rw [show obs i - b i = -(h/(4*(m : ℝ))) by
      change (a i+b i)/2 - b i = _
      calc
        _ = (a i-b i)/2 := by ring
        _ = _ := by rw [diff]; ring]
    rwa [abs_neg, abs_of_nonneg (by positivity)]
  by_cases chooseLeft : h ≤ |estimate obs - h|
  · exact ⟨θ,h,obs,⟨by linarith,h1⟩,left,chooseLeft⟩
  · have triangle := abs_add_le (h-estimate obs) (estimate obs-(-h))
    rw [show h-estimate obs + (estimate obs-(-h)) = 2*h by ring,
      abs_of_nonneg (by positivity), abs_sub_comm h] at triangle
    exact ⟨ψ,-h,obs,⟨by linarith,by linarith⟩,right,by linarith⟩

private def observationAt {m : ℕ} (obs : Fin (4*m) → ℝ) (k : ℕ) : ℝ :=
  if h : 0 < k ∧ k ≤ 4*m then obs ⟨k-1, by omega⟩ else 0

def visibilityEstimate {m : ℕ} (ε : ℝ) (obs : Fin (4*m) → ℝ) : ℝ :=
  if (4 * (m : ℝ)) * ε < 1 then
    let h := readingMatrix_hermitian (N := 2 * (2*m) + 1) (observationAt obs)
    max (-1) (min 1 (-h.eigenvalues₀ ⟨2*m, by rw [Fintype.card_fin]; omega⟩))
  else 0

theorem visibilityEstimate_error {m : ℕ} (θ w : Fin m → ℝ)
    (normalized : ∑ l, w l = 1) (u ε : ℝ)
    (hu : u ∈ Set.Icc (-1) 1) (obs : Fin (4*m) → ℝ)
    (hobs : ∀ i, |obs i - cosineReading θ w u (i.val+1)| ≤ ε) :
    |visibilityEstimate ε obs - u| ≤ min (4 * (m : ℝ) * ε) 1 := by
  let N := 2 * (2*m) + 1
  let B : Matrix (Fin N) (Fin N) ℂ := readingMatrix (observationAt obs)
  let A : Matrix (Fin N) (Fin N) ℂ := readingMatrix (cosineReading θ w u)
  let E := B-A
  have hB : B.IsHermitian := readingMatrix_hermitian _
  have hA : A.IsHermitian := readingMatrix_hermitian _
  have hE : E.IsHermitian := hB.sub hA
  have rank : (A - algebraMap ℂ _ ((-u : ℝ) : ℂ)).rank ≤ 2*m := by
    unfold A
    rw [readingMatrix_shift_eq_gram θ w normalized u]
    exact gram_rank θ w u
  have diag (i : Fin N) : E i i = 0 := by simp [E, B, A, readingMatrix]
  have entries (i j : Fin N) (different : i ≠ j) : ‖E i j‖ ≤ ε := by
    have hne : i.val ≠ j.val := fun eq => different (Fin.ext eq)
    have bounds : 0 < gainDistance i.val j.val ∧ gainDistance i.val j.val ≤ 4*m := by
      have hi : i.val < 2 * (2*m) + 1 := i.isLt
      have hj : j.val < 2 * (2*m) + 1 := j.isLt
      unfold gainDistance
      rcases le_total j.val i.val with h | h
      · rw [max_eq_left h, min_eq_right h]
        omega
      · rw [max_eq_right h, min_eq_left h]
        omega
    let k : Fin (4*m) := ⟨gainDistance i.val j.val - 1, by omega⟩
    have succ : k.val+1 = gainDistance i.val j.val := by
      change gainDistance i.val j.val-1+1 = gainDistance i.val j.val
      omega
    have obsEq : observationAt obs (gainDistance i.val j.val) = obs k := dite_eq_left bounds
    simpa only [E, B, A, Matrix.sub_apply, readingMatrix, ite_eq_right different, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, obsEq, succ] using hobs k
  have inside := median_noise_of_rank_shift hA hE (-u) ε rank diag entries
  have addEq : A+E = B := by unfold E; abel
  have toB : hB.eigenvalues₀ ⟨2*m, by rw [Fintype.card_fin]; omega⟩ ∈
      Set.Icc (-u-(4 * (m : ℝ))*ε) (-u+(4 * (m : ℝ))*ε) := by
    have scale : (2 * ((2*m : ℕ) : ℝ)) = 4 * (m : ℝ) := by push_cast; ring
    rw [scale] at inside
    have evEq {D F : Matrix (Fin N) (Fin N) ℂ} (eq : D = F)
        (hD : D.IsHermitian) (hF : F.IsHermitian) : hD.eigenvalues₀ = hF.eigenvalues₀ := by
      subst F
      rfl
    rwa [evEq addEq (hA.add hE) hB] at inside
  have lo := toB.1
  have hi := toB.2
  have hu₁ := hu.1
  have hu₂ := hu.2
  unfold visibilityEstimate
  split
  · rename_i small
    rw [min_eq_left small.le, abs_le]
    dsimp only
    change -(4 * (m : ℝ) * ε) ≤
        max (-1) (min 1 (-hB.eigenvalues₀ ⟨2*m, by rw [Fintype.card_fin]; omega⟩)) - u ∧
      _ ≤ 4 * (m : ℝ) * ε
    rcases min_cases (1 : ℝ) (-hB.eigenvalues₀ ⟨2*m, by rw [Fintype.card_fin]; omega⟩) with h | h
    all_goals rw [h.1]; rcases max_cases (-1 : ℝ) _ with g | g
    all_goals rw [g.1]; constructor <;> linarith [h.2, g.2]
  · rename_i large
    rw [min_eq_right (le_of_not_gt large), zero_sub, abs_neg, abs_le]
    exact ⟨hu₁, hu₂⟩

private theorem uniformMoment_eq_cosineReading (m : ℕ) (u : ℝ) (phase : ℕ → ℝ) (k : ℕ) :
    u * uniformMoment m phase k =
      cosineReading (fun i : Fin m => phase i.val) (fun _ => ((m : ℝ)⁻¹)) u k := by
  unfold uniformMoment cosineReading
  congr 1
  change (∑ i ∈ range m, Real.cos ((k : ℝ) * phase i)) / m =
    ∑ i : Fin m, (m : ℝ)⁻¹ * Real.cos ((k : ℝ) * phase i.val)
  rw [Fin.sum_univ_eq_sum_range (fun i => (m : ℝ)⁻¹ * Real.cos ((k : ℝ) * phase i)),
    ← mul_sum, div_eq_mul_inv, mul_comm]

/-- For every deterministic estimator the matching lower bound is realized
by admissible m-atom inputs and componentwise bounded observations. -/
theorem visibility_minimax_lower (m : ℕ) (hm : 0 < m) (ε : ℝ) (hε : 0 ≤ ε)
    (estimate : (Fin (4*m) → ℝ) → ℝ) :
    ∃ (θ w : Fin m → ℝ) (u : ℝ) (obs : Fin (4*m) → ℝ),
      (∀ i, w i = (m : ℝ)⁻¹) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ u ∈ Set.Icc (-1) 1 ∧
      (∀ i, |obs i - cosineReading θ w u (i.val+1)| ≤ ε) ∧
      min (4 * (m : ℝ) * ε) 1 ≤ |estimate obs - u| := by
  obtain ⟨phase, u, obs, hu, fits, error⟩ := uniform_visibility_minimax_lower m hm ε hε estimate
  have pos : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun i => phase i.val, fun _ => (m : ℝ)⁻¹, u, obs, fun _ => rfl,
    fun _ => by positivity, ?_, hu, ?_, error⟩
  · simp [Finset.sum_const, nsmul_eq_mul, pos.ne']
  · intro i
    rw [← uniformMoment_eq_cosineReading m u phase]
    exact fits i

/-- Opposite unit visibilities admit identical exact observations at every
positive gain strictly below 4m with uniformly weighted m-atom laws. -/
theorem visibility_first_gains_collision (m : ℕ) (hm : 0 < m) :
    ∃ (θ ψ w : Fin m → ℝ), (∀ i, w i = (m : ℝ)⁻¹) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ∀ k, 0 < k → k < 4*m → cosineReading θ w 1 k = cosineReading ψ w (-1) k := by
  let θ := equallySpaced (4*m) (1/2)
  let ψ := fun j => θ (m+j)
  have pos : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun i => θ i.val, fun i => ψ i.val, fun _ => (m : ℝ)⁻¹, fun _ => rfl,
    fun _ => by positivity, ?_, ?_⟩
  · simp [Finset.sum_const, nsmul_eq_mul, pos.ne']
  · intro k hk upper
    rw [← uniformMoment_eq_cosineReading m 1 θ, ← uniformMoment_eq_cosineReading m (-1) ψ, one_mul]
    exact rotated_uniform_readout_collision m k hk upper

#print axioms recover_visibility_as_negative_median
#print axioms visibilityEstimate_error
#print axioms visibility_minimax_lower
#print axioms visibility_first_gains_collision

end D5.S3.Observer.Tomography.CosineVisibility
