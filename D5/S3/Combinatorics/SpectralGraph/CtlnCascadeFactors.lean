/- GID: D5/S3/Combinatorics/SpectralGraph/CtlnCascadeFactors
   generality: I
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/CtlnCascadeFactors
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Paired imaginary factors and quantitative frequency bounds for the weighted CTLN cascade. -/

import D5.S3.Combinatorics.SpectralGraph.CtlnCascade
import D5.S3.Zeros.SeparatedPolynomialRoots
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Analysis.Real.Sqrt

/-! The even polynomial of the weighted cascade of Liu, arXiv:2612.00072v2, §3. -/

namespace CtlnCascadeFactorization

open scoped BigOperators Polynomial
open Finset Polynomial
open D5.S3.Combinatorics.SpectralGraph.CtlnCascade (A M R U W₀ cascadeE)

noncomputable section

/-- The ratio of the coefficients at degrees `j` and `j + 1`, for `j < k`. -/
def cascadeScale (k j : ℕ) : ℝ :=
  if j = 0 then (M k : ℝ) else ((j : ℝ) + 1) / j * (U k j : ℝ)

private def suffix (k j : ℕ) : ℝ :=
  ∏ ℓ ∈ Icc j (k - 1), (U k ℓ : ℝ)

private def cascadeCoeff (k j : ℕ) : ℝ :=
  if j = 0 then (k : ℝ) * (M k : ℝ) * suffix k 1 else (k : ℝ) / j * suffix k j

private def Q (k : ℕ) : ℝ[X] :=
  ∑ j ∈ Icc 0 k, C (cascadeCoeff k j) * X ^ j

private theorem M_pos (k : ℕ) : 0 < (M k : ℝ) := by
  have h : 0 < M k := pow_pos (by decide : 0 < R) _
  exact_mod_cast h

private theorem W₀_lower (k : ℕ) : (1024 : ℝ) ≤ (W₀ k : ℝ) := by
  have h : R * 1 ≤ W₀ k := Nat.mul_le_mul_left R (Nat.lcmUpto_pos (k - 1))
  have h' : 1024 ≤ W₀ k := by simpa [R] using h
  exact_mod_cast h'

private theorem U_pos (k j : ℕ) : 0 < (U k j : ℝ) := by
  simp only [U, Nat.cast_mul, Nat.cast_pow]
  exact mul_pos (mul_pos (M_pos k) (by linarith [W₀_lower k]))
    (pow_pos (by norm_num [R]) _)

private theorem U_one (k : ℕ) : (U k 1 : ℝ) = (M k : ℝ) * (W₀ k : ℝ) := by
  simp [U, Nat.cast_mul]

private theorem U_succ (k j : ℕ) (hj : 1 ≤ j) :
    (U k (j + 1) : ℝ) = 1024 * (U k j : ℝ) := by
  have hpow : R ^ j = R ^ (j - 1) * R := by
    rw [← pow_succ, show j - 1 + 1 = j by omega]
  have h : U k (j + 1) = U k j * R := by
    unfold U
    rw [show j + 1 - 1 = j by omega, hpow, ← mul_assoc (M k * W₀ k)]
  rw [h, Nat.cast_mul, show (R : ℝ) = 1024 by norm_num [R]]
  exact mul_comm _ _

private theorem suffix_pos (k j : ℕ) : 0 < suffix k j :=
  Finset.prod_pos fun ℓ _ => U_pos k ℓ

private theorem suffix_step (k j : ℕ) (hj : j < k) :
    suffix k j = (U k j : ℝ) * suffix k (j + 1) := by
  have hIoc : Ioc j (k - 1) = Icc (j + 1) (k - 1) := by
    ext ℓ
    simp only [mem_Ioc, mem_Icc]
    omega
  unfold suffix
  rw [← Finset.Ioc_insert_left (show j ≤ k - 1 by omega),
    Finset.prod_insert Finset.left_notMem_Ioc, hIoc]

private theorem Q_coeff (k j : ℕ) :
    (Q k).coeff j = if j ≤ k then cascadeCoeff k j else 0 := by
  simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
    mem_Icc, Nat.zero_le, true_and]

private theorem coeff_zero (k : ℕ) :
    cascadeCoeff k 0 = (k : ℝ) * (M k : ℝ) * suffix k 1 := by
  simp [cascadeCoeff]

private theorem coeff_of_pos (k j : ℕ) (hj : j ≠ 0) :
    cascadeCoeff k j = (k : ℝ) / j * suffix k j := by
  simp [cascadeCoeff, hj]

private theorem coeff_top (k : ℕ) (hk : 3 ≤ k) : cascadeCoeff k k = 1 := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [coeff_of_pos k k (by omega)]
  simp [suffix, Finset.Icc_eq_empty_of_lt (show k - 1 < k by omega), hk0]

private theorem Q_monic_degree (k : ℕ) (hk : 3 ≤ k) :
    (Q k).Monic ∧ (Q k).natDegree = k := by
  have hle : (Q k).natDegree ≤ k := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [Q_coeff, if_neg (not_le_of_gt hj)]
  have htop : (Q k).coeff k = 1 := by
    rw [Q_coeff, if_pos le_rfl, coeff_top k hk]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one k hle htop,
    natDegree_eq_of_le_of_coeff_ne_zero hle ?_⟩
  simp [htop]

private theorem Q_coeff_pos (k : ℕ) (hk : 3 ≤ k) (j : ℕ) (hj : j ≤ k) :
    0 < (Q k).coeff j := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [Q_coeff, if_pos hj]
  by_cases h : j = 0
  · rw [h, coeff_zero]
    exact mul_pos (mul_pos hkpos (M_pos k)) (suffix_pos k 1)
  · have hjpos : 0 < (j : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h)
    rw [coeff_of_pos k j h]
    exact mul_pos (div_pos hkpos hjpos) (suffix_pos k j)

private theorem Q_ratio (k : ℕ) (hk : 3 ≤ k) (j : ℕ) (hj : j < k) :
    (Q k).coeff j / (Q k).coeff (j + 1) = cascadeScale k j := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [Q_coeff k j, if_pos hj.le, Q_coeff k (j + 1), if_pos (by omega : j + 1 ≤ k)]
  by_cases h : j = 0
  · subst j
    change cascadeCoeff k 0 / cascadeCoeff k 1 = cascadeScale k 0
    rw [coeff_zero, coeff_of_pos k 1 (by decide), cascadeScale, if_pos rfl]
    norm_num only [Nat.cast_one, div_one]
    field_simp [hk0, (suffix_pos k 1).ne'] <;> ring
  · have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast h
    have hj1 : ((j : ℝ) + 1) ≠ 0 := by
      linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [coeff_of_pos k j h, coeff_of_pos k (j + 1) (by omega), suffix_step k j hj,
      cascadeScale, if_neg h, Nat.cast_add, Nat.cast_one]
    field_simp [hk0, hj0, hj1, (suffix_pos k (j + 1)).ne'] <;> ring

private theorem scale_gap (k j : ℕ) :
    768 * cascadeScale k j ≤ cascadeScale k (j + 1) := by
  by_cases h : j = 0
  · subst j
    change 768 * cascadeScale k 0 ≤ cascadeScale k 1
    have hW : (2048 : ℝ) ≤ 2 * (W₀ k : ℝ) := by linarith [W₀_lower k]
    calc
      _ = 768 * (M k : ℝ) := by simp [cascadeScale]
      _ ≤ 2048 * (M k : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) (M_pos k).le
      _ ≤ (2 * (W₀ k : ℝ)) * (M k : ℝ) :=
        mul_le_mul_of_nonneg_right hW (M_pos k).le
      _ = cascadeScale k 1 := by
        simp only [cascadeScale, if_neg (by decide : (1 : ℕ) ≠ 0), U_one, Nat.cast_one, div_one]
        ring
  · have hj : 1 ≤ j := by omega
    have hnext : j + 1 ≠ 0 := by omega
    have hx : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hx0 : 0 < (j : ℝ) := by linarith
    have hx1 : 0 < (j : ℝ) + 1 := by linarith
    have hgap : 768 * (((j : ℝ) + 1) / j) ≤
        1024 * (((j : ℝ) + 1 + 1) / ((j : ℝ) + 1)) := by
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hx0 hx1]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ (j : ℝ) + 3 by linarith)]
    simp only [cascadeScale, if_neg h, if_neg hnext, Nat.cast_add, Nat.cast_one,
      U_succ k j hj]
    calc
      _ = (768 * (((j : ℝ) + 1) / j)) * (U k j : ℝ) := by ring
      _ ≤ (1024 * (((j : ℝ) + 1 + 1) / ((j : ℝ) + 1))) * (U k j : ℝ) :=
        mul_le_mul_of_nonneg_right hgap (U_pos k j).le
      _ = _ := by ring

private theorem Q_ratio_gap (k : ℕ) (hk : 3 ≤ k) (j : ℕ) (hj : j + 1 < k) :
    768 * ((Q k).coeff j / (Q k).coeff (j + 1)) ≤
      (Q k).coeff (j + 1) / (Q k).coeff (j + 2) := by
  rw [Q_ratio k hk j (by omega), Q_ratio k hk (j + 1) hj]
  exact scale_gap k j

private theorem Q_by_level (k : ℕ) (hk : 3 ≤ k) :
    Q k = X ^ k + (∑ j ∈ Icc 1 (k - 1), C (cascadeCoeff k j) * X ^ j) +
      C (cascadeCoeff k 0) := by
  have hIoc : Ioc 0 k = Icc 1 k := by
    ext j
    simp only [mem_Ioc, mem_Icc]
    omega
  have hIco : Ico 1 k = Icc 1 (k - 1) := by
    ext j
    simp only [mem_Ico, mem_Icc]
    omega
  unfold Q
  rw [← Finset.Ioc_insert_left (Nat.zero_le k), Finset.sum_insert Finset.left_notMem_Ioc,
    hIoc, ← Finset.Ico_insert_right (show 1 ≤ k by omega),
    Finset.sum_insert Finset.right_notMem_Ico, hIco, coeff_top k hk]
  simp only [pow_zero, mul_one, map_one, one_mul]
  ac_rfl

private theorem ofReal_suffix (k j : ℕ) (hj : j ≤ k) :
    (suffix k j : ℂ) = A k (k - j) := by
  unfold suffix A
  simp only [show k - (k - j) = j by omega, Complex.ofReal_prod, Complex.ofReal_natCast]

private theorem cascadeE_by_level (k : ℕ) :
    cascadeE k =
      X ^ (2 * k) +
        (∑ j ∈ Icc 1 (k - 1), C ((k : ℂ) / j * A k (k - j)) * X ^ (2 * j)) +
        C ((k : ℂ) * M k * A k (k - 1)) := by
  unfold cascadeE
  apply congrArg (fun tail : ℂ[X] => X ^ (2 * k) + tail + C ((k : ℂ) * M k * A k (k - 1)))
  refine Finset.sum_bij' (fun j _ => k - j) (fun j _ => k - j) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j hj
    have := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j hj
    have := mem_Icc.mp hj
    omega
  · intro j hj
    have := mem_Icc.mp hj
    omega
  · intro j hj
    have := mem_Icc.mp hj
    rw [show k - (k - j) = j by omega, show 2 * k - 2 * j = 2 * (k - j) by omega]

private theorem cascadeE_eq_even_lift (k : ℕ) (hk : 3 ≤ k) :
    cascadeE k = ((Q k).map Complex.ofRealHom).comp (X ^ 2) := by
  have hconst : (cascadeCoeff k 0 : ℂ) = (k : ℂ) * M k * A k (k - 1) := by
    simp only [coeff_zero, Complex.ofReal_mul, ofReal_suffix k 1 (by omega),
      Complex.ofReal_natCast]
  have hmid (j : ℕ) (hj : j ∈ Icc 1 (k - 1)) :
      (cascadeCoeff k j : ℂ) = (k : ℂ) / j * A k (k - j) := by
    have ⟨hjmin, hjmax⟩ := mem_Icc.mp hj
    simp only [coeff_of_pos k j (by omega), Complex.ofReal_mul, Complex.ofReal_div,
      ofReal_suffix k j (by omega), Complex.ofReal_natCast]
  have hsum :
      (∑ j ∈ Icc 1 (k - 1), C (cascadeCoeff k j : ℂ) * X ^ (2 * j)) =
        ∑ j ∈ Icc 1 (k - 1), C ((k : ℂ) / j * A k (k - j)) * X ^ (2 * j) :=
    Finset.sum_congr rfl fun j hj => by rw [hmid j hj]
  simp only [cascadeE_by_level, Q_by_level k hk, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_mul, Polynomial.map_sum, map_X, map_C, Complex.ofRealHom_eq_coe,
    add_comp, pow_comp, X_comp, Polynomial.sum_comp, mul_comp, C_comp, ← pow_mul, hconst, hsum]

/-- The even cascade polynomial factors with one radius in each strict ratio bracket.
Index `i : Fin k` uses the ratio of the coefficients at degrees `i` and `i + 1` in `Q`. -/
private theorem cascadeE_factorization (k : ℕ) (hk : 3 ≤ k) :
    ∃ ρ : Fin k → ℝ,
      (∀ i : Fin k, (3 / 4 : ℝ) * cascadeScale k i < ρ i ∧
        ρ i < (5 / 4 : ℝ) * cascadeScale k i) ∧
      cascadeE k = ∏ i, (X ^ 2 + C (ρ i : ℂ)) := by
  obtain ⟨hmonic, hdeg⟩ := Q_monic_degree k hk
  obtain ⟨ρ, hbracket, hinj, hprod, _, _⟩ :=
    SeparatedPolynomialFactorization.exists_factorization_of_ratio_gap (Q k)
      hmonic hdeg (Q_coeff_pos k hk) (Q_ratio_gap k hk)
  have hpos (i : Fin k) : 0 < ρ i := by
    have hratio : 0 < (Q k).coeff i / (Q k).coeff (i.val + 1) :=
      div_pos (Q_coeff_pos k hk i i.isLt.le)
        (Q_coeff_pos k hk (i.val + 1) i.isLt)
    exact (mul_pos (by norm_num : (0 : ℝ) < 3 / 4) hratio).trans (hbracket i).1
  obtain ⟨heven, _, _, _⟩ :=
    SeparatedPolynomialFactorization.even_lift_factorization (Q k) hmonic hdeg ρ hpos hinj hprod
  refine ⟨ρ, ?_, (cascadeE_eq_even_lift k hk).trans heven⟩
  intro i
  simpa only [Q_ratio k hk i i.isLt] using hbracket i

end

end CtlnCascadeFactorization

namespace CtlnCascadeFrequencyBounds

open scoped BigOperators Polynomial
open Polynomial
open D5.S3.Combinatorics.SpectralGraph.CtlnCascade (M R U cascadeE)
open CtlnCascadeFactorization (cascadeScale)

private theorem cascadeScale_pos (k j : ℕ) : 0 < cascadeScale k j := by
  by_cases hj : j = 0
  · simpa [cascadeScale, hj] using CtlnCascadeFactorization.M_pos k
  · rw [cascadeScale, if_neg hj]
    have hjpos : 0 < (j : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hj)
    exact mul_pos (div_pos (by linarith) hjpos) (CtlnCascadeFactorization.U_pos k j)

private theorem cascadeScale_mono (k : ℕ) : Monotone (cascadeScale k) := by
  refine monotone_nat_of_le_succ fun j => ?_
  linarith [cascadeScale_pos k j, CtlnCascadeFactorization.scale_gap k j]

private theorem cascadeScale_bounds (k : ℕ) (hk : 3 ≤ k) (i : Fin k) :
    (1024 : ℝ) ≤ cascadeScale k i ∧ cascadeScale k i ≤ 2 * (U k (k - 1) : ℝ) := by
  have hM : (1024 : ℝ) ≤ (M k : ℝ) := by
    have hpow : R ≤ M k := by
      unfold M
      exact le_self_pow₀ (by norm_num [R]) (by omega : k - 2 ≠ 0)
    exact_mod_cast (show 1024 ≤ M k from hpow)
  have hfirst : (M k : ℝ) ≤ cascadeScale k i := by
    have h := cascadeScale_mono k (Nat.zero_le i.val)
    rwa [show cascadeScale k 0 = (M k : ℝ) by simp [cascadeScale]] at h
  have hlast : cascadeScale k i ≤ cascadeScale k (k - 1) :=
    cascadeScale_mono k (by have := i.isLt; omega)
  have hlast_pos : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ k - 1)
  have hratio : (((k - 1 : ℕ) : ℝ) + 1) / ((k - 1 : ℕ) : ℝ) ≤ 2 := by
    apply (div_le_iff₀ (by linarith : 0 < ((k - 1 : ℕ) : ℝ))).2
    linarith
  refine ⟨hM.trans hfirst, hlast.trans ?_⟩
  rw [cascadeScale, if_neg (by omega : k - 1 ≠ 0)]
  exact mul_le_mul_of_nonneg_right hratio (CtlnCascadeFactorization.U_pos k (k - 1)).le

private theorem quadratic_eq_linear_pair (r : ℝ) (hr : 0 ≤ r) :
    (X ^ 2 + C (r : ℂ) : ℂ[X]) =
      (X - C ((Real.sqrt r : ℂ) * Complex.I)) *
      (X - C (-((Real.sqrt r : ℂ) * Complex.I))) := by
  have hsq : ((Real.sqrt r : ℂ) * Complex.I) ^ 2 = -(r : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hr, mul_neg_one]
  calc
    _ = X ^ 2 - C ((Real.sqrt r : ℂ) * Complex.I) ^ 2 := by
      rw [← Polynomial.C_pow, hsq, Polynomial.C_neg, sub_neg_eq_add]
    _ = _ := by
      rw [Polynomial.C_neg]
      ring

/-- The radii from the cascade ratio brackets give positive frequencies and paired linear factors. -/
theorem cascadeE_frequency_bounds (k : ℕ) (hk : 3 ≤ k) :
    ∃ ρ ω : Fin k → ℝ,
      (∀ i : Fin k, (3 / 4 : ℝ) * cascadeScale k i < ρ i ∧
        ρ i < (5 / 4 : ℝ) * cascadeScale k i) ∧
      (∀ i, ω i = Real.sqrt (ρ i) ∧ ω i ^ 2 = ρ i) ∧
      (∀ i, 4 < ω i) ∧
      (∀ (i : Fin k) (hi : i.val + 1 < k), 16 * ω i < ω ⟨i.val + 1, hi⟩) ∧
      (∀ i, ω i ^ 2 ≤ 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)) ∧
      cascadeE k = ∏ i, ((X - C ((ω i : ℂ) * Complex.I)) *
        (X - C (-((ω i : ℂ) * Complex.I)))) := by
  obtain ⟨ρ, hbracket, hfactor⟩ := CtlnCascadeFactorization.cascadeE_factorization k hk
  let ω (i : Fin k) : ℝ := Real.sqrt (ρ i)
  have hρlower (i : Fin k) : 16 < ρ i := by
    linarith [(cascadeScale_bounds k hk i).1, (hbracket i).1]
  have hρpos (i : Fin k) : 0 ≤ ρ i := by linarith [hρlower i]
  have hωnonneg (i : Fin k) : 0 ≤ ω i := Real.sqrt_nonneg _
  have hωsq (i : Fin k) : ω i ^ 2 = ρ i := Real.sq_sqrt (hρpos i)
  refine ⟨ρ, ω, hbracket, fun i => ⟨rfl, hωsq i⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    apply (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 4) (hωnonneg i)).mp
    rw [hωsq i, show (4 : ℝ) ^ 2 = 16 by norm_num]
    exact hρlower i
  · intro i hi
    let j : Fin k := ⟨i.val + 1, hi⟩
    change 16 * ω i < ω j
    have hscale : 768 * cascadeScale k i ≤ cascadeScale k j := CtlnCascadeFactorization.scale_gap k i.val
    have hρgap : 256 * ρ i < ρ j := by
      linarith only [hscale, (hbracket i).2, (hbracket j).1, (cascadeScale_pos k i.val).le]
    apply (sq_lt_sq₀ (mul_nonneg (by norm_num) (hωnonneg i)) (hωnonneg j)).mp
    rwa [mul_pow, hωsq i, hωsq j, show (16 : ℝ) ^ 2 = 256 by norm_num]
  · intro i
    have hk₁ : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hksq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk₁
    rw [hωsq i]
    calc
      ρ i ≤ (5 / 2 : ℝ) * (U k (k - 1) : ℝ) := by
        linarith [(hbracket i).2, (cascadeScale_bounds k hk i).2]
      _ ≤ 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (CtlnCascadeFactorization.U_pos k (k - 1)).le
  · rw [hfactor]
    exact Finset.prod_congr rfl fun i _ => quadratic_eq_linear_pair (ρ i) (hρpos i)

end CtlnCascadeFrequencyBounds
