/- GID: D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The finite endpoints of the printed fixed-kernel correlation. -/

import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Omega original.

For Schmidt's Equation (1), the finite values of the nonnegative row correlations for
the kernel `I + 2 E₂₁` have an unattained infimum and are unbounded above. The
coefficient carriers are the original rational and integer formal power series.
-/

set_option autoImplicit false

open Finset Filter
open scoped BigOperators Topology

namespace SchmidtCorr

noncomputable section

/-- Row and column indices are shifted down by one from the paper. -/
def kernel {R : Type*} [Ring R] (a : R) : Matrix ℕ ℕ R :=
  1 + Matrix.single 1 0 a

def leading {R : Type*} (M : Matrix ℕ ℕ R) (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  M.submatrix Fin.val Fin.val

private theorem kernel_lower {R : Type*} [Ring R] (a : R) {i j : ℕ} (h : i < j) :
    kernel a i j = 0 := by
  have hsingle : ¬ (1 = i ∧ 0 = j) := by omega
  simp [kernel, h.ne, hsingle]

private theorem kernel_diag {R : Type*} [Ring R] (a : R) (i : ℕ) :
    kernel a i i = 1 := by
  have hsingle : ¬ (1 = i ∧ 0 = i) := by omega
  simp [kernel, hsingle]

private theorem leading_small {R : Type*} [Ring R] (a : R) {N : ℕ} (h : N ≤ 1) :
    leading (kernel a) N = 1 := by
  ext i j
  have hsingle : ¬ (1 = i.val ∧ 0 = j.val) := by
    have := i.isLt
    omega
  simp [leading, kernel, Matrix.one_apply, hsingle, Fin.val_inj]

private theorem leading_large {R : Type*} [Ring R] (a : R) {N : ℕ}
    (h : 1 < N) (h₀ : 0 < N) :
    leading (kernel a) N = 1 + Matrix.single (⟨1, h⟩ : Fin N) ⟨0, h₀⟩ a := by
  ext i j
  simp [leading, kernel, Matrix.one_apply, Matrix.single_apply, ← Fin.val_inj]

private theorem leading_mul {R : Type*} [Ring R] (a b : R) (N : ℕ) :
    leading (kernel a) N * leading (kernel b) N = leading (kernel (a + b)) N := by
  by_cases h : 1 < N
  · have h₀ : 0 < N := by omega
    let i : Fin N := ⟨1, h⟩
    let j : Fin N := ⟨0, h₀⟩
    have hji : j ≠ i := by
      intro heq
      have := congrArg Fin.val heq
      simp [i, j] at this
    rw [leading_large a h h₀, leading_large b h h₀, leading_large (a + b) h h₀]
    change (1 + Matrix.single i j a) * (1 + Matrix.single i j b) =
      1 + Matrix.single i j (a + b)
    simp [add_mul, mul_add, Matrix.single_mul_single_of_ne (c := a) i j i hji b,
      Matrix.single_add, add_assoc, add_comm, add_left_comm]
  · have hsmall : N ≤ 1 := by omega
    simp [leading_small _ hsmall]

/-- Both products are the identity on every finite leading block. -/
theorem leading_inverse {R : Type*} [Ring R] (N : ℕ) :
    leading (kernel (2 : R)) N * leading (kernel (-2 : R)) N = 1 ∧
    leading (kernel (-2 : R)) N * leading (kernel (2 : R)) N = 1 := by
  rw [leading_mul, leading_mul, add_neg_cancel, neg_add_cancel]
  have hz : leading (kernel (0 : R)) N = 1 := by
    ext i j
    simp [leading, kernel, Matrix.one_apply, Fin.val_inj]
  exact ⟨hz, hz⟩

theorem kernel_nonneg_unit_triangular :
    (∀ i j, 0 ≤ kernel (2 : ℤ) i j) ∧
    (∀ i, kernel (2 : ℤ) i i = 1) ∧
    (∀ i j, i < j → kernel (2 : ℤ) i j = 0) ∧
    (∀ i j, i < j → kernel (-2 : ℤ) i j = 0) := by
  refine ⟨?_, kernel_diag _, fun _ _ h ↦ kernel_lower _ h,
    fun _ _ h ↦ kernel_lower _ h⟩
  intro i j
  simp only [kernel, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> norm_num

/-- The shifted coefficient function, with entry zero equal to `[q^1] C`. -/
private def coeff (C : PowerSeries ℝ) (k : ℕ) : ℝ := PowerSeries.coeff (k + 1) C

private def prefixSq (C : PowerSeries ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), coeff C k ^ 2

private def inverseRowSq (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), kernel (-2 : ℝ) n k ^ 2

private def numerator (C : PowerSeries ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), |coeff C k * kernel (-2 : ℝ) n k|

private def denominator (C : PowerSeries ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * Real.sqrt (prefixSq C n * inverseRowSq n)

/-- The literal quotient in (1), with its division domain in the type. -/
private def row (C : PowerSeries ℝ) (n : ℕ) (_ : denominator C n ≠ 0) : ℝ :=
  numerator C n / denominator C n

private def corr (C : PowerSeries ℝ) (h : ∀ n, denominator C n ≠ 0) : ℝ :=
  ∑' n, row C n (h n)

private theorem prefixSq_nonneg (C : PowerSeries ℝ) (n : ℕ) : 0 ≤ prefixSq C n :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem prefixSq_pos {C : PowerSeries ℝ} (h : coeff C 0 ≠ 0) (n : ℕ) :
    0 < prefixSq C n := by
  have hl : coeff C 0 ^ 2 ≤ prefixSq C n :=
    single_le_sum (f := fun k ↦ coeff C k ^ 2) (fun _ _ ↦ sq_nonneg _)
      (mem_range.mpr (Nat.zero_lt_succ n))
  exact (sq_pos_of_ne_zero h).trans_le hl

private theorem kernel_other_row {R : Type*} [Ring R] (a : R) {n : ℕ}
    (hn : n ≠ 1) (k : ℕ) : kernel a n k = if n = k then 1 else 0 := by
  simp [kernel, Matrix.one_apply, Ne.symm hn]

private theorem inverseRowSq_diag {n : ℕ} (hn : n ≠ 1) : inverseRowSq n = 1 := by
  unfold inverseRowSq
  simp only [kernel_other_row _ hn]
  rw [sum_eq_single n]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

private theorem inverseRowSq_one : inverseRowSq 1 = 5 := by
  norm_num [inverseRowSq, sum_range_succ, kernel, Matrix.one_apply, Matrix.single_apply]

private theorem denominator_pos {C : PowerSeries ℝ} (h : coeff C 0 ≠ 0) (n : ℕ) :
    0 < denominator C n := by
  have hk : 0 < inverseRowSq n := by
    by_cases hn : n = 1
    · subst n
      norm_num [inverseRowSq_one]
    · rw [inverseRowSq_diag hn]
      norm_num
  exact mul_pos (by positivity) (Real.sqrt_pos.2 (mul_pos (prefixSq_pos h n) hk))

private theorem defined_iff (C : PowerSeries ℝ) :
    (∀ n, denominator C n ≠ 0) ↔ coeff C 0 ≠ 0 := by
  constructor
  · intro h hc
    apply h 0
    simp [denominator, prefixSq, hc]
  · exact fun h n ↦ (denominator_pos h n).ne'

private theorem row_nonneg (C : PowerSeries ℝ) (n : ℕ) (h : denominator C n ≠ 0) :
    0 ≤ row C n h := by
  exact div_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _)
    (mul_nonneg (by positivity) (Real.sqrt_nonneg _))

private theorem row_diag (C : PowerSeries ℝ) {n : ℕ} (hn : n ≠ 1) (h : denominator C n ≠ 0) :
    row C n h = |coeff C n| / (((n : ℝ) + 1) * Real.sqrt (prefixSq C n)) := by
  have hnum : numerator C n = |coeff C n| := by
    unfold numerator
    simp only [kernel_other_row _ hn]
    rw [sum_eq_single n]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  simp [row, denominator, inverseRowSq_diag hn, hnum]

private theorem row_zero (C : PowerSeries ℝ) (h : ∀ n, denominator C n ≠ 0) :
    row C 0 (h 0) = 1 := by
  rw [row_diag C (by decide)]
  simp [prefixSq, Real.sqrt_sq_eq_abs, (defined_iff C).1 h]

private theorem row_one (C : PowerSeries ℝ) (h : denominator C 1 ≠ 0) :
    row C 1 h =
      (2 * |coeff C 0| + |coeff C 1|) /
        (2 * Real.sqrt 5 * Real.sqrt (coeff C 0 ^ 2 + coeff C 1 ^ 2)) := by
  rw [row, denominator, inverseRowSq_one,
    Real.sqrt_mul (prefixSq_nonneg C 1)]
  norm_num [numerator, prefixSq, sum_range_succ, kernel,
    Matrix.one_apply, Matrix.single_apply, abs_mul]
  ring_nf

def threshold : ℝ := 1 + 1 / (2 * Real.sqrt 5)

private theorem threshold_lt_corr {C : PowerSeries ℝ} (h : ∀ n, denominator C n ≠ 0)
    (hs : Summable fun n ↦ row C n (h n)) : threshold < corr C h := by
  have ha : 0 < |coeff C 0| := abs_pos.mpr ((defined_iff C).mp h)
  have hb := abs_nonneg (coeff C 1)
  have hsum : 1 + row C 1 (h 1) ≤ corr C h := by
    simpa [corr, sum_range_succ, row_zero C h] using
      (hs.sum_le_tsum (range 2) fun n _ ↦ row_nonneg C n (h n))
  have hstrict : 1 / (2 * Real.sqrt 5) < row C 1 (h 1) := by
    rw [row_one]
    have h₅ : 0 < 2 * Real.sqrt (5 : ℝ) := by positivity
    have hnorm : 0 < Real.sqrt (coeff C 0 ^ 2 + coeff C 1 ^ 2) :=
      Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg
        (sq_pos_of_ne_zero ((defined_iff C).mp h)) (sq_nonneg _))
    apply (div_lt_div_iff₀ h₅ (mul_pos h₅ hnorm)).2
    rw [one_mul, mul_comm _ (2 * Real.sqrt 5)]
    apply mul_lt_mul_of_pos_left _ h₅
    rw [← Real.sqrt_sq (show 0 ≤ 2 * |coeff C 0| + |coeff C 1| by positivity)]
    apply Real.sqrt_lt_sqrt (by positivity)
    rw [← sq_abs (coeff C 0), ← sq_abs (coeff C 1)]
    nlinarith [mul_nonneg ha.le hb]
  exact (add_lt_add_right hstrict 1).trans_le hsum

/-- A finite value comes from the infinite sum of defined rows. -/
private def FiniteValue (C : PowerSeries ℝ) (x : ℝ) : Prop :=
  ∃ h : ∀ n, denominator C n ≠ 0, Summable (fun n ↦ row C n (h n)) ∧ corr C h = x

private def rationalValues : Set ℝ :=
  {x | ∃ C : PowerSeries ℚ, PowerSeries.constantCoeff C ≠ 0 ∧
    FiniteValue (PowerSeries.map (Rat.castHom ℝ) C) x}

private def integerValues : Set ℝ :=
  {x | ∃ C : PowerSeries ℤ, PowerSeries.constantCoeff C = 1 ∧
    FiniteValue (PowerSeries.map (Int.castRingHom ℝ) C) x}

/-- The polynomial (1 + sum_{k<N} a_k q^{k+1}), over either coefficient ring. -/
private def witnessPolynomial {R : Type*} [Semiring R] [DecidableEq R] (N : ℕ) (a : ℕ → ℕ) :
    Polynomial R :=
  Polynomial.ofFn (N + 1) fun i ↦ if i.val = 0 then 1 else (a (i.val - 1) : R)

private theorem witness_constant {R : Type*} [Semiring R] [DecidableEq R]
    (N : ℕ) (a : ℕ → ℕ) :
    PowerSeries.constantCoeff (↑(witnessPolynomial (R := R) N a) : PowerSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    witnessPolynomial, Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.zero_lt_succ N)]
  simp

private def realWitness (N : ℕ) (a : ℕ → ℕ) : PowerSeries ℝ :=
  PowerSeries.map (Int.castRingHom ℝ) ↑(witnessPolynomial (R := ℤ) N a)

private theorem mapped_witness_coeff {R : Type*} [Semiring R] [DecidableEq R]
    (f : R →+* ℝ) (N : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    coeff (PowerSeries.map f (↑(witnessPolynomial (R := R) N a) : PowerSeries R)) k =
      if k < N then (a k : ℝ) else 0 := by
  rw [coeff, PowerSeries.coeff_map, Polynomial.coeff_coe, witnessPolynomial]
  split_ifs with h
  · rw [Polynomial.ofFn_coeff_eq_val_of_lt _ (by omega : k + 1 < N + 1)]
    simp
  · rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega : N + 1 ≤ k + 1), map_zero]

private theorem witness_coeff (N : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    coeff (realWitness N a) k = if k < N then (a k : ℝ) else 0 :=
  mapped_witness_coeff _ N a k

private theorem rational_witness_map (N : ℕ) (a : ℕ → ℕ) :
    PowerSeries.map (Rat.castHom ℝ) ↑(witnessPolynomial (R := ℚ) N a) =
      realWitness N a := by
  ext k
  cases k with
  | zero =>
    simp only [realWitness, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      witness_constant, map_one]
  | succ k =>
    change coeff (PowerSeries.map (Rat.castHom ℝ) ↑(witnessPolynomial (R := ℚ) N a)) k =
      coeff (realWitness N a) k
    rw [mapped_witness_coeff, witness_coeff]

private theorem witnessDomain {N : ℕ} (hN : 0 < N) {a : ℕ → ℕ} (ha : a 0 ≠ 0) :
    ∀ n, denominator (realWitness N a) n ≠ 0 :=
  (defined_iff _).2 (by simpa [witness_coeff, hN] using ha)

private theorem witness_row_zero_of_ge {N : ℕ} (hN : 2 ≤ N) (a : ℕ → ℕ)
    (h : ∀ n, denominator (realWitness N a) n ≠ 0) {n : ℕ} (hn : N ≤ n) :
    row (realWitness N a) n (h n) = 0 := by
  rw [row_diag _ (by omega), witness_coeff, ite_eq_right (by omega), abs_zero, zero_div]

private theorem witness_finite {N : ℕ} (hN : 2 ≤ N) (a : ℕ → ℕ)
    (h : ∀ n, denominator (realWitness N a) n ≠ 0) :
    Summable (fun n ↦ row (realWitness N a) n (h n)) ∧
    corr (realWitness N a) h = ∑ n ∈ range N, row (realWitness N a) n (h n) := by
  have hz : ∀ n ∉ range N, row (realWitness N a) n (h n) = 0 := by
    intro n hn
    exact witness_row_zero_of_ge hN a h (by simpa using hn)
  exact ⟨summable_of_ne_finset_zero hz, tsum_eq_sum hz⟩

private theorem witness_mem_both {N : ℕ} (hN : 2 ≤ N) (a : ℕ → ℕ)
    (h : ∀ n, denominator (realWitness N a) n ≠ 0) :
    corr (realWitness N a) h ∈ rationalValues ∩ integerValues := by
  have hw : FiniteValue (realWitness N a) (corr (realWitness N a) h) :=
    ⟨h, (witness_finite hN a h).1, rfl⟩
  constructor
  · change ∃ C : PowerSeries ℚ, PowerSeries.constantCoeff C ≠ 0 ∧
      FiniteValue (PowerSeries.map (Rat.castHom ℝ) C) (corr (realWitness N a) h)
    refine ⟨(witnessPolynomial (R := ℚ) N a).toPowerSeries, ?_, ?_⟩
    · rw [witness_constant]
      exact one_ne_zero
    · rw [rational_witness_map]
      exact hw
  · change ∃ C : PowerSeries ℤ, PowerSeries.constantCoeff C = 1 ∧
      FiniteValue (PowerSeries.map (Int.castRingHom ℝ) C) (corr (realWitness N a) h)
    exact ⟨(witnessPolynomial (R := ℤ) N a).toPowerSeries, witness_constant N a, hw⟩

private def quadraticCoeffs (T : ℕ) (n : ℕ) : ℕ := if n = 0 then 1 else T

private def quadraticValue (T : ℕ) : ℝ :=
  corr (realWitness 2 (quadraticCoeffs T)) (witnessDomain (by decide) (by simp [quadraticCoeffs]))

private theorem quadratic_value (T : ℕ) :
    quadraticValue T = 1 + (2 + (T : ℝ)) /
      (2 * Real.sqrt 5 * Real.sqrt (1 + (T : ℝ) ^ 2)) := by
  unfold quadraticValue
  rw [(witness_finite (by decide) _ _).2]
  rw [sum_range_succ, sum_range_succ, sum_range_zero, zero_add, row_zero, row_one]
  norm_num [witness_coeff, quadraticCoeffs, abs_of_nonneg]

private theorem quadratic_mem_both (T : ℕ) : quadraticValue T ∈ rationalValues ∩ integerValues :=
  witness_mem_both (by decide) _ _

private theorem quadratic_bound {T : ℕ} (hT : 0 < T) :
    quadraticValue T ≤ threshold + 1 / (Real.sqrt 5 * (T : ℝ)) := by
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  have h₅ : 0 < Real.sqrt (5 : ℝ) := by positivity
  have hnorm : (T : ℝ) ≤ Real.sqrt (1 + (T : ℝ) ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith)
  rw [quadratic_value, threshold]
  have hfrac := div_le_div_of_nonneg_left (show 0 ≤ 2 + (T : ℝ) by positivity)
    (show 0 < 2 * Real.sqrt 5 * (T : ℝ) by positivity)
    (mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ 2 * Real.sqrt 5))
  refine (add_le_add_right hfrac 1).trans_eq ?_
  field_simp
  ring

private theorem quadratic_tendsto : Tendsto quadraticValue atTop (𝓝 threshold) := by
  have hconst : Tendsto (fun _ : ℕ ↦ threshold) atTop (𝓝 threshold) :=
    tendsto_const_nhds
  have herr : Tendsto (fun T : ℕ ↦ 1 / (Real.sqrt 5 * (T : ℝ))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_mul_eq_div_div] using
      tendsto_const_div_atTop_nhds_zero_nat (1 / Real.sqrt 5)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hconst
    (show Tendsto (fun T : ℕ ↦ threshold + 1 / (Real.sqrt 5 * (T : ℝ)))
      atTop (𝓝 threshold) by simpa using hconst.add herr)
  · refine Eventually.of_forall fun T ↦ ?_
    exact (threshold_lt_corr _ (witness_finite (by decide) _ _).1).le
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with T hT
    exact quadratic_bound hT

private def geometricCoeffs (n : ℕ) : ℕ := 2 ^ n

private theorem geometric_prefixSq {N n : ℕ} (hn : n < N) :
    prefixSq (realWitness N geometricCoeffs) n = ((4 : ℝ) ^ (n + 1) - 1) / 3 := by
  have hsum : prefixSq (realWitness N geometricCoeffs) n =
      ∑ k ∈ range (n + 1), (4 : ℝ) ^ k := by
    apply sum_congr rfl
    intro k hk
    have hkN : k < N := by
      have := mem_range.mp hk
      omega
    rw [witness_coeff, ite_eq_left hkN]
    simp only [geometricCoeffs, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [hsum, eq_div_iff (by norm_num : (3 : ℝ) ≠ 0)]
  convert geom_sum_mul (4 : ℝ) (n + 1) using 1
  norm_num

private theorem geometric_row_bound {N n : ℕ} (hn : n < N) (h₂ : 2 ≤ n)
    (h : ∀ k, denominator (realWitness N geometricCoeffs) k ≠ 0) :
    Real.sqrt 3 / 2 * (1 / ((n : ℝ) + 1)) ≤ row (realWitness N geometricCoeffs) n (h n) := by
  have hnorm := prefixSq_pos ((defined_iff _).1 h) n
  have hσ : 0 < Real.sqrt (prefixSq (realWitness N geometricCoeffs) n) :=
    Real.sqrt_pos.2 hnorm
  have hpow : 0 < (2 : ℝ) ^ n := by positivity
  have hroot : Real.sqrt 3 * Real.sqrt (prefixSq (realWitness N geometricCoeffs) n) ≤
      2 * (2 : ℝ) ^ n := by
    rw [← Real.sqrt_mul (by norm_num : 0 ≤ (3 : ℝ))]
    apply (Real.sqrt_le_left (by positivity)).2
    rw [geometric_prefixSq hn, pow_succ]
    have hp : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    rw [hp]
    linarith
  rw [row_diag _ (by omega), witness_coeff, ite_eq_left hn]
  simp only [geometricCoeffs, Nat.cast_pow, Nat.cast_ofNat, abs_of_pos hpow]
  have hn' : 0 < (n : ℝ) + 1 := by positivity
  apply (le_div_iff₀ (mul_pos hn' hσ)).2
  calc
    (Real.sqrt 3 / 2 * (1 / ((n : ℝ) + 1))) *
        (((n : ℝ) + 1) * Real.sqrt (prefixSq (realWitness N geometricCoeffs) n)) =
        Real.sqrt 3 * Real.sqrt (prefixSq (realWitness N geometricCoeffs) n) / 2 := by
      field_simp
    _ ≤ (2 : ℝ) ^ n := (div_le_iff₀ (by norm_num)).2 (by linarith)

private def geometricValue (M : ℕ) : ℝ :=
  corr (realWitness (2 + M) geometricCoeffs)
    (witnessDomain (by omega) (by simp [geometricCoeffs]))

private theorem geometric_mem_both (M : ℕ) : geometricValue M ∈ rationalValues ∩ integerValues :=
  witness_mem_both (by omega) _ _

private theorem geometric_partial_sum_bound (M : ℕ) :
    Real.sqrt 3 / 2 *
      ((∑ i ∈ range (2 + M), (1 / ((i : ℝ) + 1))) -
        ∑ i ∈ range 2, (1 / ((i : ℝ) + 1))) ≤ geometricValue M := by
  let C := realWitness (2 + M) geometricCoeffs
  have h : ∀ n, denominator C n ≠ 0 :=
    witnessDomain (by omega) (by simp [geometricCoeffs])
  change _ ≤ corr C h
  rw [sum_range_add, add_sub_cancel_left, mul_sum]
  have hsum := (witness_finite (by omega : 2 ≤ 2 + M) geometricCoeffs h).1
  refine le_trans (sum_le_sum (g := fun i ↦ row C (2 + i) (h (2 + i))) ?_) ?_
  · intro i hi
    exact geometric_row_bound (by have := mem_range.mp hi; omega) (by omega) h
  · have hle : (∑ n ∈ range (2 + M), row C n (h n)) ≤ corr C h :=
      hsum.sum_le_tsum _ (fun n _ ↦ row_nonneg C n (h n))
    rw [sum_range_add] at hle
    exact le_trans (le_add_of_nonneg_left (sum_nonneg fun n _ ↦ row_nonneg C n (h n))) hle

private theorem geometric_unbounded (x : ℝ) : ∃ M : ℕ, x < geometricValue M := by
  let κ : ℝ := Real.sqrt 3 / 2
  have hκ : 0 < κ := by dsimp [κ]; positivity
  let b : ℝ := ∑ i ∈ range 2, (1 / ((i : ℝ) + 1))
  have he := (Filter.tendsto_atTop.1 Real.tendsto_sum_range_one_div_nat_succ_atTop)
    ((x + 1) / κ + b)
  obtain ⟨N, hN⟩ := (Filter.eventually_atTop.1 he)
  refine ⟨N, lt_of_lt_of_le ?_ (geometric_partial_sum_bound N)⟩
  have hc := hN (2 + N) (by omega)
  have hdiv : (x + 1) / κ ≤ (∑ i ∈ range (2 + N), (1 / ((i : ℝ) + 1))) - b := by
    linarith
  have hb := (div_le_iff₀ hκ).1 hdiv
  change x < κ * _
  linarith

/-- The extremal assertions for the two coefficient classes in Question 5.86. -/
def Endpoint (values : Set ℝ) : Prop :=
  (∀ x ∈ values, threshold < x) ∧
  IsGLB values threshold ∧ sInf values = threshold ∧
  (∀ x : ℝ, ∃ y ∈ values, x < y) ∧
  (¬ ∃ x, IsLeast values x) ∧ (¬ ∃ x, IsGreatest values x)

private theorem endpoint_of_witnesses (values : Set ℝ)
    (lower : ∀ x ∈ values, threshold < x)
    (quadratic : ∀ T, quadraticValue T ∈ values)
    (geometric : ∀ M, geometricValue M ∈ values) : Endpoint values := by
  have hglb : IsGLB values threshold := by
    refine ⟨fun x hx ↦ (lower x hx).le, ?_⟩
    intro x hx
    by_contra! h
    obtain ⟨T, hT⟩ := (quadratic_tendsto.eventually_lt_const h).exists
    exact (not_lt_of_ge (hx (quadratic T))) hT
  have hunbounded : ∀ x : ℝ, ∃ y ∈ values, x < y := by
    intro x
    obtain ⟨M, hM⟩ := geometric_unbounded x
    exact ⟨_, geometric M, hM⟩
  refine ⟨lower, hglb, hglb.csInf_eq ⟨_, quadratic 0⟩,
    hunbounded, ?_, ?_⟩
  · rintro ⟨x, hx, hxlower⟩
    exact (not_le_of_gt (lower x hx)) (hglb.2 hxlower)
  · rintro ⟨x, _, hxupper⟩
    obtain ⟨y, hy, hxy⟩ := hunbounded x
    exact (not_le_of_gt hxy) (hxupper hy)

private theorem question_5_86 :
    Endpoint rationalValues ∧ Endpoint integerValues := by
  refine ⟨endpoint_of_witnesses _ ?_ (fun T ↦ (quadratic_mem_both T).1)
      (fun M ↦ (geometric_mem_both M).1),
    endpoint_of_witnesses _ ?_ (fun T ↦ (quadratic_mem_both T).2)
      (fun M ↦ (geometric_mem_both M).2)⟩
  all_goals
    rintro x ⟨C, _, h, hs, rfl⟩
    exact threshold_lt_corr h hs


private theorem sum_from_one (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Icc 1 (n + 1), f k) = ∑ k ∈ range (n + 1), f (k + 1) := by
  let e : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  have hmap : (range (n + 1)).map e = Icc 1 (n + 1) := by
    ext k
    simp only [Finset.mem_map, mem_range, mem_Icc]
    change (∃ j, j < n + 1 ∧ j + 1 = k) ↔ 1 ≤ k ∧ k ≤ n + 1
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · rintro ⟨hk, hkn⟩
      exact ⟨k - 1, by omega, by omega⟩
  rw [← hmap, sum_map]
  rfl

/-- The one-based denominator in the printed Equation (1), including the row weight. -/
def paperDenominator (C : PowerSeries ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * Real.sqrt
    ((∑ k ∈ Icc 1 n, PowerSeries.coeff k C ^ 2) *
      ∑ k ∈ Icc 1 n, kernel (-2 : ℝ) (n - 1) (k - 1) ^ 2)

private theorem paper_denominator_succ (C : PowerSeries ℝ) (n : ℕ) :
    paperDenominator C (n + 1) = denominator C n := by
  simp only [paperDenominator, sum_from_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rfl

private theorem paper_defined_iff (C : PowerSeries ℝ) :
    (∀ n, paperDenominator C (n + 1) ≠ 0) ↔ PowerSeries.coeff 1 C ≠ 0 := by
  simp only [paper_denominator_succ]
  exact defined_iff C

/-- The one-based row quotient in Equation (1), on its domain. -/
def paperRow (C : PowerSeries ℝ) (n : ℕ) (_ : paperDenominator C n ≠ 0) : ℝ :=
  (∑ k ∈ Icc 1 n, |PowerSeries.coeff k C * kernel (-2 : ℝ) (n - 1) (k - 1)|) /
    paperDenominator C n

private theorem paper_row_succ (C : PowerSeries ℝ) (n : ℕ)
    (h : paperDenominator C (n + 1) ≠ 0) :
    paperRow C (n + 1) h = row C n (paper_denominator_succ C n ▸ h) := by
  simp only [paperRow, row, numerator, paper_denominator_succ, sum_from_one, Nat.add_sub_cancel]
  rfl

/-- A real limit of all partial sums of the original, one-based row quotients. -/
def PaperFiniteValue (C : PowerSeries ℝ) (x : ℝ) : Prop :=
  ∃ h : ∀ n, paperDenominator C (n + 1) ≠ 0,
    Tendsto (fun N ↦ ∑ n ∈ range N, paperRow C (n + 1) (h n)) atTop (𝓝 x)

private theorem finiteValue_iff_paper (C : PowerSeries ℝ) (x : ℝ) :
    FiniteValue C x ↔ PaperFiniteValue C x := by
  constructor
  · rintro ⟨h, hs, rfl⟩
    refine ⟨fun n ↦ (paper_denominator_succ C n).symm ▸ h n, ?_⟩
    simp only [paper_row_succ]
    exact hs.hasSum.tendsto_sum_nat
  · rintro ⟨h, ht⟩
    let h' : ∀ n, denominator C n ≠ 0 :=
      (defined_iff C).2 ((paper_defined_iff C).1 h)
    have hs : HasSum (fun n ↦ row C n (h' n)) x :=
      (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ row_nonneg C n (h' n)) x).2 (by
        simpa only [paper_row_succ] using ht)
    exact ⟨h', hs.summable, hs.tsum_eq⟩

/-- The endpoint for Equation (1) and the original coefficient classes. -/
theorem question_5_86_original :
    Endpoint {x : ℝ | ∃ C : PowerSeries ℚ, PowerSeries.constantCoeff C ≠ 0 ∧
      PaperFiniteValue (PowerSeries.map (Rat.castHom ℝ) C) x} ∧
    Endpoint {x : ℝ | ∃ C : PowerSeries ℤ, PowerSeries.constantCoeff C = 1 ∧
      PaperFiniteValue (PowerSeries.map (Int.castRingHom ℝ) C) x} := by
  simpa only [rationalValues, integerValues, finiteValue_iff_paper] using question_5_86

end
end SchmidtCorr
