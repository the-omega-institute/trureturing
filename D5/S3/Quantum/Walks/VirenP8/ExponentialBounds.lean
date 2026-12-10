/- GID: D5/S3/Quantum/Walks/VirenP8/ExponentialBounds
   generality: I
   mirror-B: none(waiver:included-in-viren-p8-support-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Exponential]
   utility: none
   digest: Norm estimates for truncated exponentials and rounded matrix squaring. -/

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

set_option autoImplicit false

open NormedSpace Finset

namespace D5.S3.Quantum.Walks.VirenP8.ExponentialBounds

theorem tail12 {B : Type*} [NormedRing B] [NormOneClass B]
    [NormedAlgebra ℝ B] [CompleteSpace B] (x : B) (q : ℝ) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) (hx : ‖x‖ ≤ q) :
    ‖NormedSpace.exp x - ∑ n ∈ range 13, (n.factorial : ℝ)⁻¹ • x^n‖ ≤
      q^13 * ((14 : ℝ) / (Nat.factorial 13 * 13)) := by
  let f : ℕ → B := fun n => (n.factorial : ℝ)⁻¹ • x^n
  let g : ℕ → ℝ := fun n => (n.factorial : ℝ)⁻¹ * q^n
  have hf : Summable f := NormedSpace.expSeries_summable' x
  have hfn : Summable (fun n => ‖f n‖) := NormedSpace.norm_expSeries_summable' x
  have hg : Summable g := by
    simpa [g, smul_eq_mul] using (NormedSpace.expSeries_summable' (𝕂 := ℝ) q)
  have hft := hf.sum_add_tsum_nat_add 13
  have hgt := hg.sum_add_tsum_nat_add 13
  have hfexp : NormedSpace.exp x = ∑' n, f n := congrFun (NormedSpace.exp_eq_tsum ℝ) x
  have hgexp : Real.exp q = ∑' n, g n := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [g, smul_eq_mul] using congrFun (NormedSpace.exp_eq_tsum ℝ) q
  change ‖NormedSpace.exp x - ∑ n ∈ range 13, f n‖ ≤ _
  rw [hfexp, ← hft, add_sub_cancel_left]
  calc
    ‖∑' n, f (n + 13)‖ ≤ ∑' n, ‖f (n + 13)‖ :=
      norm_tsum_le_tsum_norm ((summable_nat_add_iff 13).2 hfn)
    _ ≤ ∑' n, g (n + 13) := by
      apply Summable.tsum_le_tsum _ ((summable_nat_add_iff 13).2 hfn)
        ((summable_nat_add_iff 13).2 hg)
      intro n
      dsimp [f, g]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
      exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)
    _ = Real.exp q - ∑ n ∈ range 13, g n := by rw [hgexp, ← hgt, add_sub_cancel_left]
    _ ≤ |Real.exp q - ∑ n ∈ range 13, g n| := le_abs_self _
    _ ≤ _ := by
      have h := Real.exp_bound (x := q) (n := 13) (by simpa [abs_of_nonneg hq] using hq1) (by decide)
      simpa [g, abs_of_nonneg hq, div_eq_mul_inv, mul_comm] using h

theorem square_error {B : Type*} [NormedRing B] (x y : B) (e : ℝ)
    (h : ‖x-y‖ ≤ e) :
    ‖x*x-y*y‖ ≤ e * (2 * ‖y‖ + e) := by
  have hx : ‖x‖ ≤ ‖y‖ + e := by
    calc
      ‖x‖ = ‖(x-y)+y‖ := by rw [sub_add_cancel]
      _ ≤ ‖x-y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have he : 0 ≤ e := (norm_nonneg _).trans h
  calc
    ‖x*x-y*y‖ = ‖(x-y)*x+y*(x-y)‖ := by
      congr 1
      noncomm_ring
    _ ≤ ‖(x-y)*x‖ + ‖y*(x-y)‖ := norm_add_le _ _
    _ ≤ ‖x-y‖*‖x‖ + ‖y‖*‖x-y‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ e*(‖y‖+e)+‖y‖*e := by gcongr
    _ = _ := by ring

end D5.S3.Quantum.Walks.VirenP8.ExponentialBounds

namespace D5.S3.Quantum.Walks.VirenP8.ExponentialBounds

open Matrix NormedSpace
open scoped Matrix.Norms.Operator BigOperators

abbrev IZ (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
abbrev RM (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def scale : ℤ := 1000000000000
def inputScale : ℤ := 25600
def numeratorScale : ℤ := inputScale ^ 12 * (Nat.factorial 12 : ℤ)

theorem scale_pos : (0 : ℤ) < scale := by decide
theorem numeratorScale_pos : (0 : ℤ) < numeratorScale := by decide

def castMatrix {n : ℕ} (A : IZ n) : RM n :=
  (Int.castRingHom ℝ).mapMatrix A

noncomputable def scaled {n : ℕ} (d : ℤ) (A : IZ n) : RM n :=
  (d : ℝ)⁻¹ • castMatrix A

@[simp] theorem castMatrix_apply {n : ℕ} (A : IZ n) (i j : Fin n) :
    castMatrix A i j = (A i j : ℝ) := rfl

@[simp] theorem scaled_apply {n : ℕ} (d : ℤ) (A : IZ n) (i j : Fin n) :
    scaled d A i j = (A i j : ℝ) / (d : ℝ) := by
  simp [scaled, div_eq_mul_inv, mul_comm]

private theorem row_bound {n : ℕ} {A : RM n} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ i, ∑ j, |A i j| ≤ x) : ‖A‖ ≤ x := by
  rw [linfty_opNorm_def]
  have hsup : (Finset.univ.sup fun i => ∑ j, ‖A i j‖₊) ≤ x.toNNReal :=
    Finset.sup_le fun i _ => by
      apply NNReal.coe_le_coe.mp
      simpa [Real.coe_toNNReal x hx] using h i
  simpa [Real.coe_toNNReal x hx] using (NNReal.coe_le_coe.mpr hsup)

theorem entry_bound {n : ℕ} {A : RM n} (i j : Fin n) : |A i j| ≤ ‖A‖ := by
  rw [linfty_opNorm_def]
  calc
    |A i j| ≤ ∑ k, |A i k| :=
      Finset.single_le_sum (fun k _ => abs_nonneg (A i k)) (Finset.mem_univ j)
    _ = ↑(∑ k, ‖A i k‖₊) := by simp
    _ ≤ _ := by exact_mod_cast (Finset.le_sup (f := fun v => ∑ k, ‖A v k‖₊) (Finset.mem_univ i))

theorem entrywise_norm {n : ℕ} {A : RM n} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i j, |A i j| ≤ e) : ‖A‖ ≤ n * e := by
  apply row_bound (by positivity)
  intro i
  exact (Finset.sum_le_sum fun j _ => h i j).trans_eq (by simp [nsmul_eq_mul])

def rowSum {n : ℕ} (A : IZ n) (i : Fin n) : ℕ :=
  (List.ofFn fun j : Fin n => (A i j).natAbs).sum

theorem scaled_norm {n : ℕ} {A : IZ n} {d : ℤ} (hd : 0 < d) (b : ℕ)
    (h : ∀ i, rowSum A i ≤ b) : ‖scaled d A‖ ≤ (b : ℝ) / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  apply row_bound (by positivity)
  intro i
  simp only [scaled_apply, abs_div, abs_of_pos hd', ← Finset.sum_div]
  apply (div_le_div_iff_of_pos_right hd').2
  have hc : ∀ j : Fin n, |(A i j : ℝ)| = ((A i j).natAbs : ℝ) := by
    intro j
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  simp only [hc, ← Nat.cast_sum]
  have hi := h i
  rw [rowSum, List.sum_ofFn] at hi
  exact_mod_cast hi

theorem scaled_mul {n : ℕ} (d e : ℤ) (A B : IZ n) :
    scaled d A * scaled e B = scaled (d * e) (A * B) := by
  simp only [scaled, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul, mul_inv,
    castMatrix, map_mul, mul_comm ((e : ℝ)⁻¹) ((d : ℝ)⁻¹)]

theorem scaled_residual {n : ℕ} {d : ℤ} (hd : 0 < d) (A B : IZ n) :
    1 - scaled d A * scaled d B =
      scaled (d * d) (Matrix.of fun i j => (if i = j then d * d else 0) - (A * B) i j) := by
  rw [scaled_mul]
  ext i j
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [Matrix.sub_apply, scaled_apply, scaled_apply, Matrix.one_apply]
  simp only [Matrix.of_apply, Int.cast_mul, Int.cast_sub]
  by_cases h : i = j <;> simp [h] <;> field_simp

private theorem div_round_error (x den : ℤ) (hd : 0 < den) :
    0 ≤ (x : ℝ) / den - (x / den : ℤ) ∧
      (x : ℝ) / den - (x / den : ℤ) < 1 := by
  have hd' : (0 : ℝ) < den := by exact_mod_cast hd
  have hm : (0 : ℝ) ≤ (x % den : ℤ) := by exact_mod_cast Int.emod_nonneg x hd.ne'
  have hl : ((x % den : ℤ) : ℝ) < den := by exact_mod_cast Int.emod_lt_of_pos x hd
  have h : ((x / den : ℤ) : ℝ) * den + (x % den : ℤ) = (x : ℝ) := by
    exact_mod_cast Int.ediv_mul_add_emod x den
  constructor
  · apply sub_nonneg.mpr
    apply (le_div_iff₀ hd').2
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hd']
    linarith

theorem scaled_round_entry {x y den : ℤ} (hd : 0 < den)
    (hy : y = (scale * x) / den) :
    |(x : ℝ) / den - (y : ℝ) / scale| ≤ 1 / (scale : ℝ) := by
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have hd' : (den : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h := div_round_error (scale * x) den hd
  push_cast at h
  -- The Euclidean quotient gives the lower endpoint for both signs of x.
  rw [← hy] at h
  have he : (x : ℝ) / den - (y : ℝ) / scale =
      (((scale : ℝ) * x) / den - y) / (scale : ℝ) := by field_simp
  rw [he, abs_div, abs_of_nonneg h.1, abs_of_pos hs]
  exact (div_le_div_iff_of_pos_right hs).2 h.2.le

theorem scaled_square_entry {x y : ℤ} (hy : y = x / scale) :
    |(x : ℝ) / ((scale : ℝ) * scale) - (y : ℝ) / scale| ≤ 1 / (scale : ℝ) := by
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have h := div_round_error x scale scale_pos
  rw [← hy] at h
  have he : (x : ℝ) / ((scale : ℝ) * scale) - (y : ℝ) / scale =
      ((x : ℝ) / scale - y) / (scale : ℝ) := by field_simp
  rw [he, abs_div, abs_of_nonneg h.1, abs_of_pos hs]
  exact (div_le_div_iff_of_pos_right hs).2 h.2.le

theorem round_matrix {A B : IZ 8} {d : ℤ} (hd : 0 < d)
    (h : ∀ i j, B i j = (scale * A i j) / d) :
    ‖scaled d A - scaled scale B‖ ≤ 8 / (scale : ℝ) := by
  convert entrywise_norm (one_div_nonneg.mpr (by exact_mod_cast scale_pos.le) : (0 : ℝ) ≤ 1 / (scale : ℝ)) (A := scaled d A - scaled scale B)
    (fun i j => by simpa only [Matrix.sub_apply, scaled_apply] using scaled_round_entry hd (h i j)) using 1
  norm_num
  ring

theorem square_round_matrix {A B : IZ 8} (h : ∀ i j, B i j = (A * A) i j / scale) :
    ‖scaled scale A * scaled scale A - scaled scale B‖ ≤ 8 / (scale : ℝ) := by
  rw [scaled_mul]
  convert entrywise_norm (one_div_nonneg.mpr (by exact_mod_cast scale_pos.le) : (0 : ℝ) ≤ 1 / (scale : ℝ))
    (A := scaled (scale * scale) (A * A) - scaled scale B)
    (fun i j => by simpa only [Matrix.sub_apply, scaled_apply, Int.cast_mul] using scaled_square_entry (h i j))
    using 1
  norm_num
  ring

end D5.S3.Quantum.Walks.VirenP8.ExponentialBounds
