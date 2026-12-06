/- GID: D5/S3/Geometry/Metric/DiskCentroid
   generality: G
   mirror-B: D5/B/S3/Geometry/Metric/DiskCentroid
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Balance, mathlib/module/Mathlib.Basic.Complex.BigOperators, mathlib/module/Mathlib.Analysis.Complex.Basic]
   utility: none
   digest: Sharp selected-chord bounds relative to the arithmetic centroid of disk tuples. -/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Selected chords and the arithmetic centroid, with multiplicities retained. -/

open scoped BigOperators ComplexConjugate

namespace D5.Geometry.DiskCentroid

/-- The complex quadratic expression associated with a selected pair. -/
noncomputable def spectralPair (x y : ℂ) : ℂ :=
  x * conj y - (((‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 : ℝ) : ℂ)

/-- The dimension-dependent optimal coefficient. -/
noncomputable def coefficient (n : ℕ) : ℝ :=
  if n ≤ 6 then (n : ℝ) ^ 2 / (4 * (n - 1))
  else 4 * (n - 2 : ℝ) ^ 2 / n ^ 2

private theorem projection_bound {ι : Type*} [Fintype ι]
    (y : ι → ℝ) (i j : ι) (hij : i ≠ j) {r : ℝ}
    (hy : ∀ k, |y k| ≤ r) (heq : y i = y j) :
    |Fintype.balance y i| ≤
      ((Fintype.card ι : ℝ) - 2) / Fintype.card ι * (r + |y i|) := by
  classical
  let s := (Finset.univ.erase i).erase j
  have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ _
  have hj : j ∈ (Finset.univ.erase i : Finset ι) := by simp [hij.symm]
  have hn : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hcard : (s.card : ℝ) = (Fintype.card ι : ℝ) - 2 := by
    have hnat : s.card + 2 = Fintype.card ι := by
      dsimp [s]
      rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi, Finset.card_univ]
      omega
    exact_mod_cast hnat
  have hsum : ∑ k, y k = 2 * y i + ∑ k ∈ s, y k := by
    have h₁ := Finset.sum_erase_add (s := Finset.univ) y hi
    have h₂ := Finset.sum_erase_add (s := Finset.univ.erase i) y hj
    dsimp [s]
    linarith
  have hs : |∑ k ∈ s, y k| ≤ ((Fintype.card ι : ℝ) - 2) * r := by
    calc
      |∑ k ∈ s, y k| ≤ ∑ k ∈ s, |y k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ s, r := Finset.sum_le_sum (fun k _ => hy k)
      _ = _ := by simp [hcard]
  have hn2 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 2 := by exact_mod_cast hn
  rw [Fintype.balance_apply, Fintype.expect_eq_sum_div_card, hsum]
  have hid : y i - (2 * y i + ∑ k ∈ s, y k) / Fintype.card ι =
      (((Fintype.card ι : ℝ) - 2) * y i - ∑ k ∈ s, y k) / Fintype.card ι := by
    field_simp
    <;> ring
  rw [hid, abs_div, abs_of_pos hn0]
  apply (div_le_iff₀ hn0).mpr
  calc
    |((Fintype.card ι : ℝ) - 2) * y i - ∑ k ∈ s, y k| ≤
        |((Fintype.card ι : ℝ) - 2) * y i| + |∑ k ∈ s, y k| := abs_sub _ _
    _ ≤ ((Fintype.card ι : ℝ) - 2) * |y i| +
        ((Fintype.card ι : ℝ) - 2) * r := by
      rw [abs_mul, abs_of_nonneg hn2]
      exact add_le_add_left hs _
    _ = _ := by field_simp; ring

private theorem pair_coordinates (x y : ℂ) (h : x.im = y.im) :
    ‖spectralPair x y‖ ^ 2 =
      ‖x - y‖ ^ 2 * (((x.re - y.re) / 2) ^ 2 + x.im ^ 2) := by
  simp only [spectralPair, Complex.sq_norm, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  rw [h]
  ring

end D5.Geometry.DiskCentroid
