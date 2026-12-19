/- GID: D5/S3/Analytic/Fourier/HilbertGramRatio
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/HilbertGramRatio
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: Mixed monomial Gram determinants have an exact positive normalization by the Hilbert determinant. -/

import D5.S3.Arith.Lattices.HilbertSmith.CauchyDeterminant
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-! # Normalized mixed monomial Gram determinants on the unit interval -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.Fourier.HilbertGramRatio

open Finset
open scoped BigOperators
open D5.S3.Arith.Lattices.HilbertSmith.CauchyDeterminant

/-- The matrix of unit-interval monomial pairings for the two exponent lists. -/
noncomputable def gram {n : ℕ} (b c : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  cauchyMatrix (fun i => (b i : ℝ)) (fun j => (c j : ℝ) + 1)

/-- The mixed Gram determinant relative to the consecutive-exponent Hilbert determinant. -/
noncomputable def normalizedGram {n : ℕ} (b : Fin n → ℕ) : ℝ :=
  (gram b Fin.val).det / (gram (n := n) Fin.val Fin.val).det

private theorem differences_pos {n : ℕ} {b : Fin n → ℕ} (hb : StrictMono b) :
    0 < orderedDifferences (fun i => (b i : ℝ)) :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ hj =>
    sub_pos.mpr (Nat.cast_lt.mpr (hb (Finset.mem_Ioi.mp hj)))

private theorem denominator_pos {n : ℕ} (b c : Fin n → ℕ) :
    0 < cauchyDenominator (fun i => (b i : ℝ)) (fun j => (c j : ℝ) + 1) :=
  Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg (b i)) (by positivity : 0 < (c j : ℝ) + 1)

/-- Normalize by the Gram determinant of the consecutive exponents. The fixed column
Vandermonde cancels, leaving the relative row gaps and the relative pairing denominators. -/
theorem normalized_gram_ratio {n : ℕ} (b : Fin n → ℕ) (hb : StrictMono b) :
    let r := normalizedGram b
    0 < r ∧
    r =
      (∏ i : Fin n, ∏ j ∈ Ioi i, ((b j : ℝ) - b i) / ((j.val : ℝ) - i.val)) *
      (∏ i : Fin n, ∏ j : Fin n, ((i.val : ℝ) + (j.val + 1)) / ((b i : ℝ) + (j.val + 1))) ∧
    (b = Fin.val → r = 1) := by
  have hbase : StrictMono (Fin.val : Fin n → ℕ) := fun _ _ hij => hij
  have hy : orderedDifferences (fun j : Fin n => (j.val : ℝ) + 1) =
      orderedDifferences (fun j : Fin n => (j.val : ℝ)) := by
    simp only [orderedDifferences, add_sub_add_right_eq_sub]
  have hbpos := differences_pos hb
  have hvpos := differences_pos hbase
  have hdb := denominator_pos b (Fin.val : Fin n → ℕ)
  have hdv := denominator_pos (Fin.val : Fin n → ℕ) Fin.val
  have hdet (a : Fin n → ℕ) : (gram a Fin.val).det =
      orderedDifferences (fun i => (a i : ℝ)) * orderedDifferences (fun i : Fin n => (i.val : ℝ)) /
        cauchyDenominator (fun i => (a i : ℝ)) (fun j => (j.val : ℝ) + 1) := by
    unfold gram
    rw [det_cauchyMatrix _ _ (fun _ _ => by positivity), hy]
  have hbasepos : 0 < (gram (n := n) Fin.val Fin.val).det := by
    rw [hdet]
    exact div_pos (mul_pos hvpos hvpos) hdv
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold normalizedGram
    rw [hdet b]
    exact div_pos (div_pos (mul_pos hbpos hvpos) hdb) hbasepos
  · unfold normalizedGram
    rw [hdet b, hdet Fin.val]
    simp_rw [Finset.prod_div_distrib]
    change _ = (orderedDifferences (fun i => (b i : ℝ)) /
        orderedDifferences (fun i : Fin n => (i.val : ℝ))) *
      (cauchyDenominator (fun i : Fin n => (i.val : ℝ)) (fun j => (j.val : ℝ) + 1) /
        cauchyDenominator (fun i => (b i : ℝ)) (fun j => (j.val : ℝ) + 1))
    field_simp [hvpos.ne', hdb.ne', hdv.ne']
  · rintro rfl
    exact div_self hbasepos.ne'

end D5.S3.Analytic.Fourier.HilbertGramRatio
