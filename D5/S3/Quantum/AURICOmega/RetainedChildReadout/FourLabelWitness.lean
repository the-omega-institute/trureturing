/- GID: D5/S3/Quantum/AURICOmega/RetainedChildReadout/FourLabelWitness
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/RetainedChildReadout/FourLabelWitness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/AURICOmega/RetainedChildReadout/FourLabelWitness.claim; result=D5/S3/Quantum/AURICOmega/RetainedChildReadout/FourLabelWitness.result; claim=D5/S3/Quantum/AURICOmega/RetainedChildReadout/FourLabelWitness.claim
   digest: A rational four-label cell table has a complex one-level realization and no real one-level realization. -/

import D5.S3.Quantum.AURICOmega.RetainedChildReadout.DensityReading
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Star.Real

open Matrix
open scoped BigOperators ComplexOrder

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout

private def rawFourRows : Matrix (Fin 4) (Fin 2) ℂ :=
  !![1,0; 0,1; 1,1; 1,Complex.I]

private def fourRows : Matrix (Fin 4 × Fin 1) (Fin 2) ℂ :=
  rawFourRows.submatrix Prod.fst id

private noncomputable def fourDensity : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℂ :=
  (1/6:ℝ) • (fourRows * fourRowsᴴ)

def fourTableNumerator : Matrix (Fin 4) (Fin 4) ℕ :=
  !![1,0,1,1; 0,1,1,1; 1,1,4,2; 1,1,2,4]

noncomputable def fourTable (i j : Fin 4) : ℝ := (fourTableNumerator i j : ℝ)/22

private theorem four_entries (i j : Fin 4) :
    frobeniusSquare (block fourDensity i j) = (fourTableNumerator i j : ℝ) / 36 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [frobeniusSquare, block, fourDensity, fourRows, rawFourRows, fourTableNumerator,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, Complex.normSq_apply,
      Complex.real_smul, Complex.star_def, Complex.mul_re, Complex.mul_im]

/-- The four-label rational table is physically realized by a complex
single-child state with a nontrivial relative phase. -/
theorem complex_four_label_realization : DensityAttainable (H := Fin 1) fourTable := by
  have h : fourDensity.PosSemidef := (posSemidef_self_mul_conjTranspose fourRows).smul (by norm_num)
  have tr : trace fourDensity = 1 := by
    apply Complex.ext <;>
      norm_num [Matrix.trace,Matrix.diag, fourDensity, fourRows, rawFourRows,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_succ, Complex.real_smul, Complex.re_sum, Complex.im_sum,
        Complex.star_def, Complex.mul_re, Complex.mul_im]
  have en : frobeniusSquare fourDensity = 22/36 := by
    rw [← squared_blocks_total]
    simp_rw [four_entries]
    norm_num [fourTableNumerator,Fin.sum_univ_succ]
  refine ⟨fourDensity,h,tr,?_⟩
  intro i j
  have denom : (trace (fourDensity * fourDensity)).re = frobeniusSquare fourDensity := by
    simpa only [h.isHermitian.eq] using frobenius_trace fourDensity
  rw [densityReading, denom, en, four_entries, fourTable]
  ring

end D5.S3.Quantum.AURICOmega.RetainedChildReadout

open Matrix
open scoped BigOperators

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout

private theorem no_real_square_witness (Y : Matrix (Fin 4) (Fin 4) ℝ) (psd : Y.PosSemidef)
    (invariant : ∀ i j, Y i j ^ 2 = fourTableNumerator i j) : False := by
  have symm (i j : Fin 4) : Y j i = Y i j := congrFun (congrFun psd.isHermitian i) j
  have Y00 : Y 0 0 = 1 := by
    have p := psd.diag_nonneg (i := (0:Fin 4))
    have e := invariant 0 0
    norm_num [fourTableNumerator] at e
    rcases e with e | e
    · exact e
    · linarith
  have Y11 : Y 1 1 = 1 := by
    have p := psd.diag_nonneg (i := (1:Fin 4))
    have e := invariant 1 1
    norm_num [fourTableNumerator] at e
    rcases e with e | e
    · exact e
    · linarith
  have Y22 : Y 2 2 = 2 := by
    have p := psd.diag_nonneg (i := (2:Fin 4))
    have e := invariant 2 2
    norm_num [fourTableNumerator] at e
    nlinarith [sq_nonneg (Y 2 2 - 2)]
  have Y33 : Y 3 3 = 2 := by
    have p := psd.diag_nonneg (i := (3:Fin 4))
    have e := invariant 3 3
    norm_num [fourTableNumerator] at e
    nlinarith [sq_nonneg (Y 3 3 - 2)]
  have Y01 : Y 0 1 = 0 := by simpa [fourTableNumerator] using invariant 0 1
  let a := Y 0 2
  let b := Y 0 3
  let c := Y 1 2
  let d := Y 1 3
  let e := Y 2 3
  have a2 : a^2 = 1 := by simpa [a, fourTableNumerator] using invariant 0 2
  have b2 : b^2 = 1 := by simpa [b, fourTableNumerator] using invariant 0 3
  have c2 : c^2 = 1 := by simpa [c, fourTableNumerator] using invariant 1 2
  have d2 : d^2 = 1 := by simpa [d, fourTableNumerator] using invariant 1 3
  have e2 : e^2 = 2 := by simpa [e, fourTableNumerator] using invariant 2 3
  let u (t : ℝ) : Fin 4 → ℝ := ![-(a+t*b), -(c+t*d), 1, t]
  have eq (t : ℝ) :
      0 ≤ (2-a^2-c^2) + t^2*(2-b^2-d^2) + 2*t*(e-a*b-c*d) := by
    have h := psd.dotProduct_mulVec_nonneg (u t)
    change 0 ≤ u t ⬝ᵥ (Y *ᵥ u t) at h
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, u, Matrix.cons_val] at h
    norm_num only [Y00,Y11,Y22,Y33,Y01,symm 0 1,symm 0 2,symm 0 3,symm 1 2,symm 1 3,symm 2 3] at h
    change 0 ≤ _ at h
    convert h using 1
    dsimp only [a,b,c,d,e]
    ring
  have plus := eq 1
  have minus := eq (-1)
  have formula : e = a*b+c*d := by nlinarith only [plus, minus, a2, b2, c2, d2]
  have product_zero : a*b*c*d = 0 := by
    calc
      _ = ((a*b+c*d)^2 - (a*b)^2 - (c*d)^2)/2 := by ring
      _ = 0 := by rw [← formula, e2, mul_pow, mul_pow, a2,b2,c2,d2]; norm_num
  have nz (x : ℝ) (unit : x^2 = 1) : x ≠ 0 := by rintro rfl; norm_num at unit
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz a a2) (nz b b2)) (nz c c2)) (nz d d2)) product_zero

/-- Real one-level positive semidefinite states cannot produce the rational
four-label table even when their entries are arbitrary real numbers. -/
theorem real_four_label_obstruction (Y : Matrix (Fin 4) (Fin 4) ℝ) (psd : Y.PosSemidef)
    (read : ∀ i j, Y i j ^ 2 / trace (Y*Y) = fourTable i j) : False := by
  let S := trace (Y*Y)
  have S0 : S ≠ 0 := by
    intro hz
    have v := read 0 0
    change _ / S = _ at v
    rw [hz] at v
    norm_num [fourTable,fourTableNumerator] at v
  have entry (i j : Fin 4) : Y i j ^ 2 = (fourTableNumerator i j : ℝ)/22 * S :=
    (div_eq_iff S0).mp (read i j)
  have Spos : 0 < S := by
    have h := entry 0 0
    norm_num [fourTableNumerator] at h
    have nonneg : 0 ≤ S := by nlinarith [sq_nonneg (Y 0 0)]
    exact lt_of_le_of_ne nonneg (Ne.symm S0)
  let α := (Real.sqrt (S/22))⁻¹
  have α0 : 0 ≤ α := by unfold α; positivity
  have sq : α^2 = 22/S := by
    unfold α
    rw [inv_pow, Real.sq_sqrt (by positivity)]
    field_simp
  apply no_real_square_witness (α • Y) (psd.smul α0)
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow]
  rw [sq, entry i j]
  field_simp

/-- Every table attainable at one complex child level would be attainable at one real child level. -/
def claim : Prop :=
  ∀ p : Fin 4 → Fin 4 → ℝ, DensityAttainable (H := Fin 1) p →
    ∃ Y : Matrix (Fin 4) (Fin 4) ℝ, Y.PosSemidef ∧
      ∀ i j, (Y i j)^2 / trace (Y*Y) = p i j

/-- Four labels refute the one-level inclusion, witnessed by the exact rational table. -/
theorem result : ¬ claim := by
  intro inclusion
  obtain ⟨Y, positive, reading⟩ := inclusion fourTable complex_four_label_realization
  exact real_four_label_obstruction Y positive reading

end D5.S3.Quantum.AURICOmega.RetainedChildReadout
