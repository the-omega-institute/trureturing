/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPProjectiveVolume
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPProjectiveVolume
   mirror-E: none(waiver:exact-projective-polar-gram-proof)
   anchors: []
   utility: none
   digest: Uniform strict timelike margin and exact induced metric determinant for a clipped hyperideal affine cell. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.Tuple.Reflection

open scoped BigOperators
open Matrix

namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPProjectiveVolume
noncomputable section

def polar (G : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) (i : Fin 4) :=
  ∑ j, G i j * x j

def normSq (G : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :=
  ∑ j, x j * polar G x j

/-- The actual polar cuts force a uniform timelike margin in affine
barycentric coordinates. No angle, volume, or cell-realization assumption
is used in this compactness step. -/
theorem timelike_margin
    (G : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) (eps R : ℝ)
    (he : 0 < eps) (hR : 1 ≤ R) (hx : ∀ i, 0 ≤ x i) (hn : ∑ i, x i = 1)
    (diag : ∀ i, G i i = 1)
    (off : ∀ i j, i ≠ j → -R ≤ G i j ∧ G i j ≤ -(1+eps))
    (cut : ∀ i, polar G x i ≤ 0) :
    eps / (48*R) ≤ -normSq G x := by
  classical
  have Rpos : 0 < R := by linarith
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hiall : ∀ k, x k ≤ x i := fun k => hi k (Finset.mem_univ k)
  have hiquarter : (1:ℝ)/4 ≤ x i := by
    have hh := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin 4))) => hiall k)
    linarith only [show (1:ℝ) ≤ 4*x i by
      simpa [hn, Finset.sum_const, nsmul_eq_mul] using hh]
  have hne : (Finset.univ.erase i).Nonempty := by
    refine ⟨i+1, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    fin_cases i <;> decide
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.univ.erase i) x hne
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hcard : (Finset.univ.erase i).card = 3 := by simp
  have hsumoff : ∑ k ∈ Finset.univ.erase i, x k ≤ 3*x j := by
    calc
      _ ≤ ∑ _k ∈ Finset.univ.erase i, x j := Finset.sum_le_sum hmax
      _ = _ := by simp [hcard, nsmul_eq_mul]
  have hcuti := cut i
  rw [polar, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), diag, one_mul] at hcuti
  have hlower : -R*(∑ k ∈ Finset.univ.erase i, x k) ≤
      ∑ k ∈ Finset.univ.erase i, G i k * x k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k hk =>
      mul_le_mul_of_nonneg_right (off i k (Finset.mem_erase.mp hk).1.symm).1 (hx k))
  have hsmall : x i ≤ (3*R)*x j := by
    have hm := mul_le_mul_of_nonneg_left hsumoff Rpos.le
    linarith
  have hab : polar G x i + polar G x j ≤ -eps*(x i+x j) := by
    unfold polar
    rw [← Finset.sum_add_distrib]
    rw [← Finset.sum_erase_add (s := Finset.univ) (f := fun k => G i k*x k+G j k*x k) (Finset.mem_univ i)]
    rw [← Finset.sum_erase_add (s := Finset.univ.erase i) (f := fun k => G i k*x k+G j k*x k) hj]
    have hh : (∑ k ∈ (Finset.univ.erase i).erase j,
        (G i k*x k+G j k*x k)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro k hk
      have hi' := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hj' := (Finset.mem_erase.mp hk).1
      exact add_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [(off i k hi'.symm).2]) (hx k))
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [(off j k hj'.symm).2]) (hx k))
    rw [diag, diag, one_mul, one_mul]
    have ha := mul_le_mul_of_nonneg_right (off i j hij).2 (hx j)
    have hb := mul_le_mul_of_nonneg_right (off j i hij.symm).2 (hx i)
    linarith
  have hq : normSq G x ≤ x i * polar G x i + x j * polar G x j := by
    unfold normSq
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ hj]
    have hrest : (∑ k ∈ (Finset.univ.erase i).erase j, x k * polar G x k) ≤ 0 :=
      Finset.sum_nonpos (fun k _ => mul_nonpos_of_nonneg_of_nonpos (hx k) (cut k))
    linarith
  have hq2 : normSq G x ≤ x j * (-eps*(x i+x j)) := by
    have h₁ := mul_le_mul_of_nonpos_right (hiall j) (cut i)
    have h₂ := mul_le_mul_of_nonneg_left hab (hx j)
    calc
      _ ≤ x i * polar G x i + x j * polar G x j := hq
      _ ≤ x j * (polar G x i + polar G x j) := by rw [mul_add]; linarith
      _ ≤ _ := h₂
  have h₃ : (1:ℝ)/4 ≤ x i+x j := by linarith [hx j]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (hx j)
  have h₅ := mul_le_mul_of_nonneg_left h₄ he.le
  have h₆ : 1 ≤ 12*R*x j := by linarith
  have h₇ := mul_le_mul_of_nonneg_left h₆ he.le
  apply (div_le_iff₀ (by positivity : 0 < 48*R)).2
  have h₈ : eps * x j / 4 ≤ -normSq G x := by linarith
  have h₉ := mul_le_mul_of_nonneg_right h₈ (show 0 ≤ 48*R by positivity)
  linarith

private def pivot (h : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => -h

/-- Determinant of the pullback metric on a hyperboloid in an affine
slice. Its first term is the slice Gram divided by the timelike
quadratic form; its second is the rank-one correction from normalization. -/
private theorem metric_det (h : ℝ) (hh : h ≠ 0)
    (B : Matrix (Fin 1) (Fin 3) ℝ) (C : Matrix (Fin 3) (Fin 1) ℝ)
    (D : Matrix (Fin 3) (Fin 3) ℝ) :
    (h⁻¹ • (D + h⁻¹ • (C * B))).det =
      -(fromBlocks (pivot h) B C D).det / h^4 := by
  have hp : (pivot h).det = -h := by rw [det_fin_one]; rfl
  let _ : Invertible (pivot h) := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr (by rw [hp]; exact neg_ne_zero.mpr hh))
  have hi : ⅟(pivot h) = (-h⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply invOf_eq_right_inv
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, pivot, hh]
  have hc : C * ⅟(pivot h) * B = -(h⁻¹ • (C * B)) := by
    rw [hi, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, neg_smul]
  have hd := det_fromBlocks₁₁ (pivot h) B C D
  rw [hp, hc, sub_neg_eq_add] at hd
  rw [hd, det_smul]
  simp only [Fintype.card_fin]
  field_simp

/-- Literal transition from barycentric affine coordinates to the
four-dimensional hyperboloid ambient basis, with x in the first column. -/
def sliceBasis (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![x 0, 1, 0, 0; x 1, 0, 1, 0; x 2, 0, 0, 1; x 3, -1, -1, -1]

private theorem sliceBasis_det (x : Fin 4 → ℝ) :
    (sliceBasis x).det = -(x 0+x 1+x 2+x 3) := by
  rw [det_succ_column_zero]
  simp [Fin.sum_univ_succ, det_fin_three, sliceBasis, submatrix_apply]
  change -x 0 + (x 1 * (-1) + (x 2 * (-1) + (-1)^3 * x 3 * 1)) = -x 3 + (-x 2 + (-x 1 + -x 0))
  ring

private theorem slice_gram_det (G : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ)
    (hx : x 0+x 1+x 2+x 3=1) :
    ((sliceBasis x)ᵀ * G * sliceBasis x).det = G.det := by
  rw [det_mul, det_mul, det_transpose, sliceBasis_det, hx]
  ring

/-- Same determinant identity consumed on the literal affine Gram,
not an unrelated abstract block presentation. -/
theorem actual_slice_metric_det
    (G : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ)
    (hx : x 0+x 1+x 2+x 3=1) (h : ℝ) (hh : h ≠ 0)
    (hActual : (∑ i : Fin 4, ∑ j : Fin 4, x j * G j i * x i) = -h) :
    let A := (sliceBasis x)ᵀ * G * sliceBasis x
    let B := A.submatrix (Fin.castAdd 3 : Fin 1 → Fin 4) (Fin.natAdd 1 : Fin 3 → Fin 4)
    let C := A.submatrix (Fin.natAdd 1 : Fin 3 → Fin 4) (Fin.castAdd 3 : Fin 1 → Fin 4)
    let D := A.submatrix (Fin.natAdd 1 : Fin 3 → Fin 4) (Fin.natAdd 1 : Fin 3 → Fin 4)
    (h⁻¹ • (D + h⁻¹ • (C * B))).det = -G.det / h^4 := by
  dsimp only
  let A := (sliceBasis x)ᵀ * G * sliceBasis x
  let B := A.submatrix (Fin.castAdd 3 : Fin 1 → Fin 4) (Fin.natAdd 1 : Fin 3 → Fin 4)
  let C := A.submatrix (Fin.natAdd 1 : Fin 3 → Fin 4) (Fin.castAdd 3 : Fin 1 → Fin 4)
  let D := A.submatrix (Fin.natAdd 1 : Fin 3 → Fin 4) (Fin.natAdd 1 : Fin 3 → Fin 4)
  change (h⁻¹ • (D + h⁻¹ • (C * B))).det = _
  have hp : A 0 0 = -h := by
    unfold A
    rw [mul_apply]
    simp_rw [mul_apply, transpose_apply]
    have hcol : ∀ i, sliceBasis x i 0 = x i := by intro i; fin_cases i <;> rfl
    simp_rw [hcol, Finset.sum_mul]
    exact hActual
  have hparts : fromBlocks (pivot h) B C D =
      A.submatrix (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4) finSumFinEquiv := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · fin_cases i; fin_cases j; exact hp.symm
    · rfl
    · rfl
    · rfl
  rw [metric_det h hh B C D, hparts, det_submatrix_equiv_self, slice_gram_det G x hx]

/-- The metric matrix obtained by differentiating affine normalization
onto the norm-minus-one quadric, using the actual polar cut energy. -/
def sliceMetric (G : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let A := (sliceBasis x)ᵀ * G * sliceBasis x
  let B := A.submatrix (Fin.castAdd 3 : Fin 1 → Fin 4) (Fin.natAdd 1 : Fin 3 → Fin 4)
  let C := A.submatrix (Fin.natAdd 1 : Fin 3 → Fin 4) (Fin.castAdd 3 : Fin 1 → Fin 4)
  let D := A.submatrix (Fin.natAdd 1 : Fin 3 → Fin 4) (Fin.natAdd 1 : Fin 3 → Fin 4)
  let h := -normSq G x
  h⁻¹ • (D + h⁻¹ • (C * B))

/-- The entire literal polar-cut region has a denominator margin and
the exact slice metric determinant at that same physical denominator. -/
theorem polar_chart
    (G : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) (eps R : ℝ)
    (he : 0 < eps) (hR : 1 ≤ R) (hx : ∀ i, 0 ≤ x i) (hn : ∑ i, x i = 1)
    (diag : ∀ i, G i i = 1)
    (off : ∀ i j, i ≠ j → -R ≤ G i j ∧ G i j ≤ -(1+eps))
    (cut : ∀ i, polar G x i ≤ 0) :
    let h := -normSq G x
    eps / (48*R) ≤ h ∧ (sliceMetric G x).det = -G.det / h^4 := by
  have hm := timelike_margin G x eps R he hR hx hn diag off cut
  refine ⟨hm, ?_⟩
  have hP : 0 < eps / (48*R) := by positivity
  have hh : -normSq G x ≠ 0 := ne_of_gt (hP.trans_le hm)
  have hx' : x 0+x 1+x 2+x 3=1 := by
    simp [Fin.sum_univ_succ] at hn
    linarith
  have hn' : (∑ i : Fin 4, ∑ j : Fin 4, x j * G j i * x i) = -(-normSq G x) := by
    simp only [neg_neg, normSq, polar, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  exact actual_slice_metric_det G x hx' (-normSq G x) hh hn'

end
end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPProjectiveVolume
