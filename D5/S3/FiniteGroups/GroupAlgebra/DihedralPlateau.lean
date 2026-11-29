/- GID: D5/S3/FiniteGroups/GroupAlgebra/DihedralPlateau
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/GroupAlgebra/DihedralPlateau
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact attained overlap interval for zero probe contrast and unit order discrepancy. -/

import OmegaBuild.Commands
import Mathlib.Data.Matrix.Block
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import D5.S3.FiniteGroups.GroupAlgebra.GroupKernelOrder
import D5.S3.FiniteGroups.GroupAlgebra.PentagonCirculant

/-!
# Sharp order discrepancy on the dihedral group

An explicit kernel on the ten-element dihedral group realizes the sharp
overlap range for equal probe readings and zero reversed-order overlap.
-/

public section

compile_only_with_mathlib

namespace D5.S3.FiniteGroups.GroupAlgebra.DihedralPlateau

open Matrix
open GroupKernelOrder PentagonCirculant

/-- The central displacement profile of the dihedral pentagon kernel. -/
def pentagonDisplacement {R : Type*} [Zero R] [One R] (t : R) :
    DihedralGroup 5 → R
  | .r i => if i = 0 then 1 else if i = 1 ∨ i = -1 then t else 0
  | .sr _ => 0

/-- The kernel with pentagon blocks on the rotation and reflection cosets. -/
def pentagonDihedralKernel {R : Type*} [Zero R] [One R] (t : R) :
    Matrix (DihedralGroup 5) (DihedralGroup 5) R :=
  fun x y => pentagonDisplacement t (x⁻¹ * y)

private theorem pentagonDisplacement_conj {R : Type*} [Zero R] [One R]
    (t : R) (z x : DihedralGroup 5) :
    pentagonDisplacement t (z⁻¹ * x * z) = pentagonDisplacement t x := by
  have hneg (i : ZMod 5) : pentagonDisplacement t (.r (-i)) = pentagonDisplacement t (.r i) := by
    have h : (-i = 1 ∨ -i = -1) ↔ (i = 1 ∨ i = -1) := by
      rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, neg_neg, or_comm]
    simp only [pentagonDisplacement, neg_eq_zero, h]
  rcases z with j | j <;> rcases x with i | i
  · simp only [DihedralGroup.inv_r, DihedralGroup.r_mul_r]
    rw [show -j + i + j = i by abel]
  · rfl
  · simp only [DihedralGroup.inv_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
    rw [show j - (j + i) = -i by abel, hneg]
  · rfl

private def pentagonDihedralIndex :
    DihedralGroup 5 ≃ Fin 5 ⊕ Fin 5 :=
  DihedralGroup.equivSum.trans
    (Equiv.sumCongr (ZMod.finEquiv 5).symm.toEquiv (ZMod.finEquiv 5).symm.toEquiv)

private theorem pentagonDihedralKernel_blocks {R : Type*} [Zero R] [One R] (t : R) :
    pentagonDihedralKernel t =
      (Matrix.fromBlocks (pentagonCirculant t) 0 0 (pentagonCirculant t)).submatrix
        pentagonDihedralIndex pentagonDihedralIndex := by
  ext x y
  rcases x with i | i <;> rcases y with j | j
  · fin_cases i <;> fin_cases j <;> rfl
  · rfl
  · rfl
  · fin_cases i <;> fin_cases j <;> rfl

section Ordered

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [StarRing R] [TrivialStar R]

/-- The two cosets impose the same positive semidefiniteness condition. -/
theorem pentagonDihedralKernel_posSemidef_iff (t : R) :
    (pentagonDihedralKernel t).PosSemidef ↔ 0 ≤ 1 + 2 * t ∧ t ^ 2 + t ≤ 1 := by
  rw [pentagonDihedralKernel_blocks, Matrix.posSemidef_submatrix_equiv]
  rw [← pentagonCirculant_posSemidef_iff]
  constructor
  · intro h
    exact h.submatrix Sum.inl
  · intro h
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, h.isHermitian.eq,
        Matrix.conjTranspose_zero]
    · intro x
      rw [star_trivial, Matrix.fromBlocks_mulVec]
      simp only [Matrix.zero_mulVec, add_zero, zero_add]
      rw [← Sum.elim_comp_inl_inr x, sumElim_dotProduct_sumElim]
      simpa only [Sum.elim_comp_inl, Sum.elim_comp_inr, star_trivial] using
        add_nonneg (h.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
          (h.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

/-- The pentagon kernel realizes overlap `t` with both reflection readings, the reversed-order
overlap, and the mixed entry all zero. The same construction applies to rational coefficients. -/
theorem pentagonDihedralKernel_plateau {t : R} (ht : 0 ≤ t) (hp : t ^ 2 + t ≤ 1) :
    let K := pentagonDihedralKernel t
    let g : DihedralGroup 5 := .r 1
    let h : DihedralGroup 5 := .sr 0
    K.PosSemidef ∧ K 1 1 = 1 ∧ (∀ x y, 0 ≤ K x y) ∧
      (∀ z x y, K (z * x) (z * y) = K x y) ∧
      (∀ z x y, K (x * z) (y * z) = K x y) ∧
      K 1 g = t ∧ K 1 h = 0 ∧ K g h = 0 ∧ K (g * h) (h * g) = 0 ∧
      K (h⁻¹ * (g * h)) (g * g) = 0 := by
  refine ⟨(pentagonDihedralKernel_posSemidef_iff t).2 ⟨by positivity, hp⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [pentagonDihedralKernel, inv_mul_cancel, DihedralGroup.one_def,
      pentagonDisplacement, ite_true]
  · intro x y
    unfold pentagonDihedralKernel
    rcases x⁻¹ * y with i | i
    · simp only [pentagonDisplacement]
      split_ifs <;> positivity
    · exact le_rfl
  · intro z x y
    simp [pentagonDihedralKernel, mul_assoc]
  · intro z x y
    simp only [pentagonDihedralKernel, _root_.mul_inv_rev]
    rw [show z⁻¹ * x⁻¹ * (y * z) = z⁻¹ * (x⁻¹ * y) * z by group,
      pentagonDisplacement_conj]
  · change t = t ∧ (0 : R) = 0 ∧ (0 : R) = 0 ∧ (0 : R) = 0 ∧ (0 : R) = 0
    simp

end Ordered

private theorem overlapPolynomial_iff {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 + t ≤ 1 ↔ t ≤ -Real.goldenConj := by
  have hpos : 0 < t - Real.goldenConj + 1 := by
    linarith only [ht, Real.goldenConj_neg]
  have hfactor : (t + Real.goldenConj) * (t - Real.goldenConj + 1) =
      t ^ 2 + t - 1 := by
    nlinarith only [Real.goldenConj_sq]
  calc
    t ^ 2 + t ≤ 1 ↔ t ^ 2 + t - 1 ≤ 0 := sub_nonpos.symm
    _ ↔ t + Real.goldenConj ≤ 0 := by
      rw [← hfactor]
      simpa only [zero_mul] using
        (mul_le_mul_iff_left₀ hpos (b := t + Real.goldenConj) (c := 0))
    _ ↔ t ≤ -Real.goldenConj := by
      constructor <;> intro h <;> linarith only [h]

private theorem overlap_le_goldenConj {G : Type*} [Group G] {K : Matrix G G ℝ}
    (hPSD : K.PosSemidef) (hunit : K 1 1 = 1)
    (hl : ∀ z x y, K (z * x) (z * y) = K x y)
    (hr : ∀ z x y, K (x * z) (y * z) = K x y) (g h : G) {t : ℝ}
    (ht : K 1 g = t) (hk : K (g * h) (h * g) = 0)
    (hm : 0 ≤ K (h⁻¹ * (g * h)) (g * g)) : t ≤ -Real.goldenConj := by
  have hfour := hPSD.submatrix (fourWordPoints g h)
  obtain ⟨htop, _, hdet⟩ := groupKernel_order_overlap_bound hunit hl hr g h hfour
  rw [ht] at htop
  rw [ht, hk, sub_zero] at hdet
  have hp : t ^ 2 + t ≤ 1 := by
    have hmul := mul_nonneg (sub_nonneg.mpr htop) hm
    nlinarith only [hdet, hmul]
  rcases le_or_gt 0 t with hnonneg | hneg
  · exact (overlapPolynomial_iff hnonneg).1 hp
  · exact hneg.le.trans (neg_pos.mpr Real.goldenConj_neg).le

/-- The sharp overlap interval is attained within the ten-element dihedral group. -/
theorem exists_dihedralGroupKernel_plateau_iff (t : ℝ) :
    (∃ (K : Matrix (DihedralGroup 5) (DihedralGroup 5) ℝ) (g h : DihedralGroup 5),
      K.PosSemidef ∧ K 1 1 = 1 ∧ (∀ x y, 0 ≤ K x y) ∧
        (∀ z x y, K (z * x) (z * y) = K x y) ∧
        (∀ z x y, K (x * z) (y * z) = K x y) ∧
        K 1 g = t ∧ K 1 h = K g h ∧ K (g * h) (h * g) = 0) ↔
    0 ≤ t ∧ t ≤ -Real.goldenConj := by
  constructor
  · rintro ⟨K, g, h, hPSD, hunit, hn, hl, hr, ht, _, hk⟩
    exact ⟨ht ▸ hn 1 g, overlap_le_goldenConj hPSD hunit hl hr g h ht hk (hn _ _)⟩
  · rintro ⟨ht, hb⟩
    obtain ⟨hPSD, hunit, hn, hl, hr, hg, hh, hgh, hk, _⟩ :=
      pentagonDihedralKernel_plateau ht ((overlapPolynomial_iff ht).2 hb)
    exact ⟨pentagonDihedralKernel t, .r 1, .sr 0, hPSD, hunit, hn, hl, hr, hg, hh.trans hgh.symm, hk⟩

/-- Over the reals, discrepancy one with equal probe readings is attainable exactly from
zero to the negative of the golden conjugate, `(√5 - 1) / 2`. -/
theorem exists_groupKernel_plateau_iff (t : ℝ) :
    (∃ (G : Type) (_ : Group G) (K : Matrix G G ℝ) (g h : G),
      K.PosSemidef ∧ K 1 1 = 1 ∧ (∀ x y, 0 ≤ K x y) ∧
        (∀ z x y, K (z * x) (z * y) = K x y) ∧
        (∀ z x y, K (x * z) (y * z) = K x y) ∧
        K 1 g = t ∧ K 1 h = K g h ∧ K (g * h) (h * g) = 0) ↔
    0 ≤ t ∧ t ≤ -Real.goldenConj := by
  constructor
  · rintro ⟨G, inst, K, g, h, hPSD, hunit, hn, hl, hr, ht, _, hk⟩
    exact ⟨ht ▸ hn 1 g, overlap_le_goldenConj hPSD hunit hl hr g h ht hk (hn _ _)⟩
  · intro ht
    obtain ⟨K, g, h, hK⟩ := (exists_dihedralGroupKernel_plateau_iff t).2 ht
    exact ⟨DihedralGroup 5, inferInstance, K, g, h, hK⟩

end D5.S3.FiniteGroups.GroupAlgebra.DihedralPlateau
