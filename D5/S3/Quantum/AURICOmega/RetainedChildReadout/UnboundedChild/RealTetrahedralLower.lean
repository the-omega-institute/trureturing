/- GID: D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/RealTetrahedralLower
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/RealTetrahedralLower
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two real-rational child levels under a denominator budget have positive tetrahedral reading error of order at least the reciprocal square. -/

import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational
import D5.S3.Quantum.AURICOmega.RetainedChildReadout.RationalReadoutGrid
import D5.S3.Quantum.AURICOmega.RetainedChildReadout.Realification

open Matrix Finset
open scoped BigOperators ComplexOrder
open D5.S3.Quantum.AURICOmega.RetainedChildReadout
open D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild
open D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.RealTetrahedralLower

private theorem cell_disagreement {α : Type*} [Fintype α] (p q : α → ℝ)
    (mass : ∑ i, p i = ∑ i, q i) (j : α) :
    |p j - q j| ≤ (1 / 2) * ∑ i, |p i - q i| := by
  classical
  have mem : j ∈ (univ : Finset α) := mem_univ _
  have total : ∑ i, (p i - q i) = 0 := by rw [sum_sub_distrib, mass, sub_self]
  have split := sum_erase_add (f := fun i => p i - q i) (s := univ) mem
  have remaining : ∑ i ∈ univ.erase j, (p i - q i) = -(p j - q j) := by
    rw [total] at split
    linarith
  have outside := abs_sum_le_sum_abs (fun i => p i - q i) (univ.erase j)
  rw [remaining, abs_neg] at outside
  rw [← sum_erase_add (f := fun i => |p i - q i|) (s := univ) mem]
  linarith

private theorem separated_fraction_grids (a b : ℤ) (m n D : ℕ)
    (hm : 0 < m) (hn : 0 < n) (budget : n ≤ D ^ 2)
    (hne : (a : ℝ) / m ≠ (b : ℝ) / n) :
    1 / ((m : ℝ) * (D : ℝ)^2) ≤ |(a : ℝ) / m - (b : ℝ) / n| := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have prod : 0 < (m : ℝ) * (n : ℝ) := mul_pos hm' hn'
  have repr : (a : ℝ) / m - (b : ℝ) / n =
      ((a : ℝ) * n - (b : ℝ) * m) / ((m : ℝ) * (n : ℝ)) := by
    field_simp
  have intNe : a * (n : ℤ) - b * (m : ℤ) ≠ 0 := by
    intro zero
    have castZero : (a : ℝ) * n - (b : ℝ) * m = 0 := by exact_mod_cast zero
    apply hne
    apply sub_eq_zero.mp
    rw [repr, castZero, zero_div]
  have numerator : (1 : ℝ) ≤ |(a : ℝ) * n - (b : ℝ) * m| := by
    exact_mod_cast (Int.one_le_abs intNe)
  have budget' : (n : ℝ) ≤ (D : ℝ)^2 := by exact_mod_cast budget
  rw [repr, abs_div, abs_of_pos prod]
  exact (one_div_le_one_div_of_le prod (mul_le_mul_of_nonneg_left budget' hm'.le)).trans
    (div_le_div_of_nonneg_right numerator prod.le)

open D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

private theorem tetrahedral_grid (a b : CellLabel) :
    ∃ m : ℤ, parameterTable 0 a b = (m : ℝ) / 96 := by
  by_cases samePair : a.1 = b.1
  · by_cases sameSign : a.2 = b.2
    · refine ⟨3, ?_⟩
      cases a.2 <;> norm_num [parameterTable, samePair, sameSign]
    · exact ⟨0, by norm_num [parameterTable, samePair, sameSign]⟩
  · by_cases sameSign : a.2 = b.2
    · refine ⟨1, ?_⟩
      cases a.2 <;> norm_num [parameterTable, samePair, sameSign]
    · exact ⟨2, by norm_num [parameterTable, samePair, sameSign]⟩

private theorem tetrahedral_grid_lower (q : CellLabel → CellLabel → ℝ) (S D : ℕ)
    (positive : 0 < S) (budget : S ≤ D^2)
    (grid : ∀ a b, ∃ m : ℤ, q a b = (m : ℝ) / S)
    (mass : ∑ a, ∑ b, parameterTable 0 a b = ∑ a, ∑ b, q a b)
    (different : parameterTable 0 ≠ q) :
    1/(96 * (D : ℝ)^2) ≤ totalVariation (parameterTable 0) q := by
  have witness : ∃ a b, parameterTable 0 a b ≠ q a b := by
    by_contra! equal
    exact different (funext fun a => funext fun b => equal a b)
  obtain ⟨a, b, diff⟩ := witness
  obtain ⟨m, m_eq⟩ := tetrahedral_grid a b
  obtain ⟨n, n_eq⟩ := grid a b
  have diff' : (m : ℝ) / 96 ≠ (n : ℝ) / S := by
    rw [← m_eq, ← n_eq]
    exact diff
  have separated := separated_fraction_grids m n 96 S D (by decide) positive budget diff'
  norm_num only [Nat.cast_ofNat] at separated
  rw [← m_eq, ← n_eq] at separated
  let p' : CellLabel × CellLabel → ℝ := fun ab => parameterTable 0 ab.1 ab.2
  let q' : CellLabel × CellLabel → ℝ := fun ab => q ab.1 ab.2
  have pairMass : ∑ i, p' i = ∑ i, q' i := by
    simpa [p', q', Fintype.sum_prod_type] using mass
  have tv := cell_disagreement p' q' pairMass (a,b)
  exact separated.trans (by simpa [p', q', Fintype.sum_prod_type, totalVariation] using tv)

private theorem real_rational_embedding_reading (Y : TetraJoint (Fin 2) ℚ) :
    realDensityReading (realMatrix Y) = densityReading (RationalTetraRead Y) := by
  have left : trace (realMatrix Y * realMatrix Y) = ((trace (Y*Y) : ℚ) : ℝ) := by
    rw [← map_mul]
    simp [Matrix.trace, Matrix.diag, realMatrix]
  have right : (trace (RationalTetraRead Y * RationalTetraRead Y)).re =
      ((trace (Y*Y) : ℚ) : ℝ) := by
    rw [← map_mul]
    simp [Matrix.trace, Matrix.diag]
  funext a b
  rw [realDensityReading, densityReading, left, right]
  congr 1
  simp [frobeniusSquare, block, realMatrix, Complex.normSq_apply, pow_two]

theorem real_two_level_density_error_lower
    (Y : TetraJoint (Fin 2) ℚ) (positive : (RationalTetraRead Y).PosSemidef)
    (traceOne : Y.trace = 1) (N : Matrix (CellLabel × Fin 2) (CellLabel × Fin 2) ℤ)
    (d D : ℕ) (hd : 0 < d) (budget : d ≤ D)
    (quantized : Y = (1 / (d : ℚ)) • N.map (Int.cast : ℤ → ℚ)) :
    1/(96*(D : ℝ)^2) ≤ totalVariation (parameterTable 0) (realDensityReading (realMatrix Y)) := by
  have traceC : (RationalTetraRead Y).trace = 1 := by
    change (∑ a, (Y a a : ℂ)) = 1
    exact_mod_cast traceOne
  have sym : Yᵀ = Y := by
    ext i j
    have h := congrArg Complex.re (congrFun₂ positive.isHermitian.eq i j)
    change (star ((Y j i : ℚ) : ℂ)).re = (((Y i j : ℚ) : ℂ)).re at h
    simp only [Complex.star_def,Complex.conj_re,Complex.ratCast_re] at h
    exact_mod_cast h
  let G := N.map (Int.cast : ℤ → GaussianInt)
  have gridMap : RationalTetraRead Y = (1 / (d : ℝ) : ℝ) • G.map GaussianInt.toComplex := by
    ext i j
    change ((Y i j : ℚ) : ℂ) = (1/(d:ℝ) : ℝ) • (GaussianInt.toComplex (N i j : GaussianInt))
    rw [quantized, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Complex.real_smul]
    push_cast
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im]
  obtain ⟨S,spos,cap,grid⟩ := gaussian_density_grid (RationalTetraRead Y)
    positive traceC G d hd gridMap
  have targetMass : ∑ i : CellLabel, ∑ j : CellLabel, parameterTable 0 i j = 1 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four]
    norm_num [parameterTable]
  have measured := density_reading_total (H := Fin 2) (p := densityReading (RationalTetraRead Y))
    ⟨RationalTetraRead Y, positive, traceC, fun _ _ => rfl⟩
  rw [real_rational_embedding_reading]
  exact tetrahedral_grid_lower _ S D spos (cap.trans (Nat.pow_le_pow_left budget 2)) grid
    (targetMass.trans measured.symm) (Ne.symm (real_two_level_obstruction Y sym positive traceOne))


end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.RealTetrahedralLower

