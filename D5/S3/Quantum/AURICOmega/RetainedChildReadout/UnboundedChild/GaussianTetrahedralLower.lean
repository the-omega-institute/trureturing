/- GID: D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/GaussianTetrahedralLower
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/GaussianTetrahedralLower
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A one-level Gaussian-rational child cannot reproduce the tetrahedral table and incurs total variation error at least 1/(96D²). -/

import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.RationalDistance
import D5.S3.Quantum.AURICOmega.RetainedChildReadout.RationalReadoutGrid
import Mathlib.Tactic

open Matrix Finset
open scoped BigOperators ComplexOrder ComplexConjugate
open D5.S3.Quantum.AURICOmega.RetainedChildReadout

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

private theorem mod_three_norm :
    ∀ x y : ZMod 3, x^2 + y^2 = 0 → x = 0 ∧ y = 0 := by decide

private theorem divisible_by_three (a x y : ℤ) (eq : a^2 = 3*(x^2+y^2)) :
    (3:ℤ) ∣ a ∧ (3:ℤ) ∣ x ∧ (3:ℤ) ∣ y := by
  have castEq : (a : ZMod 3)^2 = 0 := by
    have := congrArg (fun z : ℤ => (z : ZMod 3)) eq
    push_cast at this
    rwa [show (3 : ZMod 3) = 0 by decide, zero_mul] at this
  have castA : (a : ZMod 3) = 0 := by
    rw [pow_two] at castEq
    exact (mul_eq_zero.mp castEq).elim id id
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp castA
  have sub : 3*u^2 = x^2+y^2 := by
    rw [hu] at eq
    have scaled : 3*(3*u^2-(x^2+y^2)) = 0 := by linear_combination eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp scaled).resolve_left (by decide))
  have castXY : (x : ZMod 3)^2+(y : ZMod 3)^2 = 0 := by
    have := congrArg (fun z : ℤ => (z : ZMod 3)) sub.symm
    push_cast at this
    rwa [show (3 : ZMod 3) = 0 by decide, zero_mul] at this
  obtain ⟨hx, hy⟩ := mod_three_norm (x : ZMod 3) (y : ZMod 3) castXY
  exact ⟨⟨u, hu⟩, (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp hx,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y 3).mp hy⟩

theorem gaussian_norm_ratio_three (a x y : ℤ) (eq : a^2 = 3*(x^2+y^2)) :
    a = 0 ∧ x = 0 ∧ y = 0 := by
  generalize value : a.natAbs = n
  induction n using Nat.strong_induction_on generalizing a x y with
  | h n ih =>
    by_cases a0 : a = 0
    · subst a
      exact ⟨rfl, by nlinarith, by nlinarith⟩
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩ := divisible_by_three a x y eq
    have smaller : u.natAbs < n := by
      rw [← value, hu, Int.natAbs_mul]
      have u0 : u ≠ 0 := by
        intro h
        apply a0
        simpa [h] using hu
      have positive := Int.natAbs_pos.mpr u0
      norm_num
      omega
    rw [hu, hv, hw] at eq
    have lower : u^2 = 3*(v^2+w^2) := by nlinarith
    obtain ⟨u0, v0, w0⟩ := ih u.natAbs smaller u v w lower rfl
    simp [hu, hv, hw, u0, v0, w0]

theorem gaussian_norm_ratio_impossible (a : ℤ) (z : GaussianInt)
    (nonzero : a ≠ 0) :
    (a : ℝ)^2 ≠ 3 * Complex.normSq (z : ℂ) := by
  rw [← GaussianInt.intCast_real_norm]
  intro equality
  have castEq : a^2 = 3 * z.norm := by exact_mod_cast equality
  have eq : a^2 = 3*(z.re^2+z.im^2) := by
    convert castEq using 1
    change _ = 3*(z.re*z.re - (-1)*z.im*z.im)
    ring
  exact nonzero (gaussian_norm_ratio_three a z.re z.im eq).1

theorem cell_disagreement {α : Type*} [Fintype α] (p q : α → ℝ)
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

theorem separated_fraction_grids (a b : ℤ) (m n D : ℕ)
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

theorem tetrahedral_grid (a b : CellLabel) :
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

theorem tetrahedral_grid_lower (q : CellLabel → CellLabel → ℝ) (S D : ℕ)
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

variable {Y : Matrix (CellLabel × Fin 1) (CellLabel × Fin 1) ℂ}

private theorem singleton_reading (Y : Matrix (CellLabel × Fin 1) (CellLabel × Fin 1) ℂ)
    (i j : CellLabel) :
    densityReading Y i j = Complex.normSq (Y (i,0) (j,0)) / (trace (Y*Y)).re := by
  simp [densityReading, frobeniusSquare, block]

theorem gaussian_density_nonattainment
    (Y : Matrix (CellLabel × Fin 1) (CellLabel × Fin 1) ℂ) (hermitian : Y.IsHermitian)
    (G : Matrix (CellLabel × Fin 1) (CellLabel × Fin 1) GaussianInt)
    (d : ℕ) (hd : 0 < d) (rational : Y = (1 / (d : ℝ) : ℝ) • G.map GaussianInt.toComplex) :
    densityReading Y ≠ parameterTable 0 := by
  intro equality
  let i : CellLabel := (0,false)
  let j : CellLabel := (1,false)
  have diag := congrFun₂ equality i i
  have cross := congrFun₂ equality i j
  rw [singleton_reading, show parameterTable 0 i i = 1/32 by norm_num [parameterTable,i]] at diag
  rw [singleton_reading, show parameterTable 0 i j = 1/96 by norm_num [parameterTable,i,j]] at cross
  have energy : (trace (Y*Y)).re ≠ 0 := by
    intro zero
    rw [zero, div_zero] at diag
    norm_num at diag
  have diagValue := (div_eq_iff energy).mp diag
  have crossValue := (div_eq_iff energy).mp cross
  have relation : Complex.normSq (Y (i,0) (i,0)) =
      3 * Complex.normSq (Y (i,0) (j,0)) := by linarith
  have diagNonzero : Complex.normSq (Y (i,0) (i,0)) ≠ 0 := by
    rw [diagValue]
    exact mul_ne_zero (by norm_num) energy
  let a := G (i,0) (i,0)
  let z := G (i,0) (j,0)
  have dPos : 0 < (d : ℝ) := by exact_mod_cast hd
  have scalePos : 0 < 1 / (d : ℝ) := one_div_pos.mpr dPos
  have realDiag : a.im = 0 := by
    have diagonalConjugate := congrArg Complex.im
      (congrFun₂ hermitian.eq (i,0) (i,0))
    change -(Y (i,0) (i,0)).im = (Y (i,0) (i,0)).im at diagonalConjugate
    rw [rational] at diagonalConjugate
    simp only [Matrix.smul_apply, Matrix.map_apply, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, GaussianInt.toComplex_def₂] at diagonalConjugate
    change -(1 / (d : ℝ) * (a.im : ℝ)) = 1 / (d : ℝ) * (a.im : ℝ) at diagonalConjugate
    have h : 1 / (d : ℝ) * (a.im : ℝ) = 0 := by linarith
    exact_mod_cast ((mul_eq_zero.mp h).resolve_left scalePos.ne')
  have normA : Complex.normSq (a : ℂ) = (a.re : ℝ)^2 := by
    rw [Complex.normSq_apply, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im, realDiag]
    simp [pow_two]
  rw [rational] at relation diagNonzero
  simp only [Matrix.smul_apply, Matrix.map_apply, Complex.real_smul, Complex.normSq_mul,
    Complex.normSq_ofReal] at relation diagNonzero
  rw [← pow_two] at relation diagNonzero
  change (1 / (d : ℝ))^2 * Complex.normSq (a : ℂ) =
    3 * ((1 / (d : ℝ))^2 * Complex.normSq (z : ℂ)) at relation
  change (1 / (d : ℝ))^2 * Complex.normSq (a : ℂ) ≠ 0 at diagNonzero
  rw [normA] at relation diagNonzero
  have a0 : a.re ≠ 0 := by
    intro zero
    simp [zero] at diagNonzero
  apply gaussian_norm_ratio_impossible a.re z a0
  apply mul_left_cancel₀ (a := (1 / (d : ℝ))^2) (pow_ne_zero _ scalePos.ne')
  calc
    _ = 3 * ((1 / (d : ℝ))^2 * Complex.normSq (z : ℂ)) := relation
    _ = _ := by ring

theorem gaussian_density_error_lower
    (Y : Matrix (CellLabel × Fin 1) (CellLabel × Fin 1) ℂ)
    (positive : Y.PosSemidef) (traceOne : Y.trace = 1)
    (G : Matrix (CellLabel × Fin 1) (CellLabel × Fin 1) GaussianInt)
    (d D : ℕ) (hd : 0 < d) (budget : d ≤ D)
    (rational : Y = (1 / (d : ℝ) : ℝ) • G.map GaussianInt.toComplex) :
    1/(96 * (D : ℝ)^2) ≤ totalVariation (parameterTable 0) (densityReading Y) := by
  obtain ⟨S, pos, bound, grid⟩ := gaussian_density_grid Y positive traceOne G d hd rational
  have targetMass : ∑ i : CellLabel, ∑ j : CellLabel, parameterTable 0 i j = 1 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four]
    norm_num [parameterTable]
  have measured := density_reading_total
    (H := Fin 1) (p := densityReading Y) ⟨Y, positive, traceOne, fun _ _ => rfl⟩
  exact tetrahedral_grid_lower _ S D pos (bound.trans (Nat.pow_le_pow_left budget 2))
    grid (targetMass.trans measured.symm)
    (Ne.symm (gaussian_density_nonattainment Y positive.isHermitian G d hd rational))

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild
