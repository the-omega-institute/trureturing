/- GID: D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/GaussianTetrahedralLower
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/GaussianTetrahedralLower
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A one-level Gaussian-rational child cannot reproduce the tetrahedral table and incurs total variation error at least 2/(5D²). -/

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

private theorem gaussian_norm_ratio_three (a x y : ℤ) (eq : a^2 = 3*(x^2+y^2)) :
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

private theorem gaussian_norm_ratio_impossible (a : ℤ) (z : GaussianInt)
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

private theorem subset_disagreement {α : Type*} [Fintype α] [DecidableEq α]
    (p q : α → ℝ) (mass : ∑ i, p i = ∑ i, q i) (s : Finset α) :
    |∑ i ∈ s, (p i - q i)| ≤ (1 / 2) * ∑ i, |p i - q i| := by
  let f : α → ℝ := fun i => p i - q i
  have total : ∑ i, f i = 0 := by simp [f, sum_sub_distrib, mass]
  have subset : s ⊆ univ := subset_univ s
  have complement := sum_sdiff (f := f) subset
  have hs : (∑ i ∈ univ \ s, f i) = -(∑ i ∈ s, f i) := by
    rw [total] at complement
    linarith
  have unionAbs := sum_sdiff (f := fun i => |f i|) subset
  have inside := abs_sum_le_sum_abs f s
  have outside := abs_sum_le_sum_abs f (univ \ s)
  rw [hs, abs_neg] at outside
  change |∑ i ∈ s, f i| ≤ (1 / 2) * ∑ i, |f i|
  linarith

private theorem repeated_cross_disagreement
    (p q : CellLabel → CellLabel → ℝ)
    (mass : ∑ i, ∑ j, p i j = ∑ i, ∑ j, q i j)
    (pSym : ∀ a b, p a b = p b a)
    (qSym : ∀ a b, q a b = q b a)
    (i j : CellLabel) (distinct : i ≠ j) :
    |3 * (p i j - q i j) - (p i i - q i i)| ≤
      (5/2) * totalVariation p q := by
  let P : CellLabel × CellLabel → ℝ := fun ab => p ab.1 ab.2
  let Q : CellLabel × CellLabel → ℝ := fun ab => q ab.1 ab.2
  have hmass : ∑ a, P a = ∑ a, Q a := by
    simpa [P, Q, Fintype.sum_prod_type] using mass
  have pairNe : (i, j) ≠ (j, i) := fun h => distinct (congrArg Prod.fst h)
  have off := subset_disagreement P Q hmass {(i,j), (j,i)}
  rw [sum_pair pairNe] at off
  simp only [P, Q, Fintype.sum_prod_type] at off
  rw [← pSym i j, ← qSym i j, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at off
  have diag := subset_disagreement P Q hmass {(i,i)}
  simp only [sum_singleton, P, Q, Fintype.sum_prod_type] at diag
  have diff := abs_sub (3 * (p i j - q i j)) (p i i - q i i)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at diff
  simp only [totalVariation, Fintype.sum_prod_type]
  linarith

private theorem nonzero_grid_lower (a : ℤ) (S D : ℕ)
    (nonzero : a ≠ 0) (hS : 0 < S) (cap : S ≤ D^2) :
    1/(D : ℝ)^2 ≤ |(a : ℝ)/S| := by
  have hS' : 0 < (S : ℝ) := by exact_mod_cast hS
  have cap' : (S : ℝ) ≤ (D : ℝ)^2 := by exact_mod_cast cap
  have lower : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs nonzero
  rw [abs_div, abs_of_pos hS']
  exact (one_div_le_one_div_of_le hS' cap').trans (div_le_div_of_nonneg_right lower hS'.le)

private theorem singleton_reading (Y : Matrix (CellLabel × Fin 1) (CellLabel × Fin 1) ℂ)
    (i j : CellLabel) :
    densityReading Y i j = Complex.normSq (Y (i,0) (j,0)) / (trace (Y*Y)).re := by
  simp [densityReading, frobeniusSquare, block]

private theorem gaussian_diagonal_ratio
    (Y : Matrix (CellLabel × Fin 1) (CellLabel × Fin 1) ℂ) (hermitian : Y.IsHermitian)
    (G : Matrix (CellLabel × Fin 1) (CellLabel × Fin 1) GaussianInt)
    (d : ℕ) (hd : 0 < d) (rational : Y = (1 / (d : ℝ) : ℝ) • G.map GaussianInt.toComplex)
    (i j : CellLabel) (diagNonzero : Complex.normSq (Y (i,0) (i,0)) ≠ 0)
    (relation : Complex.normSq (Y (i,0) (i,0)) =
      3 * Complex.normSq (Y (i,0) (j,0))) : False := by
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
    2/(5 * (D : ℝ)^2) ≤ totalVariation (parameterTable 0) (densityReading Y) := by
  obtain ⟨S, sPos, sCap, grid⟩ := gaussian_density_grid Y positive traceOne G d hd rational
  have targetMass : ∑ i : CellLabel, ∑ j : CellLabel, parameterTable 0 i j = 1 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four]
    norm_num [parameterTable]
  have measured := density_reading_total
    (H := Fin 1) (p := densityReading Y) ⟨Y, positive, traceOne, fun _ _ => rfl⟩
  have energy : (Y*Y).trace.re ≠ 0 := by
    intro zero
    simp [densityReading, zero] at measured
  have herm := positive.isHermitian
  obtain ⟨i, iNonzero⟩ : ∃ i : CellLabel, Y (i,0) (i,0) ≠ 0 := by
    by_contra! allZero
    simp [Matrix.trace, Fintype.sum_prod_type, allZero] at traceOne
  let j : CellLabel := (if i.1 = 0 then 1 else 0, i.2)
  have distinct : i.1 ≠ j.1 := by
    dsimp [j]
    split <;> simp_all
  have diff : i ≠ j := fun h => distinct (congrArg Prod.fst h)
  have targetDiag : parameterTable 0 i i = 1/32 := by
    rcases i with ⟨a, b⟩
    cases b <;> norm_num [parameterTable]
  have targetCross : parameterTable 0 i j = 1/96 := by
    rcases i with ⟨a, b⟩
    cases b <;> simp [parameterTable, distinct] <;> norm_num [j]
  have targetSym (a b : CellLabel) : parameterTable 0 a b = parameterTable 0 b a := by
    rcases a with ⟨a, v⟩
    rcases b with ⟨b, w⟩
    cases v <;> cases w <;> by_cases h : a = b <;> simp [parameterTable, h, eq_comm]
  have readingSym (a b : CellLabel) : densityReading Y a b = densityReading Y b a := by
    rw [singleton_reading, singleton_reading]
    have diagonalConjugate := congrFun₂ herm.eq (b,0) (a,0)
    change conj (Y (a,0) (b,0)) = Y (b,0) (a,0) at diagonalConjugate
    rw [← diagonalConjugate, Complex.normSq_conj]
  have separated : densityReading Y i i ≠ 3 * densityReading Y i j := by
    intro relation
    rw [singleton_reading, singleton_reading, ← mul_div_assoc] at relation
    apply gaussian_diagonal_ratio Y herm G d hd rational i j (fun h =>
      iNonzero (Complex.normSq_eq_zero.mp h))
    exact (div_left_inj' energy).mp relation
  obtain ⟨a, aEq⟩ := grid i i
  obtain ⟨b, bEq⟩ := grid i j
  have numerator : (a - 3*b : ℤ) ≠ 0 := by
    intro h
    apply separated
    have h' : (a : ℝ) = 3 * (b : ℝ) := by exact_mod_cast sub_eq_zero.mp h
    rw [aEq, bEq, h', mul_div_assoc]
  have low := nonzero_grid_lower (a-3*b) S D numerator sPos
    (sCap.trans (Nat.pow_le_pow_left budget 2))
  have high := repeated_cross_disagreement (parameterTable 0) (densityReading Y)
    (targetMass.trans measured.symm) targetSym readingSym i j diff
  have compare : 3*(parameterTable 0 i j - densityReading Y i j) -
      (parameterTable 0 i i - densityReading Y i i) = ((a-3*b : ℤ) : ℝ)/S := by
    rw [targetDiag, targetCross, aEq, bEq]
    push_cast
    ring
  rw [compare] at high
  have bound := low.trans high
  rw [show 2/(5 * (D : ℝ)^2) = (2/5) * (1/(D : ℝ)^2) by ring]
  linarith

/-- The rational norm ratio one third is impossible. -/
theorem rational_norm_cannot_be_one_third (u v : ℚ) : u^2 + v^2 ≠ 1/3 := by
  intro h
  let a : ℤ := (u.den : ℤ) * (v.den : ℤ)
  let x : ℤ := u.num * (v.den : ℤ)
  let y : ℤ := v.num * (u.den : ℤ)
  have u0 : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_ne_zero
  have v0 : (v.den : ℚ) ≠ 0 := by exact_mod_cast v.den_ne_zero
  have hu : (x : ℚ) = (a : ℚ) * u := by
    dsimp [a, x]
    push_cast
    calc
      _ = ((u.den : ℚ) * v.den) * ((u.num : ℚ) / u.den) := by field_simp
      _ = _ := congrArg (fun q : ℚ => ((u.den : ℚ) * v.den) * q) u.num_div_den
  have hv : (y : ℚ) = (a : ℚ) * v := by
    dsimp [a, y]
    push_cast
    calc
      _ = ((u.den : ℚ) * v.den) * ((v.num : ℚ) / v.den) := by field_simp
      _ = _ := congrArg (fun q : ℚ => ((u.den : ℚ) * v.den) * q) v.num_div_den
  have eqQ : (a : ℚ)^2 = 3 * ((x : ℚ)^2 + (y : ℚ)^2) := by
    rw [hu, hv]
    linear_combination -3 * (a : ℚ)^2 * h
  have eqZ : a^2 = 3*(x^2+y^2) := by exact_mod_cast eqQ
  have a0 : a ≠ 0 := by
    dsimp [a]
    exact mul_ne_zero (by exact_mod_cast u.den_ne_zero) (by exact_mod_cast v.den_ne_zero)
  exact a0 (gaussian_norm_ratio_three a x y eqZ).1

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild
