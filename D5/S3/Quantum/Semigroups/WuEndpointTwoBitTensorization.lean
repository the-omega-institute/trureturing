import D5.S3.Quantum.Semigroups.WuEndpointFiniteArithmetic
import D5.S3.Quantum.Semigroups.WuEndpointPrefixMajorization
import Mathlib.Analysis.MeanInequalities

/-! The classical two-bit 3→4 inequality at the signed channel's `s = 1` endpoint. -/

noncomputable section

open scoped BigOperators

namespace WuRankOneEndpointFloor

private def pairMean (x y : ℝ) : ℝ := (x + y) / 2

private theorem pairMean_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ pairMean x y :=
  div_nonneg (add_nonneg hx hy) (by norm_num)

private theorem pairMean_mono {x x' y y' : ℝ} (hx : x ≤ x') (hy : y ≤ y') :
    pairMean x y ≤ pairMean x' y' :=
  div_le_div_of_nonneg_right (add_le_add hx hy) (by norm_num)

private theorem pairMean_lt_of_lt {x x' y y' : ℝ} (hx : x ≤ x') (hy : y ≤ y')
    (h : x < x' ∨ y < y') : pairMean x y < pairMean x' y' :=
  div_lt_div_of_pos_right
    (h.elim (fun h => add_lt_add_of_lt_of_le h hy) (fun h => add_lt_add_of_le_of_lt hx h))
    (by norm_num)

private theorem pairMean_fourth_nonneg (x y : ℝ) : 0 ≤ pairMean (x ^ 4) (y ^ 4) := by
  unfold pairMean
  positivity

private def mix (x y : ℝ) : ℝ := endpointAlpha * x + endpointBeta * y

private theorem mix_self (x : ℝ) : mix x x = x := by
  rw [mix, ← add_mul, endpointAlpha_add_beta, one_mul]

private theorem mix_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ mix x y :=
  add_nonneg (mul_nonneg (endpointBeta_nonneg.trans endpointBeta_le_alpha) hx)
    (mul_nonneg endpointBeta_nonneg hy)

private theorem oneBit_cubed_norm_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (pairMean (mix x y ^ 4) (mix y x ^ 4)) ^ (3 / 4 : ℝ) ≤ pairMean (x ^ 3) (y ^ 3) := by
  have h : (pairMean (mix x y ^ 4) (mix y x ^ 4)) ^ 3 ≤ (pairMean (x ^ 3) (y ^ 3)) ^ 4 := by
    unfold pairMean mix
    rw [add_comm (endpointAlpha * y) (endpointBeta * x)]
    exact WuEndpointFiniteArithmetic.bernoulli_noise_moment_le (lam := lambda)
      (Real.sq_sqrt (by norm_num)) hx hy
  have hout := pairMean_fourth_nonneg (mix x y) (mix y x)
  have hin := pairMean_nonneg (pow_nonneg hx 3) (pow_nonneg hy 3)
  have hroot := Real.rpow_le_rpow (pow_nonneg hout 3) h (by norm_num : 0 ≤ (1 / 4 : ℝ))
  rw [← Real.rpow_natCast_mul hout 3, ← Real.rpow_natCast_mul hin 4,
    show ((3 : ℕ) : ℝ) * (1 / 4) = 3 / 4 by norm_num,
    show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at hroot
  exact hroot

private theorem oneBit_cubed_norm_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ y) :
    (pairMean (mix x y ^ 4) (mix y x ^ 4)) ^ (3 / 4 : ℝ) < pairMean (x ^ 3) (y ^ 3) := by
  have h : (pairMean (mix x y ^ 4) (mix y x ^ 4)) ^ 3 < (pairMean (x ^ 3) (y ^ 3)) ^ 4 := by
    unfold pairMean mix
    rw [add_comm (endpointAlpha * y) (endpointBeta * x)]
    exact WuEndpointFiniteArithmetic.bernoulli_noise_moment_lt (lam := lambda)
      (Real.sq_sqrt (by norm_num)) hx hy hxy
  have hout := pairMean_fourth_nonneg (mix x y) (mix y x)
  have hin := pairMean_nonneg (pow_nonneg hx 3) (pow_nonneg hy 3)
  have hroot := Real.rpow_lt_rpow (pow_nonneg hout 3) h (by norm_num : 0 < (1 / 4 : ℝ))
  rw [← Real.rpow_natCast_mul hout 3, ← Real.rpow_natCast_mul hin 4,
    show ((3 : ℕ) : ℝ) * (1 / 4) = 3 / 4 by norm_num,
    show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at hroot
  exact hroot

private theorem oneBit_fourth_moment_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    pairMean (mix x y ^ 4) (mix y x ^ 4) ≤ (pairMean (x ^ 3) (y ^ 3)) ^ (4 / 3 : ℝ) := by
  have hout := pairMean_fourth_nonneg (mix x y) (mix y x)
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hout (3 / 4)) (oneBit_cubed_norm_le hx hy)
    (by norm_num : 0 ≤ (4 / 3 : ℝ))
  rw [← Real.rpow_mul hout, show (3 / 4 : ℝ) * (4 / 3) = 1 by norm_num,
    Real.rpow_one] at h
  exact h

private theorem oneBit_fourth_moment_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ y) :
    pairMean (mix x y ^ 4) (mix y x ^ 4) < (pairMean (x ^ 3) (y ^ 3)) ^ (4 / 3 : ℝ) := by
  have hout := pairMean_fourth_nonneg (mix x y) (mix y x)
  have h := Real.rpow_lt_rpow (Real.rpow_nonneg hout (3 / 4)) (oneBit_cubed_norm_lt hx hy hxy)
    (by norm_num : 0 < (4 / 3 : ℝ))
  rw [← Real.rpow_mul hout, show (3 / 4 : ℝ) * (4 / 3) = 1 by norm_num,
    Real.rpow_one] at h
  exact h

private theorem cube_rpow_four_thirds {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 3) ^ (4 / 3 : ℝ) = x ^ 4 := by
  rw [← Real.rpow_natCast_mul hx 3,
    show ((3 : ℕ) : ℝ) * (4 / 3) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- The mixed-norm interchange after cubing both norms. -/
private theorem mixed_norm_minkowski {x00 x01 x10 x11 : ℝ}
    (h00 : 0 ≤ x00) (h01 : 0 ≤ x01) (h10 : 0 ≤ x10) (h11 : 0 ≤ x11) :
    (pairMean ((pairMean (x00 ^ 3) (x10 ^ 3)) ^ (4 / 3 : ℝ))
      ((pairMean (x01 ^ 3) (x11 ^ 3)) ^ (4 / 3 : ℝ))) ^ (3 / 4 : ℝ) ≤
    pairMean ((pairMean (x00 ^ 4) (x01 ^ 4)) ^ (3 / 4 : ℝ))
      ((pairMean (x10 ^ 4) (x11 ^ 4)) ^ (3 / 4 : ℝ)) := by
  let f : Fin 2 → ℝ := ![x00 ^ 3, x01 ^ 3]
  let g : Fin 2 → ℝ := ![x10 ^ 3, x11 ^ 3]
  have hf : ∀ i : Fin 2, 0 ≤ f i :=
    Fin.forall_fin_two.mpr ⟨pow_nonneg h00 3, pow_nonneg h01 3⟩
  have hg : ∀ i : Fin 2, 0 ≤ g i :=
    Fin.forall_fin_two.mpr ⟨pow_nonneg h10 3, pow_nonneg h11 3⟩
  have h := Real.Lp_add_le_of_nonneg (s := (Finset.univ : Finset (Fin 2)))
    (f := f) (g := g) (p := (4 / 3 : ℝ)) (by norm_num)
    (fun i _ => hf i) (fun i _ => hg i)
  have hsum : ((x00 ^ 3 + x10 ^ 3) ^ (4 / 3 : ℝ) +
      (x01 ^ 3 + x11 ^ 3) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) ≤
      (x00 ^ 4 + x01 ^ 4) ^ (3 / 4 : ℝ) + (x10 ^ 4 + x11 ^ 4) ^ (3 / 4 : ℝ) := by
    simpa only [Fin.sum_univ_two, f, g, Matrix.cons_val_zero, Matrix.cons_val_one,
      show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num,
      cube_rpow_four_thirds h00, cube_rpow_four_thirds h01,
      cube_rpow_four_thirds h10, cube_rpow_four_thirds h11] using h
  -- The two sides of the normalized inequality have the same denominator.
  have htwo : (0 : ℝ) ≤ 2 := by norm_num
  have hcol₀ := add_nonneg (pow_nonneg h00 3) (pow_nonneg h10 3)
  have hcol₁ := add_nonneg (pow_nonneg h01 3) (pow_nonneg h11 3)
  have hrow₀ := add_nonneg (pow_nonneg h00 4) (pow_nonneg h01 4)
  have hrow₁ := add_nonneg (pow_nonneg h10 4) (pow_nonneg h11 4)
  unfold pairMean
  rw [Real.div_rpow hcol₀ htwo, Real.div_rpow hcol₁ htwo,
    ← add_div _ _ ((2 : ℝ) ^ (4 / 3 : ℝ)), div_div,
    Real.div_rpow (add_nonneg (Real.rpow_nonneg hcol₀ _) (Real.rpow_nonneg hcol₁ _))
      (mul_nonneg (Real.rpow_nonneg htwo _) htwo),
    Real.mul_rpow (Real.rpow_nonneg htwo (4 / 3)) htwo, ← Real.rpow_mul htwo,
    show (4 / 3 : ℝ) * (3 / 4) = 1 by norm_num, Real.rpow_one,
    Real.div_rpow hrow₀ htwo, Real.div_rpow hrow₁ htwo,
    ← add_div _ _ ((2 : ℝ) ^ (3 / 4 : ℝ)), div_div,
    mul_comm (2 : ℝ) ((2 : ℝ) ^ (3 / 4 : ℝ))]
  exact div_le_div_of_nonneg_right hsum (mul_nonneg (Real.rpow_nonneg htwo _) htwo)

private theorem endpointClassical_cubed_norm_bounds (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (((∑ i : Fin 4, endpointClassical x i ^ 4) / 4) ^ (3 / 4 : ℝ) ≤
      (∑ i : Fin 4, x i ^ 3) / 4) ∧
    ((((∑ i : Fin 4, endpointClassical x i ^ 4) / 4) ^ (3 / 4 : ℝ) =
      (∑ i : Fin 4, x i ^ 3) / 4) → ∀ i, x i = x 0) := by
  -- First apply noise in the second bit, keeping the order 00, 01, 10, 11.
  let g00 := mix (x 0) (x 1)
  let g01 := mix (x 1) (x 0)
  let g10 := mix (x 2) (x 3)
  let g11 := mix (x 3) (x 2)
  have hg00 : 0 ≤ g00 := mix_nonneg (hx 0) (hx 1)
  have hg01 : 0 ≤ g01 := mix_nonneg (hx 1) (hx 0)
  have hg10 : 0 ≤ g10 := mix_nonneg (hx 2) (hx 3)
  have hg11 : 0 ≤ g11 := mix_nonneg (hx 3) (hx 2)
  have h00 : endpointClassical x 0 = mix g00 g10 := by
    simp [endpointClassical, mix, g00, g10] <;> ring
  have h01 : endpointClassical x 1 = mix g01 g11 := by
    simp [endpointClassical, mix, g01, g11] <;> ring
  have h10 : endpointClassical x 2 = mix g10 g00 := by
    simp [endpointClassical, mix, g10, g00] <;> ring
  have h11 : endpointClassical x 3 = mix g11 g01 := by
    simp [endpointClassical, mix, g11, g01] <;> ring
  have hout : (∑ i : Fin 4, endpointClassical x i ^ 4) / 4 =
      pairMean (pairMean (mix g00 g10 ^ 4) (mix g10 g00 ^ 4))
        (pairMean (mix g01 g11 ^ 4) (mix g11 g01 ^ 4)) := by
    rw [Fin.sum_univ_four, h00, h01, h10, h11]
    unfold pairMean
    ring
  have hin : (∑ i : Fin 4, x i ^ 3) / 4 =
      pairMean (pairMean (x 0 ^ 3) (x 1 ^ 3)) (pairMean (x 2 ^ 3) (x 3 ^ 3)) := by
    rw [Fin.sum_univ_four]
    unfold pairMean
    ring
  rw [hout, hin]
  have hcol₀ := oneBit_fourth_moment_le hg00 hg10
  have hcol₁ := oneBit_fourth_moment_le hg01 hg11
  have hout_nonneg := pairMean_nonneg
    (pairMean_fourth_nonneg (mix g00 g10) (mix g10 g00))
    (pairMean_fourth_nonneg (mix g01 g11) (mix g11 g01))
  have hfirst := Real.rpow_le_rpow hout_nonneg (pairMean_mono hcol₀ hcol₁)
    (by norm_num : 0 ≤ (3 / 4 : ℝ))
  have hmiddle := mixed_norm_minkowski hg00 hg01 hg10 hg11
  have hrow₀ := oneBit_cubed_norm_le (hx 0) (hx 1)
  have hrow₁ := oneBit_cubed_norm_le (hx 2) (hx 3)
  have hlast := pairMean_mono hrow₀ hrow₁
  refine ⟨hfirst.trans (hmiddle.trans hlast), ?_⟩
  intro heq
  -- A strict comparison in either original row makes the final step strict.
  have hrows : x 0 = x 1 ∧ x 2 = x 3 := by
    by_contra hne
    have hlast_lt := pairMean_lt_of_lt hrow₀ hrow₁
      ((not_and_or.mp hne).imp (oneBit_cubed_norm_lt (hx 0) (hx 1))
        (oneBit_cubed_norm_lt (hx 2) (hx 3)))
    exact (hfirst.trans_lt (hmiddle.trans_lt hlast_lt)).ne heq
  have hg00_eq : g00 = x 0 := by
    change mix (x 0) (x 1) = x 0
    rw [← hrows.1, mix_self]
  have hg01_eq : g01 = x 1 := by
    change mix (x 1) (x 0) = x 1
    rw [hrows.1, mix_self]
  have hg10_eq : g10 = x 2 := by
    change mix (x 2) (x 3) = x 2
    rw [← hrows.2, mix_self]
  have hg11_eq : g11 = x 3 := by
    change mix (x 3) (x 2) = x 3
    rw [hrows.2, mix_self]
  -- A strict comparison in either column after row mixing makes the first step strict.
  have hcols : g00 = g10 ∧ g01 = g11 := by
    by_contra hne
    have hfirst_lt := Real.rpow_lt_rpow hout_nonneg
      (pairMean_lt_of_lt hcol₀ hcol₁
        ((not_and_or.mp hne).imp (oneBit_fourth_moment_lt hg00 hg10)
          (oneBit_fourth_moment_lt hg01 hg11)))
      (by norm_num : 0 < (3 / 4 : ℝ))
    exact (hfirst_lt.trans_le (hmiddle.trans hlast)).ne heq
  have hcol_left : x 0 = x 2 := by simpa only [hg00_eq, hg10_eq] using hcols.1
  have hcol_right : x 1 = x 3 := by simpa only [hg01_eq, hg11_eq] using hcols.2
  have hcases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  intro i
  rcases hcases i with rfl | rfl | rfl | rfl
  · rfl
  · exact hrows.1.symm
  · exact hcol_left.symm
  · exact hcol_right.symm.trans hrows.1.symm

private theorem endpointClassical_cubed_norm_le (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ((∑ i : Fin 4, endpointClassical x i ^ 4) / 4) ^ (3 / 4 : ℝ) ≤
      (∑ i : Fin 4, x i ^ 3) / 4 :=
  (endpointClassical_cubed_norm_bounds x hx).1

/-- The exact normalized moment inequality for `endpointClassical` at `lambda = √(2/3)`. -/
theorem endpointClassical_moment_le (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ((∑ i : Fin 4, endpointClassical x i ^ 4) / 4) ^ 3 ≤
      ((∑ i : Fin 4, x i ^ 3) / 4) ^ 4 := by
  have hout : 0 ≤ (∑ i : Fin 4, endpointClassical x i ^ 4) / 4 :=
    div_nonneg (Finset.sum_nonneg fun i _ => by positivity) (by norm_num)
  have h := pow_le_pow_left₀ (Real.rpow_nonneg hout (3 / 4))
    (endpointClassical_cubed_norm_le x hx) 4
  rw [← Real.rpow_mul_natCast hout,
    show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  exact h

/-- The normalized moment inequality is strict for every nonconstant nonnegative input. -/
theorem endpointClassical_moment_lt (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hnonconst : ¬ ∀ i, x i = x 0) :
    ((∑ i : Fin 4, endpointClassical x i ^ 4) / 4) ^ 3 <
      ((∑ i : Fin 4, x i ^ 3) / 4) ^ 4 := by
  obtain ⟨hle, heq⟩ := endpointClassical_cubed_norm_bounds x hx
  have hstrict := lt_of_le_of_ne hle (fun h => hnonconst (heq h))
  have hout : 0 ≤ (∑ i : Fin 4, endpointClassical x i ^ 4) / 4 :=
    div_nonneg (Finset.sum_nonneg fun i _ => by positivity) (by norm_num)
  have h := pow_lt_pow_left₀ hstrict (Real.rpow_nonneg hout (3 / 4)) (by decide : (4 : ℕ) ≠ 0)
  rw [← Real.rpow_mul_natCast hout,
    show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  exact h

/-- The normalized `3 → 4` estimate for the endpoint's classical noise matrix. -/
theorem endpointClassical_three_to_four (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ((∑ i : Fin 4, endpointClassical x i ^ 4) / 4) ^ (1 / 4 : ℝ) ≤
      ((∑ i : Fin 4, x i ^ 3) / 4) ^ (1 / 3 : ℝ) := by
  have hout : 0 ≤ (∑ i : Fin 4, endpointClassical x i ^ 4) / 4 :=
    div_nonneg (Finset.sum_nonneg fun i _ => by positivity) (by norm_num)
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hout (3 / 4))
    (endpointClassical_cubed_norm_le x hx) (by norm_num : 0 ≤ (1 / 3 : ℝ))
  rw [← Real.rpow_mul hout, show (3 / 4 : ℝ) * (1 / 3) = 1 / 4 by norm_num] at h
  exact h

end WuRankOneEndpointFloor
