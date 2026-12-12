/- GID: D5/S3/Quantum/PureState/TrineSingleFlagMean
   generality: G
   mirror-B: D5/B/S3/Quantum/PureState/TrineSingleFlagMean
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp mean success and equality for one-dimensional trine cloning flags. -/

import D5.S3.Quantum.PureState.TrineHeraldedCloning

set_option autoImplicit false

namespace D5.S3.Quantum.PureState.TrineSingleFlagMean

open Matrix D5.S3.Quantum.PureState.TrineHeraldedCloning
open scoped ComplexOrder

noncomputable section

private theorem phase_unit (ω : ℂ) (hw : IsPrimitiveRoot ω 3) (j : Fin 3) :
    ω ^ j.val * star (ω ^ j.val) = 1 := by
  change ω ^ j.val * (starRingEnd ℂ) (ω ^ j.val) = 1
  rw [Complex.mul_conj', norm_pow, hw.norm'_eq_one (by decide)]
  simp

private theorem mode_entry (ω : ℂ) (i j : Fin 3) :
    outerGram (trineMode ω) i j = (star (ω ^ i.val) * ω ^ j.val) / 3 := by
  simp only [outerGram, vecMulVec_apply, Pi.star_apply, trineMode, star_mul',
    star_inv₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  have hs : (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) ^ 2 = (3 : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  norm_num only [Complex.ofReal_ofNat] at hs
  calc
    _ = (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) ^ 2 *
        ((starRingEnd ℂ) (ω ^ i.val) * ω ^ j.val) := by ring
    _ = _ := by rw [hs]; ring

private theorem trine_residual_formula (ω : ℂ) (hw : IsPrimitiveRoot ω 3)
    (S : Matrix (Fin 3) (Fin 3) ℂ) :
    gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1 =
      (3 / 4 : ℂ) • (1 + outerGram (trineMode ω)) -
        (9 / 8 : ℂ) • diagonal S.diag + (1 / 8 : ℂ) • S := by
  obtain ⟨hA, hB⟩ := trine_copy_grams ω hw
  rw [hA, hB]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [gramResidual, outerGram, vecMulVec_apply]
    ring
  · simp [gramResidual, outerGram, vecMulVec_apply, one_apply_ne hij, diagonal_apply_ne _ hij]

private def flatResidual (x : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  diagonal (fun i => ((9 * (1 - Complex.normSq (x i)) : ℝ) : ℂ)) +
    (3 : ℂ) • outerGram (fun _ => 1) + outerGram x

private def amplitudeMass (x : Fin 3 → ℂ) : ℝ :=
  ∑ i, Complex.normSq (x i)

private theorem flatResidual_reindex (x : Fin 3 → ℂ) (σ : Fin 3 ≃ Fin 3) :
    (flatResidual (x ∘ σ)).PosSemidef ↔ (flatResidual x).PosSemidef := by
  have he : flatResidual (x ∘ σ) = (flatResidual x).submatrix σ σ := by
    ext i j
    simp [flatResidual, outerGram, vecMulVec_apply, diagonal_apply, σ.injective.eq_iff]
  rw [he]
  constructor
  · intro h
    simpa only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
      using h.submatrix σ.symm
  · exact fun h => h.submatrix σ

private theorem amplitudeMass_reindex (x : Fin 3 → ℂ) (σ : Fin 3 ≃ Fin 3) :
    amplitudeMass (x ∘ σ) = amplitudeMass x :=
  Equiv.sum_comp σ (fun i => Complex.normSq (x i))

private theorem flat_compression (x : Fin 3 → ℂ) (h : (flatResidual x).PosSemidef) :
    (12 - 9 * Complex.normSq (x 0)) * Complex.normSq (x 1 - x 2) ≥
      9 * (12 - 8 * Complex.normSq (x 0)) * (amplitudeMass x - 2 - Complex.normSq (x 0)) := by
  let B : Matrix (Fin 3) (Fin 2) ℂ := !![1, 0; 0, 1; 0, -1]
  have hd := (h.conjTranspose_mul_mul_same B).det_nonneg
  have hr := (Complex.nonneg_iff.mp hd).1
  rw [det_fin_two] at hr
  simp [B, flatResidual, outerGram, vecMulVec_apply, Matrix.mul_apply, Fin.sum_univ_three,
    diagonal_apply, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] at hr
  simp only [amplitudeMass, Fin.sum_univ_three, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im]
  linear_combination hr

private theorem flat_compression_gap (x : Fin 3 → ℂ) (h : (flatResidual x).PosSemidef) :
    12 * (amplitudeMass x - 10 / 3) ≤
      (12 - 9 * Complex.normSq (x 0)) *
        (Complex.normSq (x 1 - x 2) - 8 * (amplitudeMass x - 2 - Complex.normSq (x 0)) -
          4 / 3) := by
  have hc := flat_compression x h
  linear_combination hc

private theorem flat_large_test (x : Fin 3 → ℂ) (h : (flatResidual x).PosSemidef) :
    0 ≤ 135 * (1 - Complex.normSq (x 1)) -
      (11979 / 13) * (Complex.normSq (x 0) - 169 / 121) -
      65 * Complex.normSq (x 1 + (11 / 13 : ℂ) * x 0) := by
  have hr := (Complex.nonneg_iff.mp
    (h.dotProduct_mulVec_nonneg (![(-11 : ℂ), 5, 0] : Fin 3 → ℂ))).1
  simp [flatResidual, outerGram, vecMulVec_apply, dotProduct, mulVec, Fin.sum_univ_three,
    diagonal_apply, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] at hr
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  linear_combination hr

private theorem flat_large_gap (x : Fin 3 → ℂ) (h : (flatResidual x).PosSemidef) :
    (23958 / 13 - 135) * (Complex.normSq (x 0) - 169 / 121) +
        65 * (Complex.normSq (x 1 + (11 / 13 : ℂ) * x 0) +
          Complex.normSq (x 2 + (11 / 13 : ℂ) * x 0)) ≤
      135 * ((2 + 169 / 121) - amplitudeMass x) := by
  have h₁ := flat_large_test x h
  have h₂ := flat_large_test (x ∘ Equiv.swap (1 : Fin 3) 2)
    ((flatResidual_reindex x _).mpr h)
  have h₀ : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  simp only [Function.comp_apply, Equiv.swap_apply_left, h₀] at h₂
  simp only [amplitudeMass, Fin.sum_univ_three]
  linear_combination h₁ + h₂

private theorem flat_small_mass (x : Fin 3 → ℂ) (h : (flatResidual x).PosSemidef)
    (hx : ∀ i, Complex.normSq (x i) < 169 / 121) :
    amplitudeMass x < 2 + 169 / 121 := by
  by_cases hm : ∃ i, 4 / 3 < Complex.normSq (x i)
  · obtain ⟨i, hi⟩ := hm
    let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 i
    have hσ : (x ∘ σ) 0 = x i := by simp [σ]
    have hc := flat_compression (x ∘ σ) ((flatResidual_reindex x σ).mpr h)
    rw [hσ, amplitudeMass_reindex] at hc
    have hd := mul_nonpos_of_nonpos_of_nonneg (show 12 - 9 * Complex.normSq (x i) ≤ 0 by linarith)
      (Complex.normSq_nonneg (x (σ 1) - x (σ 2)))
    have hp : 0 < 9 * (12 - 8 * Complex.normSq (x i)) := by linarith [hx i]
    have hle : amplitudeMass x - 2 - Complex.normSq (x i) ≤ 0 :=
      nonpos_of_mul_nonpos_right (hc.trans hd) hp
    linarith [hx i]
  · push Not at hm
    by_contra! hL
    have positive_bracket (y : Fin 3 → ℂ) (hy : (flatResidual y).PosSemidef)
        (hzero : Complex.normSq (y 0) ≤ 4 / 3) (hMass : amplitudeMass y = amplitudeMass x) :
        0 < Complex.normSq (y 1 - y 2) -
          8 * (amplitudeMass x - 2 - Complex.normSq (y 0)) - 4 / 3 := by
      have hg := flat_compression_gap y hy
      rw [hMass] at hg
      exact pos_of_mul_pos_right (lt_of_lt_of_le (by linarith) hg) (by linarith)
    let σ : Fin 3 ≃ Fin 3 := Equiv.addRight 1
    let τ : Fin 3 ≃ Fin 3 := Equiv.addRight 2
    have h₀ := positive_bracket x h (hm 0) rfl
    have h₁ := positive_bracket (x ∘ σ) ((flatResidual_reindex x σ).mpr h)
      (hm 1) (amplitudeMass_reindex x σ)
    have h₂ := positive_bracket (x ∘ τ) ((flatResidual_reindex x τ).mpr h)
      (hm 2) (amplitudeMass_reindex x τ)
    change 0 < Complex.normSq (x 2 - x 0) -
      8 * (amplitudeMass x - 2 - Complex.normSq (x 1)) - 4 / 3 at h₁
    change 0 < Complex.normSq (x 0 - x 1) -
      8 * (amplitudeMass x - 2 - Complex.normSq (x 2)) - 4 / 3 at h₂
    have hsum :
        Complex.normSq (x 1 - x 2) + Complex.normSq (x 2 - x 0) +
          Complex.normSq (x 0 - x 1) =
        3 * amplitudeMass x - Complex.normSq (x 0 + x 1 + x 2) := by
      simp [amplitudeMass, Fin.sum_univ_three, Complex.normSq_apply]
      ring
    have hbrackets : 0 < Complex.normSq (x 1 - x 2) + Complex.normSq (x 2 - x 0) +
        Complex.normSq (x 0 - x 1) - 16 * amplitudeMass x + 44 := by
      have hmass : amplitudeMass x =
          Complex.normSq (x 0) + Complex.normSq (x 1) + Complex.normSq (x 2) := by
        simp [amplitudeMass, Fin.sum_univ_three, add_assoc]
      linarith
    linarith [Complex.normSq_nonneg (x 0 + x 1 + x 2)]

private theorem flat_mass_bound (x : Fin 3 → ℂ) (h : (flatResidual x).PosSemidef) :
    amplitudeMass x ≤ 2 + 169 / 121 := by
  by_cases hx : ∀ i, Complex.normSq (x i) < 169 / 121
  · exact (flat_small_mass x h hx).le
  · push Not at hx
    obtain ⟨i, hi⟩ := hx
    let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 i
    have hσ : (x ∘ σ) 0 = x i := by simp [σ]
    have hg := flat_large_gap (x ∘ σ) ((flatResidual_reindex x σ).mpr h)
    rw [hσ, amplitudeMass_reindex] at hg
    have ha := mul_nonneg (show (0 : ℝ) ≤ 23958 / 13 - 135 by norm_num) (sub_nonneg.mpr hi)
    have hb := Complex.normSq_nonneg ((x ∘ σ) 1 + (11 / 13 : ℂ) * (x ∘ σ) 0)
    have hc := Complex.normSq_nonneg ((x ∘ σ) 2 + (11 / 13 : ℂ) * (x ∘ σ) 0)
    rw [hσ] at hb hc
    linarith

private theorem flat_mass_eq_iff (x : Fin 3 → ℂ) :
    ((flatResidual x).PosSemidef ∧ amplitudeMass x = 2 + 169 / 121) ↔
      ∃ i : Fin 3, ∃ u : ℂ, Complex.normSq u = 1 ∧
        ∀ j, x j = (if j = i then (-13 / 11 : ℂ) else 1) * u := by
  constructor
  · rintro ⟨h, hmass⟩
    have hx : ∃ i, 169 / 121 ≤ Complex.normSq (x i) := by
      by_contra! hs
      exact (flat_small_mass x h hs).ne hmass
    obtain ⟨i, hi⟩ := hx
    let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 i
    let y : Fin 3 → ℂ := x ∘ σ
    have hy₀ : y 0 = x i := by simp [y, σ]
    have hg := flat_large_gap y ((flatResidual_reindex x σ).mpr h)
    rw [amplitudeMass_reindex x σ, hmass, hy₀, sub_self, mul_zero] at hg
    have ha := mul_nonneg (show (0 : ℝ) ≤ 23958 / 13 - 135 by norm_num) (sub_nonneg.mpr hi)
    have hb := Complex.normSq_nonneg (y 1 + (11 / 13 : ℂ) * x i)
    have hc := Complex.normSq_nonneg (y 2 + (11 / 13 : ℂ) * x i)
    have ht : Complex.normSq (x i) = 169 / 121 := by linarith
    have h₁ : y 1 + (11 / 13 : ℂ) * x i = 0 :=
      Complex.normSq_eq_zero.mp (by linarith)
    have h₂ : y 2 + (11 / 13 : ℂ) * x i = 0 :=
      Complex.normSq_eq_zero.mp (by linarith)
    refine ⟨i, -(11 / 13 : ℂ) * x i, ?_, ?_⟩
    · rw [Complex.normSq_mul, ht]
      norm_num [Complex.normSq_apply, Complex.div_re, Complex.div_im]
    · intro j
      obtain ⟨k, rfl⟩ := σ.surjective j
      have he : σ k = i ↔ k = 0 := by
        rw [← show σ 0 = i by simp [σ], σ.injective.eq_iff]
      change y k = (if σ k = i then (-13 / 11 : ℂ) else 1) * _
      simp only [he]
      fin_cases k
      · change y 0 = (if (0 : Fin 3) = 0 then _ else _) * _
        rw [hy₀, ite_eq_left rfl]
        ring
      · change y 1 = (if (1 : Fin 3) = 0 then _ else _) * _
        simpa using eq_neg_of_add_eq_zero_left h₁
      · change y 2 = (if (2 : Fin 3) = 0 then _ else _) * _
        simpa using eq_neg_of_add_eq_zero_left h₂
  · rintro ⟨i, u, hu, hform⟩
    have hs (j : Fin 3) : Complex.normSq (x j) = if j = i then 169 / 121 else 1 := by
      rw [hform, Complex.normSq_mul, hu, mul_one]
      split_ifs <;> norm_num [Complex.normSq_apply, Complex.div_re, Complex.div_im]
    have houter (j k : Fin 3) : x j * star (x k) =
        (if j = i then (-13 / 11 : ℂ) else 1) * (if k = i then (-13 / 11 : ℂ) else 1) := by
      have hunit : u * star u = 1 := by
        simpa [Complex.star_def, hu] using Complex.mul_conj u
      let c (j : Fin 3) : ℂ := if j = i then -13 / 11 else 1
      have hc : star (c k) = c k := by
        dsimp only [c]
        split_ifs <;> simp
      change x j * star (x k) = c j * c k
      rw [hform j, hform k]
      change (c j * u) * star (c k * u) = c j * c k
      rw [star_mul', hc]
      calc
        _ = c j * c k * (u * star u) := by ring
        _ = _ := by rw [hunit, mul_one]
    let v : Fin 3 → ℂ := fun j => if j = i then 10 / 11 else 2
    have he : flatResidual x = outerGram v := by
      ext j k
      by_cases h : j = k
      · subst k
        simp only [flatResidual, outerGram, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          vecMulVec_apply, Pi.star_apply, diagonal_apply_eq, star_one, mul_one, hs, houter, v]
        split_ifs <;> push_cast <;> norm_num
      · simp only [flatResidual, outerGram, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          vecMulVec_apply, Pi.star_apply, diagonal_apply_ne _ h, star_one, mul_one, zero_add,
          houter, v]
        split_ifs with hj hk <;> norm_num
        exact (h (hj.trans hk.symm)).elim
    refine ⟨he ▸ posSemidef_vecMulVec_self_star v, ?_⟩
    simp only [amplitudeMass, hs]
    fin_cases i <;> norm_num [Fin.sum_univ_three]

private def flatAmplitude (ω : ℂ) (z : Fin 3 → ℂ) (j : Fin 3) : ℂ :=
  (Real.sqrt (3 / 2) : ℂ) * (ω ^ j.val * z j)

private theorem phase_normSq (ω : ℂ) (hw : IsPrimitiveRoot ω 3) (j : Fin 3) :
    Complex.normSq (ω ^ j.val) = 1 := by
  have h := phase_unit ω hw j
  change ω ^ j.val * (starRingEnd ℂ) (ω ^ j.val) = 1 at h
  rw [Complex.mul_conj] at h
  exact_mod_cast h

private theorem flatAmplitude_normSq (ω : ℂ) (hw : IsPrimitiveRoot ω 3)
    (z : Fin 3 → ℂ) (j : Fin 3) :
    Complex.normSq (flatAmplitude ω z j) = (3 / 2) * Complex.normSq (z j) := by
  rw [flatAmplitude, Complex.normSq_mul, Complex.normSq_mul, phase_normSq ω hw j, one_mul,
    Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)]

private theorem flatAmplitude_mass (ω : ℂ) (hw : IsPrimitiveRoot ω 3) (z : Fin 3 → ℂ) :
    amplitudeMass (flatAmplitude ω z) = (3 / 2) * (outerGram z).trace.re := by
  simp only [amplitudeMass, flatAmplitude_normSq ω hw, ← Finset.mul_sum, trace,
    diag_apply, outerGram, vecMulVec_apply, Pi.star_apply, Complex.re_sum, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re]

private theorem flatAmplitude_psd (ω : ℂ) (hw : IsPrimitiveRoot ω 3)
    (z : Fin 3 → ℂ) :
    (flatResidual (flatAmplitude ω z)).PosSemidef ↔
      (gramResidual (twoCopyGram ω) (threeCopyGram ω) (outerGram z) 1).PosSemidef := by
  let D : Matrix (Fin 3) (Fin 3) ℂ := diagonal fun j => ω ^ j.val
  let R := gramResidual (twoCopyGram ω) (threeCopyGram ω) (outerGram z) 1
  have hunit : Dᴴ * D = 1 := by
    simp only [D, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    simp only [Pi.star_apply]
    rw [mul_comm, phase_unit ω hw j]
  have hs : ((Real.sqrt (3 / 2) : ℝ) : ℂ) * (Real.sqrt (3 / 2) : ℂ) = 3 / 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    norm_num
  have he : flatResidual (flatAmplitude ω z) = D * ((12 : ℂ) • R) * Dᴴ := by
    have hout (i j : Fin 3) : flatAmplitude ω z i * star (flatAmplitude ω z j) =
        (3 / 2 : ℂ) * (ω ^ i.val * star (ω ^ j.val)) * (z i * star (z j)) := by
      simp only [flatAmplitude, star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [← hs]
      ring
    have hmode (i j : Fin 3) :
        trineMode ω i * star (trineMode ω j) = star (ω ^ i.val) * ω ^ j.val / 3 :=
      mode_entry ω i j
    ext i j
    simp only [D, diagonal_conjTranspose, diagonal_mul, mul_diagonal, Matrix.smul_apply,
      smul_eq_mul, R, trine_residual_formula ω hw, flatResidual, Matrix.add_apply, Matrix.sub_apply, outerGram,
      vecMulVec_apply, Pi.star_apply, flatAmplitude_normSq ω hw, star_one, mul_one, hout, hmode]
    have hp (k : Fin 3) : ω ^ k.val * star (ω ^ k.val) = 1 := phase_unit ω hw k
    by_cases hij : i = j
    · subst j
      simp only [diagonal_apply_eq, one_apply_eq, hp, diag_apply, vecMulVec_apply,
        Pi.star_apply]
      have hphase := (mul_comm (star (ω ^ i.val)) (ω ^ i.val)).trans (hp i)
      rw [hphase]
      conv_rhs => rw [mul_comm (ω ^ i.val), mul_assoc, hp, mul_one]
      simp only [Complex.star_def, Complex.mul_conj]
      push_cast
      ring
    · simp only [diagonal_apply_ne _ hij, one_apply_ne hij, zero_add, mul_zero, sub_zero]
      calc
        _ = 3 * ((ω ^ i.val * star (ω ^ i.val)) * (ω ^ j.val * star (ω ^ j.val))) +
              (3 / 2 : ℂ) * (ω ^ i.val * star (ω ^ j.val)) * (z i * star (z j)) := by
                rw [hp, hp]
                ring
        _ = _ := by ring
  rw [he]
  constructor
  · intro h
    have hscaled : ((12 : ℂ) • R).PosSemidef := by
      have hc := h.conjTranspose_mul_mul_same D
      rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, hunit, one_mul, Matrix.mul_assoc,
        hunit, mul_one] at hc
    have hcancel : (1 / 12 : ℂ) • ((12 : ℂ) • R) = R := by
      rw [smul_smul]
      norm_num
    change R.PosSemidef
    rw [← hcancel]
    exact hscaled.smul (by norm_num [Complex.nonneg_iff])
  · intro h
    have hscale : (0 : ℂ) ≤ 12 := by norm_num [Complex.nonneg_iff]
    exact (h.smul hscale).mul_mul_conjTranspose_same D

/-- The mean success probability for a feasible one-dimensional success Gram is at most
274/363, with arbitrary label-dependent probabilities and complex amplitudes. -/
theorem one_dimensional_mean_success_bound (ω : ℂ) (hw : IsPrimitiveRoot ω 3)
    (z : Fin 3 → ℂ)
    (hR : (gramResidual (twoCopyGram ω) (threeCopyGram ω) (outerGram z) 1).PosSemidef) :
    (outerGram z).trace.re / 3 ≤ 274 / 363 := by
  have hm := flat_mass_bound _ ((flatAmplitude_psd ω hw z).mpr hR)
  rw [flatAmplitude_mass ω hw] at hm
  linarith

/-- Equality at mean success 274/363 holds exactly when the rescaled amplitudes in
the flat Fourier gauge are a permutation of (1, 1, −13/11) times a common unit phase. -/
theorem one_dimensional_mean_success_eq_iff (ω : ℂ) (hw : IsPrimitiveRoot ω 3)
    (z : Fin 3 → ℂ) :
    ((gramResidual (twoCopyGram ω) (threeCopyGram ω) (outerGram z) 1).PosSemidef ∧
      (outerGram z).trace.re / 3 = 274 / 363) ↔
      ∃ i : Fin 3, ∃ u : ℂ, Complex.normSq u = 1 ∧
        ∀ j, (Real.sqrt (3 / 2) : ℂ) * (ω ^ j.val * z j) =
          (if j = i then (-13 / 11 : ℂ) else 1) * u := by
  have hmass : (outerGram z).trace.re / 3 = 274 / 363 ↔
      amplitudeMass (flatAmplitude ω z) = 2 + 169 / 121 := by
    rw [flatAmplitude_mass ω hw]
    constructor <;> intro h <;> linarith
  rw [hmass, ← flatAmplitude_psd ω hw z]
  exact flat_mass_eq_iff (flatAmplitude ω z)

#print axioms one_dimensional_mean_success_bound
#print axioms one_dimensional_mean_success_eq_iff

end

end D5.S3.Quantum.PureState.TrineSingleFlagMean
