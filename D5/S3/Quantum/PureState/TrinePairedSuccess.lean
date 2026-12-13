/- GID: D5/S3/Quantum/PureState/TrinePairedSuccess
   generality: G
   mirror-B: D5/B/S3/Quantum/PureState/TrinePairedSuccess
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Optimal paired trine success and all compatible third-label probabilities. -/

import D5.S3.Quantum.PureState.TrineHeraldedCloning

set_option autoImplicit false

namespace D5.S3.Quantum.PureState.TrinePairedSuccess

open Matrix TrineHeraldedCloning
open scoped ComplexOrder

noncomputable section

private def gauge (d : Fin 3 → ℂ) (σ : Fin 3 ≃ Fin 3)
    (M : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => d i * M (σ i) (σ j) * star (d j)

private theorem gauge_psd (d : Fin 3 → ℂ) (σ : Fin 3 ≃ Fin 3)
    {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M.PosSemidef) :
    (gauge d σ M).PosSemidef := by
  have h := (hM.submatrix σ).mul_mul_conjTranspose_same (diagonal d)
  convert h using 1
  ext i j
  simp [gauge, diagonal_conjTranspose, diagonal_mul, mul_diagonal]

private theorem gauge_diag (d : Fin 3 → ℂ) (σ : Fin 3 ≃ Fin 3)
    (hd : ∀ i, d i * star (d i) = 1) (M : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) :
    gauge d σ M i i = M (σ i) (σ i) := by
  unfold gauge
  calc
    _ = (d i * star (d i)) * M (σ i) (σ i) := by ring
    _ = _ := by rw [hd, one_mul]

-- In the reordered phase gauge every off-diagonal input overlap is 1/4.
private theorem gauge_residual (ω : ℂ) (hw : IsPrimitiveRoot ω 3) (σ : Fin 3 ≃ Fin 3)
    (S : Matrix (Fin 3) (Fin 3) ℂ) :
    let d := fun i => ω ^ (σ i).val
    let X := gauge d σ S
    let Y := gauge d σ (gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1)
    ∀ i j, 8 * Y i j = if i = j then 8 - 8 * X i i else 2 + X i j := by
  dsimp only
  have hd (i : Fin 3) : ω ^ (σ i).val * star (ω ^ (σ i).val) = 1 := phase_unit ω hw _
  intro i j
  rw [trine_residual_formula ω hw]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, gauge_diag _ _ hd, gauge_diag _ _ hd]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      one_apply_eq, mode_entry, diagonal_apply_eq, diag_apply]
    rw [mul_comm (star (ω ^ (σ i).val)), hd i]
    ring
  · rw [ite_eq_right hij]
    have hσ : σ i ≠ σ j := fun e => hij (σ.injective e)
    simp only [gauge, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      one_apply_ne hσ, mode_entry, diagonal_apply_ne _ hσ, zero_add, mul_zero, sub_zero]
    calc
      _ = 2 * (ω ^ (σ i).val * star (ω ^ (σ i).val)) *
          (ω ^ (σ j).val * star (ω ^ (σ j).val)) +
          ω ^ (σ i).val * S (σ i) (σ j) * star (ω ^ (σ j).val) := by ring
      _ = _ := by rw [hd, hd, mul_one, mul_one]

private theorem gauge_outer_sum (d : Fin 3 → ℂ) (σ : Fin 3 ≃ Fin 3)
    (hd : ∀ i, d i * star (d i) = 1) (a b : Fin 3 → ℂ) (c f : ℂ) :
    gauge d σ
        (c • outerGram (fun i => star (d (σ.symm i)) * a (σ.symm i)) +
         f • outerGram (fun i => star (d (σ.symm i)) * b (σ.symm i))) =
      c • outerGram a + f • outerGram b := by
  ext i j
  simp only [gauge, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, outerGram, vecMulVec_apply,
    Pi.star_apply, Equiv.symm_apply_apply, star_mul', star_star]
  calc
    _ = (d i * star (d i)) * (d j * star (d j)) *
        (c * (a i * star (a j)) + f * (b i * star (b j))) := by ring
    _ = _ := by rw [hd, hd, one_mul, one_mul]

private theorem gauge_injective (d : Fin 3 → ℂ) (σ : Fin 3 ≃ Fin 3)
    (hd : ∀ i, d i * star (d i) = 1) : Function.Injective (gauge d σ) := by
  intro M N h
  ext i j
  obtain ⟨i, rfl⟩ := σ.surjective i
  obtain ⟨j, rfl⟩ := σ.surjective j
  have he := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => star (d i) * A i j * d j) h
  simp only [gauge] at he
  calc
    M (σ i) (σ j) = star (d i) * (d i * M (σ i) (σ j) * star (d j)) * d j := by
      calc
        _ = (d i * star (d i)) * (d j * star (d j)) * M (σ i) (σ j) := by
          rw [hd, hd, one_mul, one_mul]
        _ = _ := by ring
    _ = star (d i) * (d i * N (σ i) (σ j) * star (d j)) * d j := he
    _ = N (σ i) (σ j) := by
      calc
        _ = (d i * star (d i)) * (d j * star (d j)) * N (σ i) (σ j) := by ring
        _ = _ := by rw [hd, hd, one_mul, one_mul]

-- At the pair optimum both nonnegative quadratic forms vanish.
private theorem paired_gap {X Y : Matrix (Fin 3) (Fin 3) ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hres : ∀ i j, 8 * Y i j = if i = j then 8 - 8 * X i i else 2 + X i j) :
    (X 0 0).re + (X 1 1).re ≤ 12 / 7 ∧
      ((X 0 0).re + (X 1 1).re = 12 / 7 →
        X *ᵥ ![1, 1, 0] = 0 ∧ Y *ᵥ ![1, -1, 0] = 0) := by
  let u : Fin 3 → ℂ := ![1, 1, 0]
  let v : Fin 3 → ℂ := ![1, -1, 0]
  have h00 : 8 * Y 0 0 = 8 - 8 * X 0 0 := by simpa using hres 0 0
  have h11 : 8 * Y 1 1 = 8 - 8 * X 1 1 := by simpa using hres 1 1
  have h01 : 8 * Y 0 1 = 2 + X 0 1 := by simpa using hres 0 1
  have h10 : 8 * Y 1 0 = 2 + X 1 0 := by simpa using hres 1 0
  have hgap : 12 - 7 * (X 0 0 + X 1 1) =
      8 * (star v ⬝ᵥ (Y *ᵥ v)) + (star u ⬝ᵥ (X *ᵥ u)) := by
    norm_num [u, v, dotProduct, mulVec, Fin.sum_univ_succ, Pi.star_apply, Complex.star_def]
    linear_combination -h00 - h11 + h01 + h10
  obtain ⟨hure, huim⟩ := Complex.nonneg_iff.mp (hX.dotProduct_mulVec_nonneg u)
  obtain ⟨hvre, hvim⟩ := Complex.nonneg_iff.mp (hY.dotProduct_mulVec_nonneg v)
  have hre := congrArg Complex.re hgap
  norm_num [Complex.mul_re] at hre
  refine ⟨by linarith, fun heq => ⟨?_, ?_⟩⟩
  · apply hX.dotProduct_mulVec_zero_iff.mp
    exact Complex.ext (by simp only [Complex.zero_re]; linarith) (by simpa using huim.symm)
  · apply hY.dotProduct_mulVec_zero_iff.mp
    exact Complex.ext (by simp only [Complex.zero_re]; linarith) (by simpa using hvim.symm)

private theorem paired_failure {X Y : Matrix (Fin 3) (Fin 3) ℂ} {t : ℝ}
    (hres : ∀ i j, 8 * Y i j = if i = j then 8 - 8 * X i i else 2 + X i j)
    (hx : X = (6 / 7 : ℂ) • outerGram ![1, -1, 0] + (t : ℂ) • outerGram ![0, 0, 1]) :
    Y = (1 / 7 : ℂ) • outerGram ![1, 1, 7 / 4] + ((9 / 16 - t : ℝ) : ℂ) •
      outerGram ![0, 0, 1] := by
  ext i j
  have hij := hres i j
  rw [hx] at hij
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, outerGram, vecMulVec_apply,
      Pi.star_apply] at hij ⊢ <;>
    norm_num [Complex.star_def] at hij ⊢ <;> linear_combination hij / 8

private theorem paired_forms {X Y : Matrix (Fin 3) (Fin 3) ℂ} {t : ℝ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hres : ∀ i j, 8 * Y i j = if i = j then 8 - 8 * X i i else 2 + X i j)
    (hpair : (X 0 0).re + (X 1 1).re = 12 / 7) (ht : (X 2 2).re = t) :
    X = (6 / 7 : ℂ) • outerGram ![1, -1, 0] + (t : ℂ) • outerGram ![0, 0, 1] ∧
    Y = (1 / 7 : ℂ) • outerGram ![1, 1, 7 / 4] + ((9 / 16 - t : ℝ) : ℂ) •
      outerGram ![0, 0, 1] := by
  obtain ⟨hu, hv⟩ := (paired_gap hX hY hres).2 hpair
  have hre (i : Fin 3) : ((X i i).re : ℂ) = X i i :=
    Complex.conj_eq_iff_re.mp (hX.isHermitian.apply i i)
  have h20 : 8 * Y 2 0 = 2 + X 2 0 := by simpa using hres 2 0
  have h21 : 8 * Y 2 1 = 2 + X 2 1 := by simpa using hres 2 1
  have hu' (i : Fin 3) : X i 0 + X i 1 = 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_succ] using congrFun hu i
  have hv' : Y 2 0 - Y 2 1 = 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_succ, sub_eq_add_neg] using congrFun hv 2
  -- The two null vectors force the third success label to decouple from the pair.
  have h20zero : X 2 0 = 0 := by linear_combination (hu' 2 + 8 * hv' - h20 + h21) / 2
  have h21zero : X 2 1 = 0 := by linear_combination hu' 2 - h20zero
  have h01 : X 0 1 = - X 0 0 := by linear_combination hu' 0
  have h10 : X 1 0 = - X 0 0 := by
    rw [← hX.isHermitian.apply 1 0, h01, star_neg, hX.isHermitian.apply 0 0]
  have h11 : X 1 1 = X 0 0 := by linear_combination hu' 1 - h10
  have h00 : X 0 0 = 6 / 7 := by
    have h := congrArg Complex.re h11
    rw [← hre 0, show (X 0 0).re = 6 / 7 by linarith]
    norm_num
  have h02 : X 0 2 = 0 := by rw [← hX.isHermitian.apply 0 2, h20zero, star_zero]
  have h12 : X 1 2 = 0 := by rw [← hX.isHermitian.apply 1 2, h21zero, star_zero]
  have h22 : X 2 2 = t := by rw [← hre 2, ht]
  have hx : X = (6 / 7 : ℂ) • outerGram ![1, -1, 0] + (t : ℂ) • outerGram ![0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, outerGram, vecMulVec_apply,
        Pi.star_apply] <;>
      norm_num [Complex.star_def,
        h01, h10, h11, h00, h02, h12, h20zero, h21zero, h22]
  exact ⟨hx, paired_failure hres hx⟩

private theorem paired_interval {X Y : Matrix (Fin 3) (Fin 3) ℂ} {t : ℝ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (ht : (X 2 2).re = t)
    (hy : Y = (1 / 7 : ℂ) • outerGram ![1, 1, 7 / 4] + ((9 / 16 - t : ℝ) : ℂ) •
      outerGram ![0, 0, 1]) : 0 ≤ t ∧ t ≤ 9 / 16 := by
  refine ⟨ht ▸ (Complex.nonneg_iff.mp (hX.diag_nonneg (i := 2))).1, ?_⟩
  let z : Fin 3 → ℂ := ![-(7 / 4), 0, 1]
  have hquad : star z ⬝ᵥ (Y *ᵥ z) = ((9 / 16 - t : ℝ) : ℂ) := by
    rw [hy]
    simp only [z, mulVec, dotProduct, Fin.sum_univ_succ, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, outerGram, vecMulVec_apply, Pi.star_apply]
    norm_num [Complex.star_def]
  have hz := hY.dotProduct_mulVec_nonneg z
  rw [hquad] at hz
  exact sub_nonneg.mp (Complex.zero_le_real.mp hz)

private theorem outer_sum_psd (a b : Fin 3 → ℂ) (c : ℂ) (f : ℝ) (hc : 0 ≤ c) (hf : 0 ≤ f) :
    (c • outerGram a + (f : ℂ) • outerGram b).PosSemidef :=
  ((posSemidef_vecMulVec_self_star a).smul hc).add
    ((posSemidef_vecMulVec_self_star b).smul (Complex.zero_le_real.mpr hf))

/-- For any choice of two trine labels, the maximum sum of their success probabilities is
(12/7). At equality the success and failure Grams are determined by the third success
probability, which ranges over the entire closed interval ([0,9/16]). -/
theorem paired_success_optimum (ω : ℂ) (hw : IsPrimitiveRoot ω 3) (σ : Fin 3 ≃ Fin 3) :
    let v : Fin 3 → ℂ := fun i => star (ω ^ i.val) * (![1, -1, 0] : Fin 3 → ℂ) (σ.symm i)
    let w : Fin 3 → ℂ := fun i => star (ω ^ i.val) * (![1, 1, 7 / 4] : Fin 3 → ℂ) (σ.symm i)
    let e : Fin 3 → ℂ := fun i => star (ω ^ i.val) * (![0, 0, 1] : Fin 3 → ℂ) (σ.symm i)
    let feasible := fun (S R : Matrix (Fin 3) (Fin 3) ℂ) =>
      S.PosSemidef ∧ R.PosSemidef ∧ R = gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1
    let pairSum := fun (S : Matrix (Fin 3) (Fin 3) ℂ) => (S (σ 0) (σ 0)).re + (S (σ 1) (σ 1)).re
    (∀ S R, feasible S R → pairSum S ≤ 12 / 7) ∧
      (∀ (t : ℝ) S R,
        (feasible S R ∧ pairSum S = 12 / 7 ∧ (S (σ 2) (σ 2)).re = t) ↔
          0 ≤ t ∧ t ≤ 9 / 16 ∧
          S = (6 / 7 : ℂ) • outerGram v + (t : ℂ) • outerGram e ∧
          R = (1 / 7 : ℂ) • outerGram w + ((9 / 16 - t : ℝ) : ℂ) • outerGram e) ∧
      (∀ t : ℝ, (∃ S R, feasible S R ∧ pairSum S = 12 / 7 ∧ (S (σ 2) (σ 2)).re = t) ↔
        0 ≤ t ∧ t ≤ 9 / 16) := by
  let d : Fin 3 → ℂ := fun i => ω ^ (σ i).val
  have hd (i : Fin 3) : d i * star (d i) = 1 := phase_unit ω hw _
  have hdiag := gauge_diag d σ hd
  have hinj := gauge_injective d σ hd
  let v : Fin 3 → ℂ := ![1, -1, 0]
  let w : Fin 3 → ℂ := ![1, 1, 7 / 4]
  let e : Fin 3 → ℂ := ![0, 0, 1]
  let physical (a : Fin 3 → ℂ) : Fin 3 → ℂ := fun i => star (d (σ.symm i)) * a (σ.symm i)
  let success (t : ℝ) := (6 / 7 : ℂ) • outerGram (physical v) + (t : ℂ) • outerGram (physical e)
  let failure (t : ℝ) :=
    (1 / 7 : ℂ) • outerGram (physical w) + ((9 / 16 - t : ℝ) : ℂ) • outerGram (physical e)
  have hsuccess (t : ℝ) : gauge d σ (success t) =
      (6 / 7 : ℂ) • outerGram v + (t : ℂ) • outerGram e := gauge_outer_sum d σ hd _ _ _ _
  have hfailure (t : ℝ) : gauge d σ (failure t) =
      (1 / 7 : ℂ) • outerGram w + ((9 / 16 - t : ℝ) : ℂ) • outerGram e :=
    gauge_outer_sum d σ hd _ _ _ _
  let feasible (S R : Matrix (Fin 3) (Fin 3) ℂ) :=
    S.PosSemidef ∧ R.PosSemidef ∧ R = gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1
  let pairSum (S : Matrix (Fin 3) (Fin 3) ℂ) := (S (σ 0) (σ 0)).re + (S (σ 1) (σ 1)).re
  have hbound (S R : Matrix (Fin 3) (Fin 3) ℂ) (h : feasible S R) : pairSum S ≤ 12 / 7 := by
    obtain ⟨hS, hR, rfl⟩ := h
    simpa only [hdiag] using
      (paired_gap (gauge_psd d σ hS) (gauge_psd d σ hR) (gauge_residual ω hw σ S)).1
  have hform (t : ℝ) (S R : Matrix (Fin 3) (Fin 3) ℂ) :
      (feasible S R ∧ pairSum S = 12 / 7 ∧ (S (σ 2) (σ 2)).re = t) ↔
        0 ≤ t ∧ t ≤ 9 / 16 ∧ S = success t ∧ R = failure t := by
    constructor
    · rintro ⟨⟨hS, hR, hres⟩, hpair, ht⟩
      have hX := gauge_psd d σ hS
      have hY := gauge_psd d σ hR
      have hres' := gauge_residual ω hw σ S
      rw [← hres] at hres'
      have ht' : (gauge d σ S 2 2).re = t := by rwa [hdiag]
      obtain ⟨hx, hy⟩ := paired_forms hX hY hres' (by simpa only [hdiag] using hpair) ht'
      obtain ⟨hlo, hhi⟩ := paired_interval hX hY ht' hy
      exact ⟨hlo, hhi, hinj (hx.trans (hsuccess t).symm), hinj (hy.trans (hfailure t).symm)⟩
    · rintro ⟨hlo, hhi, rfl, rfl⟩
      have hres : failure t = gramResidual (twoCopyGram ω) (threeCopyGram ω) (success t) 1 := by
        apply hinj
        exact (hfailure t).trans ((paired_failure (gauge_residual ω hw σ (success t))
          (hsuccess t)).symm)
      refine ⟨⟨?_, ?_, hres⟩, ?_, ?_⟩
      · exact outer_sum_psd (physical v) (physical e) (6 / 7) t
          (by norm_num [Complex.nonneg_iff]) hlo
      · exact outer_sum_psd (physical w) (physical e) (1 / 7) (9 / 16 - t)
          (by norm_num [Complex.nonneg_iff]) (sub_nonneg.mpr hhi)
      · dsimp only [pairSum]
        rw [← hdiag (success t) 0, ← hdiag (success t) 1, hsuccess]
        simp only [v, e, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, outerGram,
          vecMulVec_apply, Pi.star_apply]
        norm_num [Complex.star_def, Complex.mul_re, Complex.add_re, Complex.div_re]
      · rw [← hdiag (success t) 2, hsuccess]
        simp only [v, e, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, outerGram,
          vecMulVec_apply, Pi.star_apply]
        simp
  have hrange (t : ℝ) :
      (∃ S R, feasible S R ∧ pairSum S = 12 / 7 ∧ (S (σ 2) (σ 2)).re = t) ↔
        0 ≤ t ∧ t ≤ 9 / 16 := by
    constructor
    · rintro ⟨S, R, h⟩
      obtain ⟨hlo, hhi, _, _⟩ := (hform t S R).mp h
      exact ⟨hlo, hhi⟩
    · rintro ⟨hlo, hhi⟩
      exact ⟨success t, failure t, (hform t _ _).mpr ⟨hlo, hhi, rfl, rfl⟩⟩
  have hphysical (a : Fin 3 → ℂ) :
      physical a = fun i => star (ω ^ i.val) * a (σ.symm i) := by
    funext i
    simp [physical, d]
  dsimp only
  simpa only [success, failure, hphysical] using And.intro hbound (And.intro hform hrange)

end

end D5.S3.Quantum.PureState.TrinePairedSuccess
