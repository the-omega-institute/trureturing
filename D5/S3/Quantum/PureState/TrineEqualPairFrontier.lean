/- GID: D5/S3/Quantum/PureState/TrineEqualPairFrontier
   generality: G
   mirror-B: D5/B/S3/Quantum/PureState/TrineEqualPairFrontier
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact feasibility criterion for trine success with two equal probabilities. -/

import D5.S3.Quantum.PureState.TrineDesignatedSuccess
import D5.S3.Quantum.PureState.TrinePairedSuccess
import Mathlib.Analysis.Matrix.PosDef

set_option autoImplicit false

namespace D5.S3.Quantum.PureState.TrineEqualPairFrontier

open Matrix TrineHeraldedCloning TrinePairedSuccess
open scoped ComplexOrder

noncomputable section

local notation "Gram" => Matrix (Fin 3) (Fin 3) ℂ

theorem odd_form {A : Gram} (hA : A.PosSemidef)
    {d : ℝ} (h₁ : A 1 1 = ↑d) (h₂ : A 2 2 = ↑d) :
    (star (![0, 1, -1] : Fin 3 → ℂ) ⬝ᵥ (A *ᵥ ![0, 1, -1])) =
      ↑(2 * (d - (A 1 2).re) : ℝ) := by
  have h₃ := hA.isHermitian.apply 1 2
  norm_num [dotProduct, mulVec, Fin.sum_univ_succ, Pi.star_apply, h₁, h₂]
  rw [← h₃]
  apply Complex.ext
  · simp
    ring
  · simp

theorem odd_bound {A : Gram} (hA : A.PosSemidef)
    {d : ℝ} (h₁ : A 1 1 = ↑d) (h₂ : A 2 2 = ↑d) : (A 1 2).re ≤ d := by
  have h := hA.dotProduct_mulVec_nonneg (![0, 1, -1] : Fin 3 → ℂ)
  rw [odd_form hA h₁ h₂, Complex.zero_le_real] at h
  linarith

theorem even_bound {A : Gram} (hA : A.PosSemidef)
    {a d : ℝ} (h₀ : A 0 0 = ↑a) (h₁ : A 1 1 = ↑d) (h₂ : A 2 2 = ↑d) :
    ‖(A 0 1 + A 0 2) / 2‖ ^ 2 ≤ a * (d + (A 1 2).re) / 2 := by
  let E : Matrix (Fin 3) (Fin 2) ℂ := !![1, 0; 0, 1 / 2; 0, 1 / 2]
  have hdet := (Complex.nonneg_iff.mp (hA.conjTranspose_mul_mul_same E).det_nonneg).1
  have h₁₂ := hA.isHermitian.apply 2 1
  have h₀₁ := hA.isHermitian.apply 1 0
  have h₀₂ := hA.isHermitian.apply 2 0
  rw [Matrix.det_fin_two] at hdet
  norm_num [E, Matrix.mul_apply, Fin.sum_univ_succ, conjTranspose_apply, h₀, h₁, h₂,
    ← h₁₂, ← h₀₁, ← h₀₂, Complex.star_def, Complex.sub_re, Complex.add_re,
    Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply] at hdet
  rw [Complex.sq_norm, Complex.normSq_apply]
  norm_num [Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im,
    Complex.normSq_apply]
  nlinarith only [hdet]

private theorem compression {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef)
    {p q : ℝ} (hp : (A 0 0).re = p) (hq₁ : (A 1 1).re = q) (hq₂ : (A 2 2).re = q) :
    let x := ((A 0 1).re + (A 0 2).re) / 2
    let z := (A 1 2).re
    0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ q - z ∧ 0 ≤ q + z ∧ x ^ 2 ≤ p * (q + z) / 2 := by
  dsimp only
  have hdiag (i : Fin 3) : ((A i i).re : ℂ) = A i i :=
    Complex.conj_eq_iff_re.mp (hA.isHermitian.apply i i)
  have h₀ : A 0 0 = ↑p := (hdiag 0).symm.trans (congrArg Complex.ofReal hp)
  have h₁ : A 1 1 = ↑q := (hdiag 1).symm.trans (congrArg Complex.ofReal hq₁)
  have h₂ : A 2 2 = ↑q := (hdiag 2).symm.trans (congrArg Complex.ofReal hq₂)
  have heven : 0 ≤ q + (A 1 2).re := by
    have hre : (A 2 1).re = (A 1 2).re := by
      rw [← hA.isHermitian.apply 1 2]
      simp
    have h := (Complex.nonneg_iff.mp
      (hA.dotProduct_mulVec_nonneg (![0, 1, 1] : Fin 3 → ℂ))).1
    norm_num [dotProduct, mulVec, Fin.sum_univ_succ, Pi.star_apply, hq₁, hq₂, hre] at h
    linarith only [h]
  refine ⟨hp ▸ (Complex.nonneg_iff.mp (hA.diag_nonneg (i := 0))).1,
    hq₁ ▸ (Complex.nonneg_iff.mp (hA.diag_nonneg (i := 1))).1,
    sub_nonneg.mpr (odd_bound hA h₁ h₂), heven, ?_⟩
  have h := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2
    (Complex.abs_re_le_norm ((A 0 1 + A 0 2) / 2))
  rw [sq_abs] at h
  rw [Complex.div_ofNat_re, Complex.add_re] at h
  exact h.trans (even_bound hA h₀ h₁ h₂)

-- This entrywise relation uses M = 8 times the failure Gram.
def scaledResidual (X M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∀ i j, M i j = if i = j then 8 - 8 * X i i else 2 + X i j

private theorem necessary {X M : Matrix (Fin 3) (Fin 3) ℂ} (hX : X.PosSemidef)
    (hM : M.PosSemidef) (hres : scaledResidual X M) {p q : ℝ}
    (hp : X 0 0 = p) (hq₁ : X 1 1 = q) (hq₂ : X 2 2 = q) :
    let b := min q (6 - 8 * q)
    0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 6 / 7 ∧
      2 ≤ Real.sqrt (p * (q + b) / 2) + 2 * Real.sqrt ((1 - p) * (10 - 8 * q + b)) := by
  dsimp only
  let x := ((X 0 1).re + (X 0 2).re) / 2
  let z := (X 1 2).re
  obtain ⟨hp₀, hq₀, hodd, heven, hdet⟩ := compression hX (p := p) (q := q)
    (by simp [hp]) (by simp [hq₁]) (by simp [hq₂])
  have hdiag (i : Fin 3) : (M i i).re = 8 - 8 * (X i i).re := by
    simpa [Complex.mul_re] using congrArg Complex.re (hres i i)
  have hoff (i j : Fin 3) (hij : i ≠ j) : (M i j).re = 2 + (X i j).re := by
    simpa [hij] using congrArg Complex.re (hres i j)
  obtain ⟨hpM, _, hoddM, _, hdetM⟩ := compression hM (p := 8 - 8 * p) (q := 8 - 8 * q)
    (by simp [hdiag, hp]) (by simp [hdiag, hq₁]) (by simp [hdiag, hq₂])
  rw [hoff 1 2 (by decide)] at hoddM hdetM
  rw [hoff 0 1 (by decide), hoff 0 2 (by decide)] at hdetM
  change 0 ≤ 8 - 8 * q - (2 + z) at hoddM
  change 0 ≤ q - z at hodd
  change 0 ≤ q + z at heven
  change x ^ 2 ≤ p * (q + z) / 2 at hdet
  have hdetM' : (2 + x) ^ 2 ≤ 4 * ((1 - p) * (10 - 8 * q + z)) := by
    dsimp [x, z]
    nlinarith only [hdetM]
  have hp₁ : p ≤ 1 := by linarith
  let b := min q (6 - 8 * q)
  have hzb : z ≤ b := le_min (by linarith) (by linarith)
  have hx : -x ≤ Real.sqrt (p * (q + b) / 2) := by
    apply Real.le_sqrt_of_sq_le
    calc
      (-x) ^ 2 = x ^ 2 := by ring
      _ ≤ p * (q + z) / 2 := hdet
      _ ≤ p * (q + b) / 2 := by gcongr
  have hy : 2 + x ≤ 2 * Real.sqrt ((1 - p) * (10 - 8 * q + b)) := by
    have hs : (1 + x / 2) ^ 2 ≤ (1 - p) * (10 - 8 * q + b) := calc
      _ ≤ (1 - p) * (10 - 8 * q + z) := by nlinarith only [hdetM']
      _ ≤ _ := by gcongr
    linarith only [Real.le_sqrt_of_sq_le hs]
  exact ⟨hp₀, hp₁, hq₀, by linarith, by linarith only [hx, hy]⟩

private theorem sufficient {p q : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 6 / 7)
    (hs : let b := min q (6 - 8 * q)
      2 ≤ Real.sqrt (p * (q + b) / 2) + 2 * Real.sqrt ((1 - p) * (10 - 8 * q + b))) :
    ∃ X M : Matrix (Fin 3) (Fin 3) ℂ, X.PosSemidef ∧ M.PosSemidef ∧
      scaledResidual X M ∧ X 0 0 = p ∧ X 1 1 = q ∧ X 2 2 = q := by
  let b := min q (6 - 8 * q)
  let t := (q + b) / 2
  let h := (10 - 8 * q + b) / 2
  have hb₁ : b ≤ q := min_le_left ..
  have hb₂ : b ≤ 6 - 8 * q := min_le_right ..
  have ht₀ : 0 ≤ t := by
    dsimp [t, b]
    rw [add_min]
    exact div_nonneg (le_min (by linarith) (by linarith)) (by norm_num)
  have hh₀ : 0 < h := by
    dsimp [h, b]
    rw [add_min]
    exact div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  let r := Real.sqrt p
  let s := Real.sqrt t
  let k := Real.sqrt h
  let a := r * s
  let m := (2 - a) / k
  have hr : r ^ 2 = p := Real.sq_sqrt hp₀
  have ht : s ^ 2 = t := Real.sq_sqrt ht₀
  have hk : k ^ 2 = h := Real.sq_sqrt hh₀.le
  have hk₀ : 0 < k := Real.sqrt_pos.2 hh₀
  have ha : a = Real.sqrt (p * (q + b) / 2) := by
    rw [show p * (q + b) / 2 = p * t by dsimp [t]; ring, Real.sqrt_mul hp₀]
  change 2 ≤ Real.sqrt (p * (q + b) / 2) + 2 * Real.sqrt ((1 - p) * (10 - 8 * q + b)) at hs
  rw [← ha] at hs
  have hqb : 0 ≤ q + b := by
    change 0 ≤ (q + b) / 2 at ht₀
    linarith only [ht₀]
  have hhb : 0 < 10 - 8 * q + b := by
    change 0 < (10 - 8 * q + b) / 2 at hh₀
    linarith only [hh₀]
  have ha₁ : a ≤ 2 := by
    rw [ha]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    calc
      p * (q + b) / 2 ≤ 1 * (q + b) / 2 := by gcongr
      _ ≤ _ := by linarith
  have hmk : m * k = 2 - a := div_mul_cancel₀ _ hk₀.ne'
  have hm : m ^ 2 ≤ 8 * (1 - p) := by
    let c := Real.sqrt ((1 - p) * (10 - 8 * q + b))
    have hc : c ^ 2 = (1 - p) * (10 - 8 * q + b) :=
      Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hp₁) hhb.le)
    have hsq := (sq_le_sq₀ (by linarith : 0 ≤ 2 - a)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg _))).2
        (show 2 - a ≤ 2 * c by linarith only [hs])
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hk₀)
    rw [← mul_pow, hmk, hk]
    dsimp only [h]
    nlinarith only [hsq, hc]
  let d : Fin 3 → ℂ := ![0, 1, -1]
  let e : Fin 3 → ℂ := ![1, 0, 0]
  let w : Fin 3 → ℂ := ![↑r, ↑(-s), ↑(-s)]
  let v : Fin 3 → ℂ := ![↑m, ↑k, ↑k]
  let X := outerGram w + (((q - b) / 2 : ℝ) : ℂ) • outerGram d
  let M := outerGram v + (((6 - 8 * q - b) / 2 : ℝ) : ℂ) • outerGram d +
    ((8 * (1 - p) - m ^ 2 : ℝ) : ℂ) • outerGram e
  have hX : X.PosSemidef := (posSemidef_vecMulVec_self_star w).add
    ((posSemidef_vecMulVec_self_star d).smul (Complex.zero_le_real.mpr (by linarith)))
  have hM : M.PosSemidef := ((posSemidef_vecMulVec_self_star v).add
    ((posSemidef_vecMulVec_self_star d).smul (Complex.zero_le_real.mpr (by linarith)))).add
    ((posSemidef_vecMulVec_self_star e).smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hm)))
  have hXentries : X = !![(p : ℂ), ↑(-a), ↑(-a); ↑(-a), ↑q, ↑b; ↑(-a), ↑b, ↑q] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [X, w, d, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        outerGram, vecMulVec_apply, Pi.star_apply] <;>
      apply Complex.ext <;>
      norm_num [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.neg_re, Complex.neg_im, a] <;>
      dsimp [t, b] at ht ⊢ <;> nlinarith only [hr, ht]
  refine ⟨X, M, hX, hM, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [hXentries]
    fin_cases i <;> fin_cases j <;>
      simp only [M, v, d, e, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        outerGram, vecMulVec_apply, Pi.star_apply] <;>
      apply Complex.ext <;>
      norm_num [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.neg_re, Complex.neg_im, pow_two] <;>
      dsimp [h, b] at hk ⊢ <;> nlinarith only [hmk, hk]
  · simp [hXentries]
  · simp [hXentries]
  · simp [hXentries]

/-- The complex success and residual Gram constraints with an equal pair of success
probabilities are equivalent to the stated scalar inequality and closed ranges. -/
theorem equal_pair_success_feasible_iff (ω : ℂ) (hw : IsPrimitiveRoot ω 3)
    (σ : Fin 3 ≃ Fin 3) (p q : ℝ) :
    (∃ S : Matrix (Fin 3) (Fin 3) ℂ, S.PosSemidef ∧
      (gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1).PosSemidef ∧
      S (σ 0) (σ 0) = (p : ℂ) ∧ S (σ 1) (σ 1) = (q : ℂ) ∧ S (σ 2) (σ 2) = (q : ℂ)) ↔
    0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 6 / 7 ∧
      let b := min q (6 - 8 * q)
      2 ≤ Real.sqrt (p * (q + b) / 2) + 2 * Real.sqrt ((1 - p) * (10 - 8 * q + b)) := by
  let d : Fin 3 → ℂ := fun i => ω ^ (σ i).val
  have hd (i : Fin 3) : d i * star (d i) = 1 := phase_unit ω hw (σ i)
  constructor
  · rintro ⟨S, hS, hR, hp, hq₁, hq₂⟩
    let X := gauge d σ S
    let Y := gauge d σ (gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1)
    have hM : ((8 : ℂ) • Y).PosSemidef := (gauge_psd d σ hR).smul
      (by norm_num [Complex.nonneg_iff])
    exact necessary (gauge_psd d σ hS) hM (gauge_residual ω hw σ S)
      ((gauge_diag d σ hd S 0).trans hp) ((gauge_diag d σ hd S 1).trans hq₁)
      ((gauge_diag d σ hd S 2).trans hq₂)
  · rintro ⟨hp₀, hp₁, hq₀, hq₁, hs⟩
    obtain ⟨X, M, hX, hM, hres, hp, hq₂, hq₃⟩ := sufficient hp₀ hp₁ hq₀ hq₁ hs
    let undo : Fin 3 → ℂ := fun i => star (d (σ.symm i))
    have hundo (A : Matrix (Fin 3) (Fin 3) ℂ) : gauge d σ (gauge undo σ.symm A) = A := by
      ext i j
      simp only [TrinePairedSuccess.gauge, undo, Equiv.symm_apply_apply, star_star]
      calc
        _ = (d i * star (d i)) * (d j * star (d j)) * A i j := by ring
        _ = _ := by rw [hd, hd, one_mul, one_mul]
    let S := gauge undo σ.symm X
    let R := gauge undo σ.symm ((1 / 8 : ℂ) • M)
    have hR : R.PosSemidef := gauge_psd undo σ.symm
      (hM.smul (by norm_num [Complex.nonneg_iff, Complex.div_re, Complex.div_im]))
    have hRS : R = gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1 := by
      apply gauge_injective d σ hd
      change gauge d σ (gauge undo σ.symm ((1 / 8 : ℂ) • M)) = _
      rw [hundo]
      ext i j
      have hij := gauge_residual ω hw σ S i j
      change 8 * gauge d σ (gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1) i j =
        (if i = j then 8 - 8 * gauge d σ S i i else 2 + gauge d σ S i j) at hij
      rw [show gauge d σ S = X from hundo X, ← hres i j] at hij
      simp only [Matrix.smul_apply, smul_eq_mul]
      linear_combination -hij / 8
    have hdiag (i : Fin 3) : S (σ i) (σ i) = X i i := by
      rw [← gauge_diag d σ hd S i, show gauge d σ S = X from hundo X]
    exact ⟨S, gauge_psd undo σ.symm hX, hRS ▸ hR, (hdiag 0).trans hp,
      (hdiag 1).trans hq₂, (hdiag 2).trans hq₃⟩


def score (p q : ℝ) : ℝ :=
  let b := min q (6 - 8 * q)
  Real.sqrt (p * (q + b) / 2) + 2 * Real.sqrt ((1 - p) * (10 - 8 * q + b))

def upperScore (p q : ℝ) : ℝ :=
  Real.sqrt (p * (6 - 7 * q) / 2) + 8 * Real.sqrt ((1 - p) * (1 - q))

theorem score_upper (p : ℝ) {q : ℝ} (hq : 2 / 3 ≤ q) :
    score p q = upperScore p q := by
  unfold score upperScore
  dsimp only
  rw [min_eq_right (by linarith : 6 - 8 * q ≤ q)]
  rw [show q + (6 - 8 * q) = 6 - 7 * q by ring,
    show (1 - p) * (10 - 8 * q + (6 - 8 * q)) = 16 * ((1 - p) * (1 - q)) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),
    show Real.sqrt 16 = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

theorem upper_strictAnti {p : ℝ} (hp : 0 ≤ p) (hp₁ : p < 1) :
    StrictAntiOn (upperScore p) (Set.Icc (2 / 3) (6 / 7)) := by
  intro q hq r hr hqr
  apply add_lt_add_of_le_of_lt
  · exact Real.sqrt_le_sqrt (by gcongr)
  · apply mul_lt_mul_of_pos_left _ (by norm_num)
    exact Real.sqrt_lt_sqrt (mul_nonneg (by linarith) (by linarith [hr.2])) (by gcongr)

theorem plateau_threshold (p : ℝ) :
    2 ≤ upperScore p (6 / 7) ↔ p ≤ 9 / 16 := by
  have h : upperScore p (6 / 7) = 8 * Real.sqrt ((1 - p) / 7) := by
    unfold upperScore
    rw [show (6 : ℝ) - 7 * (6 / 7) = 0 by norm_num,
      show (1 - p) * (1 - 6 / 7) = (1 - p) / 7 by ring]
    simp
  rw [h]
  have h' := Real.le_sqrt' (x := (1 / 4 : ℝ)) (y := (1 - p) / 7) (by norm_num)
  constructor
  · intro hp
    have hsq := h'.mp (by linarith only [hp])
    linarith
  · intro hp
    have hs := h'.mpr (by linarith)
    linarith only [hs]

theorem junction_threshold {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    (2 ≤ upperScore p (2 / 3) ↔ p ≤ 338 / 363) ∧
      (upperScore p (2 / 3) = 2 ↔ p = 338 / 363) := by
  let s := Real.sqrt (2 * p / 3)
  let t := Real.sqrt ((1 - p) / 3)
  have hS : upperScore p (2 / 3) = s + 8 * t := by
    unfold upperScore
    rw [show p * (6 - 7 * (2 / 3)) / 2 = 2 * p / 3 by ring,
      show (1 - p) * (1 - 2 / 3) = (1 - p) / 3 by ring]
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s ^ 2 = 2 * p / 3 := Real.sq_sqrt (by positivity)
  have hs₁ : s ≤ 1 := (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
  have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
  have ht₂ : t ^ 2 = (1 - p) / 3 := Real.sq_sqrt (by positivity)
  have hfactor : (2 - s) ^ 2 - (8 * t) ^ 2 =
      (s - 26 / 33) * (33 * (s + 2 / 3)) := by nlinarith only [hs₂, ht₂]
  have hpcon : s ≤ 26 / 33 ↔ p ≤ 338 / 363 := by
    rw [sq_le_sq₀ hs₀ (by norm_num : (0 : ℝ) ≤ 26 / 33) |>.symm, hs₂]
    constructor <;> intro h <;> linarith
  rw [hS, ← hpcon]
  have hleft : 0 ≤ 2 - s := by linarith
  have hright : 0 ≤ 8 * t := mul_nonneg (by norm_num) ht₀
  have hsq := sq_le_sq₀ hleft hright
  have hmul : 0 < 33 * (s + 2 / 3) := by positivity
  refine ⟨?_, ?_⟩
  · constructor
    · intro h
      have hh := hsq.mpr (by linarith only [h])
      have hx : (s - 26 / 33) * (33 * (s + 2 / 3)) ≤ 0 := by linarith only [hh, hfactor]
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hx hmul)
    · intro h
      have hx := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hmul.le
      have hh := hsq.mp (by linarith only [hx, hfactor])
      linarith only [hh]
  · have hs_eq : s = 26 / 33 ↔ p = 338 / 363 := by
      rw [← sq_eq_sq₀ hs₀ (by norm_num : (0 : ℝ) ≤ 26 / 33), hs₂]
      constructor <;> intro h <;> linarith
    rw [← hs_eq]
    constructor
    · intro h
      have hx : (s - 26 / 33) * (33 * (s + 2 / 3)) = 0 := by nlinarith only [h, hfactor]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hmul.ne')
    · intro h
      have hx : (2 - s) ^ 2 = (8 * t) ^ 2 := by
        apply sub_eq_zero.mp
        rw [hfactor, h, sub_self, zero_mul]
      have hh := (sq_eq_sq₀ hleft hright).mp hx
      linarith only [hh]

private theorem lower_score_iff {p q : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    (hq : 0 ≤ q) (hq₁ : q ≤ 2 / 3) :
    2 ≤ score p q ↔
      ((28 - 27 * p) * Real.sqrt (p * q) - 2 * p) ^ 2 ≤ 72 * p * (1 - p) * (14 - 15 * p) := by
  let s := Real.sqrt (p * q)
  let t := Real.sqrt ((1 - p) * (10 - 7 * q))
  have hS : score p q = s + 2 * t := by
    unfold score
    dsimp only
    rw [min_eq_left (by linarith : q ≤ 6 - 8 * q),
      show p * (q + q) / 2 = p * q by ring,
      show 10 - 8 * q + q = 10 - 7 * q by ring]
  have hs₂ : s ^ 2 = p * q := Real.sq_sqrt (by positivity)
  have hs₁ : s ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp₁) hq]⟩
  have ht₂ : t ^ 2 = (1 - p) * (10 - 7 * q) :=
    Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  -- Completing the square in s makes the larger root explicit.
  have hmain : ((28 - 27 * p) * s - 2 * p) ^ 2 - 72 * p * (1 - p) * (14 - 15 * p) =
      (28 - 27 * p) * p * ((2 - s) ^ 2 - (2 * t) ^ 2) := by
    linear_combination (28 - 27 * p) * ((28 - 27 * p - p) * hs₂ + 4 * p * ht₂)
  have hmul : 0 < (28 - 27 * p) * p := mul_pos (by linarith) hp
  rw [hS]
  change 2 ≤ s + 2 * t ↔ ((28 - 27 * p) * s - 2 * p) ^ 2 ≤ _
  have hsq := sq_le_sq₀ (by linarith : 0 ≤ 2 - s)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _) : 0 ≤ 2 * t)
  constructor
  · intro h
    have hx := mul_nonpos_of_nonneg_of_nonpos hmul.le (sub_nonpos.mpr (hsq.mpr (by linarith)))
    linarith only [hmain, hx]
  · intro h
    have hx : (28 - 27 * p) * p * ((2 - s) ^ 2 - (2 * t) ^ 2) ≤ 0 := by linarith only [hmain, h]
    have hh := hsq.mp (sub_nonpos.mp (nonpos_of_mul_nonpos_right hx hmul))
    linarith only [hh]

private theorem lower_maximum {p : ℝ} (hp : 338 / 363 < p) (hp₁ : p ≤ 14 / 15) :
    let s := (2 * p + Real.sqrt (72 * p * (1 - p) * (14 - 15 * p))) / (28 - 27 * p)
    IsGreatest {q : ℝ | 0 ≤ q ∧ q ≤ 6 / 7 ∧ 2 ≤ score p q} (s ^ 2 / p) := by
  dsimp only
  let C := 28 - 27 * p
  let D := 72 * p * (1 - p) * (14 - 15 * p)
  let s := (2 * p + Real.sqrt D) / C
  let Q := s ^ 2 / p
  change IsGreatest _ Q
  have hp₀ : 0 < p := by linarith
  have hp₁' : p < 1 := by linarith
  have hC : 0 < C := by dsimp [C]; linarith
  have hD : 0 ≤ D := by
    dsimp [D]
    exact mul_nonneg (by positivity) (by linarith)
  have hs₀ : 0 ≤ s := by dsimp [s]; positivity
  have hQ₀ : 0 ≤ Q := by dsimp [Q]; positivity
  have hsQ : Real.sqrt (p * Q) = s := by
    rw [show p * Q = s ^ 2 by dsimp [Q]; field_simp, Real.sqrt_sq hs₀]
  have hs : C * s = 2 * p + Real.sqrt D := by
    rw [mul_comm, div_mul_cancel₀ _ hC.ne']
  have hJ : ¬ 2 ≤ upperScore p (2 / 3) := fun h =>
    hp.not_ge ((junction_threshold hp₀.le hp₁'.le).1.mp h)
  have hJ' : D < (C * Real.sqrt (p * (2 / 3)) - 2 * p) ^ 2 := by
    apply lt_of_not_ge
    intro h
    apply hJ
    rw [← score_upper p le_rfl]
    exact (lower_score_iff hp₀ hp₁'.le (by norm_num) le_rfl).mpr h
  have hsJ : 26 / 33 ≤ Real.sqrt (p * (2 / 3)) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hC' : 14 / 5 ≤ C := by dsimp [C]; linarith
  have hprod : (14 / 5 : ℝ) * (26 / 33) ≤ C * Real.sqrt (p * (2 / 3)) := by
    gcongr
  have hsJ' : 0 < C * Real.sqrt (p * (2 / 3)) - 2 * p := by linarith
  have hs_lt : s < Real.sqrt (p * (2 / 3)) := by
    have h := (Real.sqrt_lt' hsJ').mpr hJ'
    apply lt_of_mul_lt_mul_left _ hC.le
    linarith only [hs, h]
  have hQ : Q < 2 / 3 := by
    by_contra! h
    have h' : Real.sqrt (p * (2 / 3)) ≤ Real.sqrt (p * Q) := Real.sqrt_le_sqrt (by gcongr)
    rw [hsQ] at h'
    exact hs_lt.not_ge h'
  constructor
  · refine ⟨hQ₀, by linarith, (lower_score_iff hp₀ hp₁'.le hQ₀ hQ.le).mpr ?_⟩
    change (C * Real.sqrt (p * Q) - 2 * p) ^ 2 ≤ D
    rw [hsQ, hs, add_sub_cancel_left, Real.sq_sqrt hD]
  · intro q hq
    obtain ⟨hq₀, hq₁, hscore⟩ := hq
    have hqJ : q ≤ 2 / 3 := by
      by_contra! h
      apply hJ
      rw [score_upper p h.le] at hscore
      exact hscore.trans ((upper_strictAnti hp₀.le hp₁' ⟨le_rfl, by norm_num⟩ ⟨h.le, hq₁⟩ h).le)
    have hsq := (lower_score_iff hp₀ hp₁'.le hq₀ hqJ).mp hscore
    change (C * Real.sqrt (p * q) - 2 * p) ^ 2 ≤ D at hsq
    have h := Real.le_sqrt_of_sq_le hsq
    have h' : Real.sqrt (p * q) ≤ s := by
      apply le_of_mul_le_mul_left _ hC
      linarith only [hs, h]
    by_contra! hh
    have hh' : Real.sqrt (p * Q) < Real.sqrt (p * q) :=
      Real.sqrt_lt_sqrt (by positivity) (by gcongr)
    rw [hsQ] at hh'
    exact hh'.not_ge h'

/-- The attainable upper boundary of the equal-pair slice, with a plateau, a unique
root on the upper branch, and the larger root on the lower branch. -/
theorem equal_pair_success_maximum_iff (ω : ℂ) (hw : IsPrimitiveRoot ω 3)
    (σ : Fin 3 ≃ Fin 3) (p : ℝ) :
    let feasible : Set ℝ := {q : ℝ | ∃ S : Matrix (Fin 3) (Fin 3) ℂ, S.PosSemidef ∧
      (gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1).PosSemidef ∧
      S (σ 0) (σ 0) = (p : ℂ) ∧ S (σ 1) (σ 1) = (q : ℂ) ∧ S (σ 2) (σ 2) = (q : ℂ)}
    (feasible.Nonempty ↔ 0 ≤ p ∧ p ≤ 14 / 15) ∧
      (0 ≤ p ∧ p ≤ 14 / 15 → ∃ Q : ℝ, IsGreatest feasible Q ∧
        (if p ≤ 9 / 16 then Q = 6 / 7
         else if p ≤ 338 / 363 then
           Q ∈ Set.Icc (2 / 3) (6 / 7) ∧
             Real.sqrt (p * (6 - 7 * Q) / 2) + 8 * Real.sqrt ((1 - p) * (1 - Q)) = 2 ∧
             ∀ q ∈ Set.Icc (2 / 3) (6 / 7),
               Real.sqrt (p * (6 - 7 * q) / 2) + 8 * Real.sqrt ((1 - p) * (1 - q)) = 2 → q = Q
         else Q = ((2 * p + Real.sqrt (72 * p * (1 - p) * (14 - 15 * p))) /
           (28 - 27 * p)) ^ 2 / p)) := by
  have assemble {F : Set ℝ} {P : Prop} {C : ℝ → Prop} (bound : F.Nonempty → P)
      (attain : P → ∃ Q, IsGreatest F Q ∧ C Q) : (F.Nonempty ↔ P) ∧
        (P → ∃ Q, IsGreatest F Q ∧ C Q) :=
    ⟨⟨bound, fun hp => by
      obtain ⟨Q, hQ, _⟩ := attain hp
      exact ⟨Q, hQ.1⟩⟩, attain⟩
  dsimp only
  apply assemble
  · rintro ⟨q, hq⟩
    have hp := ((equal_pair_success_feasible_iff ω hw σ p q).mp hq).1
    obtain ⟨S, hS, hR, hSp, _, _⟩ := hq
    refine ⟨hp, ?_⟩
    simpa only [hSp, Complex.ofReal_re] using
      TrineDesignatedSuccess.designated_success_bound ω hw (σ 0) S hS hR
  rintro ⟨hp, hpMax⟩
  have hp₁' : p < 1 := by linarith
  have hset :
      {q : ℝ | ∃ S : Matrix (Fin 3) (Fin 3) ℂ, S.PosSemidef ∧
        (gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1).PosSemidef ∧
        S (σ 0) (σ 0) = (p : ℂ) ∧ S (σ 1) (σ 1) = (q : ℂ) ∧ S (σ 2) (σ 2) = (q : ℂ)} =
      {q : ℝ | 0 ≤ q ∧ q ≤ 6 / 7 ∧ 2 ≤ score p q} := by
    ext q
    simp [equal_pair_success_feasible_iff ω hw σ, hp, hp₁'.le, score]
  rw [hset]
  split_ifs with hplateau hjunction
  · refine ⟨6 / 7, ⟨⟨by norm_num, le_rfl, ?_⟩, ?_⟩, rfl⟩
    · rw [score_upper p (by norm_num)]
      exact (plateau_threshold p).mpr hplateau
    · intro q h
      exact h.2.1
  · have hcontinuous : Continuous (upperScore p) := by unfold upperScore; fun_prop
    have hI : (2 / 3 : ℝ) ≤ 6 / 7 := by norm_num
    obtain ⟨Q, hQ, hQeq⟩ := intermediate_value_Icc' hI hcontinuous.continuousOn
      (show (2 : ℝ) ∈ Set.Icc (upperScore p (6 / 7)) (upperScore p (2 / 3)) from
        ⟨(lt_of_not_ge (fun h => hplateau ((plateau_threshold p).mp h))).le,
          (junction_threshold hp hp₁'.le).1.mpr hjunction⟩)
    refine ⟨Q, ⟨⟨by linarith [hQ.1], hQ.2, ?_⟩, ?_⟩, hQ, hQeq, ?_⟩
    · rw [score_upper p hQ.1, hQeq]
    · intro q hq
      by_contra! h
      have hq' : q ∈ Set.Icc (2 / 3) (6 / 7) := ⟨hQ.1.trans h.le, hq.2.1⟩
      have hlt := upper_strictAnti hp hp₁' hQ hq' h
      have hscore := hq.2.2
      rw [hQeq] at hlt
      rw [score_upper p hq'.1] at hscore
      exact hlt.not_ge hscore
    · intro r hr he
      exact (upper_strictAnti hp hp₁').injOn hr hQ (he.trans hQeq.symm)
  · exact ⟨_, lower_maximum (lt_of_not_ge hjunction) hpMax, rfl⟩

end

end D5.S3.Quantum.PureState.TrineEqualPairFrontier
