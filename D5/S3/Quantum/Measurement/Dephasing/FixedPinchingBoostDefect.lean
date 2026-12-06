/- GID: D5/S3/Quantum/Measurement/Dephasing/FixedPinchingBoostDefect
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Dephasing/FixedPinchingBoostDefect
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A normalized spin boost has a uniform trace-norm defect under fixed pinching. -/

import D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination
import D5.S3.Quantum.Foundation.FiniteTraceDistance

import Mathlib.LinearAlgebra.Matrix.Permutation

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped Matrix BigOperators ComplexOrder
open D5.S3.Quantum.Measurement.Dephasing.FlatBasisDephasingDiscrimination (dephase)
open D5.S3.Quantum.Foundation.FiniteTraceDistance

namespace D5.S3.Quantum.Measurement.Dephasing.FixedPinchingBoostDefect

noncomputable section

variable {d : ℕ}

private abbrev Op (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

private def expect (X ρ : Op d) : ℝ := (trace (X * ρ)).re

private def boost (a b : ℝ) (X : Op d) : Op d :=
  (a : ℂ) • 1 + (b : ℂ) • X

/-- Apply the Hermitian boost and normalize the resulting system matrix by its trace. -/
def filtered (a b : ℝ) (X ρ : Op d) : Op d :=
  let F := boost a b X * ρ * boost a b X
  ((trace F).re⁻¹ : ℝ) • F

private theorem mul_boost (a b : ℝ) (X : Op d) (hX : X * X = 1) :
    boost a b X * boost a b X = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) • 1 + ((2 * a * b : ℝ) : ℂ) • X := by
  unfold boost
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, hX]
  push_cast
  module

private theorem boost_observable (a b : ℝ) (X : Op d) (hX : X * X = 1) :
    boost a b X * X * boost a b X =
      ((a ^ 2 + b ^ 2 : ℝ) : ℂ) • X + ((2 * a * b : ℝ) : ℂ) • 1 := by
  unfold boost
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, hX]
  push_cast
  module

private theorem trace_boost (a b : ℝ) (X ρ : Op d) (hX : X * X = 1) :
    (trace (boost a b X * ρ * boost a b X)).re =
      (a ^ 2 + b ^ 2) * (trace ρ).re + (2 * a * b) * expect X ρ := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, mul_boost a b X hX]
  simp only [expect, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

private theorem trace_observable_boost (a b : ℝ) (X ρ : Op d) (hX : X * X = 1) :
    expect X (boost a b X * ρ * boost a b X) =
      (a ^ 2 + b ^ 2) * expect X ρ + (2 * a * b) * (trace ρ).re := by
  unfold expect
  rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    boost_observable a b X hX]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]

private theorem expect_pinching (X ρ : Op d) (η : ℝ) (hd : ∀ i, X i i = 0) :
    expect X (dephase η ρ) = (1 - η) * expect X ρ := by
  have hdiag : trace (X * Matrix.diagonal fun i => ρ i i) = 0 := by
    simp [trace, Matrix.mul_diagonal, hd]
  simp [expect, dephase, Matrix.mul_add, trace_smul, smul_eq_mul,
    hdiag, Matrix.trace_add]

private theorem trace_dephase (η : ℝ) (ρ : Op d) : trace (dephase η ρ) = trace ρ := by
  have h : trace (Matrix.diagonal fun i => ρ i i) = trace ρ := by simp [trace]
  simp only [dephase, Matrix.trace_add, Matrix.trace_smul, h, smul_eq_mul]
  push_cast
  ring

/-- The change of the spin-flip expectation when reversing the order of boost and pinching. -/
private theorem shift_bound (t δ x : ℝ) (ht : 0 ≤ t) (ht' : t < 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hx : -1 ≤ x) :
    let first := δ * ((x + t) / (1 + t * x))
    let second := (δ * x + t) / (1 + t * δ * x)
    second - first =
      (1 - δ) * t *
        (1 + δ * (1 - t ^ 2) * x ^ 2 / ((1 + t * x) * (1 + t * δ * x))) ∧
    (1 - δ) * t ≤ second - first := by
  dsimp
  have h₁ : 0 < 1 + t * x := by nlinarith [mul_nonneg ht (le_add_of_nonneg_of_le (by linarith : 0 ≤ 1 + x) le_rfl)]
  have h₂ : 0 < 1 + t * δ * x := by
    have hmul := mul_le_mul_of_nonneg_left hx (mul_nonneg ht hδ)
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hδ')]
  have heq : (δ * x + t) / (1 + t * δ * x) - δ * ((x + t) / (1 + t * x)) =
      (1 - δ) * t *
        (1 + δ * (1 - t ^ 2) * x ^ 2 / ((1 + t * x) * (1 + t * δ * x))) := by
    set a := 1 + t * x
    set b := 1 + t * δ * x
    have ha : a ≠ 0 := ne_of_gt h₁
    have hb : b ≠ 0 := ne_of_gt h₂
    calc
      _ = ((δ * x + t) * a - δ * (x + t) * b) / (a * b) := by
        field_simp
      _ = ((1 - δ) * t * (a * b + δ * (1 - t ^ 2) * x ^ 2)) / (a * b) := by
        congr 1
        dsimp [a, b]
        ring
      _ = _ := by
        rw [mul_div_assoc, add_div, div_self (mul_ne_zero ha hb)]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hn : 0 ≤ δ * (1 - t ^ 2) * x ^ 2 :=
    mul_nonneg (mul_nonneg hδ (by nlinarith)) (sq_nonneg _)
  have hfrac := div_nonneg hn (mul_pos h₁ h₂).le
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hδ') ht) hfrac]

private theorem norm_expect (X ρ : Op d) (hXh : Xᴴ = X) (hX : X * X = 1)
    (hρ : ρ.PosSemidef) (htr : (trace ρ).re = 1) :
    -1 ≤ expect X ρ ∧ expect X ρ ≤ 1 := by
  have hu : X ∈ unitaryGroup (Fin d) ℂ :=
    mem_unitaryGroup_iff.mpr (by rw [star_eq_conjTranspose, hXh, hX])
  have huNeg : -X ∈ unitaryGroup (Fin d) ℂ :=
    mem_unitaryGroup_iff.mpr (by simp [star_eq_conjTranspose, hXh, hX])
  have hupper : expect X ρ ≤ traceNorm ρ :=
    (traceNorm_eq_max_re_tr_U ρ).2 ⟨⟨X, hu⟩, rfl⟩
  have hlower : expect (-X) ρ ≤ traceNorm ρ :=
    (traceNorm_eq_max_re_tr_U ρ).2 ⟨⟨-X, huNeg⟩, rfl⟩
  have hn : traceNorm ρ = 1 := by
    have h := congrArg Complex.re (traceNorm_of_posSemidef hρ)
    change traceNorm ρ = (trace ρ).re at h
    exact h.trans htr
  rw [hn] at hupper hlower
  refine ⟨?_, hupper⟩
  simp [expect, trace_neg] at hlower ⊢
  linarith

private theorem expect_filter (a b t : ℝ) (X ρ : Op d) (hX : X * X = 1)
    (htr : (trace ρ).re = 1) (hk : 0 < a^2 + b^2)
    (hratio : 2 * a * b = (a^2 + b^2) * t)
    (hpos : 0 < 1 + t * expect X ρ) :
    expect X (filtered a b X ρ) = (expect X ρ + t) / (1 + t * expect X ρ) := by
  have hnormal :
      (trace (boost a b X * ρ * boost a b X)).re = (a^2 + b^2) * (1 + t * expect X ρ) := by
    rw [trace_boost a b X ρ hX, htr, hratio]
    ring
  calc
    _ = ((trace (boost a b X * ρ * boost a b X)).re)⁻¹ *
        expect X (boost a b X * ρ * boost a b X) := by
      simp only [filtered, expect, Matrix.mul_smul, trace_smul, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    _ = _ := by
      rw [hnormal, trace_observable_boost a b X ρ hX, htr, hratio]
      set k := a^2 + b^2
      set x := expect X ρ
      have hk' : k ≠ 0 := ne_of_gt hk
      have hd' : 1 + t * x ≠ 0 := ne_of_gt hpos
      field_simp [hk', hd']

/-- The spin-flip expectation witnesses a uniform positive trace-norm defect. -/
theorem boost_pinching_trace_norm_lower (a b η : ℝ) (hba : b < a) (hb : 0 ≤ b)
    (hη : 0 ≤ η) (hη' : η ≤ 1)
    (X ρ : Op d) (hXh : Xᴴ = X) (hX : X * X = 1) (hdiag : ∀ i, X i i = 0)
    (hρ : ρ.PosSemidef) (htr : (trace ρ).re = 1) :
    η * (2*a*b/(a ^ 2 + b ^ 2)) ≤
      traceNorm (filtered a b X (dephase η ρ) - dephase η (filtered a b X ρ)) := by
  let k := a^2 + b^2
  let t := 2*a*b/k
  let δ := 1-η
  let x := expect X ρ
  have ha : 0 < a := hb.trans_lt hba
  have hk : 0 < k := by dsimp [k]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t < 1 := by
    apply (div_lt_iff₀ hk).2
    have hs := sq_pos_of_pos (sub_pos.mpr hba)
    dsimp [k]
    nlinarith
  have hδ : 0 ≤ δ := sub_nonneg.mpr hη'
  have hδ' : δ ≤ 1 := by dsimp [δ]; linarith
  have hx : -1 ≤ x := (norm_expect X ρ hXh hX hρ htr).1
  have hratio : 2*a*b = k*t := by dsimp [t]; field_simp
  have hp : 0 < 1 + t*x := by nlinarith [mul_nonneg ht (by linarith : 0 ≤ 1+x)]
  have hp' : 0 < 1 + t*δ*x := by
    have hmul := mul_le_mul_of_nonneg_left hx (mul_nonneg ht hδ)
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hδ')]
  have hD : expect X (dephase η ρ) = δ*x := expect_pinching X ρ η hdiag
  have hpinch : (trace (dephase η ρ)).re = 1 := by rw [trace_dephase, htr]
  have hfirst := expect_filter a b t X ρ hX htr hk hratio hp
  have hsecond := expect_filter a b t X (dephase η ρ) hX hpinch hk hratio
    (by rw [hD]; simpa only [mul_assoc] using hp')
  rw [hD] at hsecond
  have hdiff :
      expect X (filtered a b X (dephase η ρ) - dephase η (filtered a b X ρ)) =
        (δ*x+t)/(1+t*δ*x) - δ*((x+t)/(1+t*x)) := by
    have hsub (A B : Op d) : expect X (A - B) = expect X A - expect X B := by
      simp [expect, Matrix.mul_sub, trace_sub]
    rw [hsub, hsecond, expect_pinching X (filtered a b X ρ) η hdiag, hfirst]
    ring
  have hraw := (shift_bound t δ x ht ht' hδ hδ' hx).2
  have hu : X ∈ unitaryGroup (Fin d) ℂ :=
    mem_unitaryGroup_iff.mpr (by rw [star_eq_conjTranspose, hXh, hX])
  have hnorm :
      expect X (filtered a b X (dephase η ρ) - dephase η (filtered a b X ρ)) ≤
        traceNorm (filtered a b X (dephase η ρ) - dephase η (filtered a b X ρ)) :=
    (traceNorm_eq_max_re_tr_U _).2 ⟨⟨X, hu⟩, rfl⟩
  rw [hdiff] at hnorm
  have h := hraw.trans hnorm
  change η*t ≤ _
  convert h using 1
  dsimp [δ]
  ring

private def e (i : Fin 8) : Fin 8 → ℂ := Pi.single i 1

private def switch8 : Equiv.Perm (Fin 8) where
  toFun i := i + 4
  invFun i := i + 4
  left_inv := by decide
  right_inv := by decide

/-- The spin flip on the first bit of a spinor with a four-dimensional spectator. -/
def flip8 : Op 8 := switch8.permMatrix ℂ

/-- The pure coordinate state whose first spin component and spectator index are zero. -/
def density8 : Op 8 := vecMulVec (e 0) (star (e 0))

private theorem flip8_hermitian : flip8ᴴ = flip8 := by
  rw [flip8, conjTranspose_permMatrix]
  rfl

private theorem flip8_involution : flip8 * flip8 = 1 := by
  rw [flip8, ← permMatrix_mul]
  have h : switch8 * switch8 = 1 := by
    apply Equiv.ext
    intro i
    change switch8.invFun (switch8.toFun i) = i
    exact switch8.left_inv i
  rw [h, permMatrix_one]

private theorem flip8_diagonal (i : Fin 8) : flip8 i i = 0 := by
  fin_cases i <;> norm_num [flip8, switch8, PEquiv.toMatrix_apply]

private theorem flip8_mulVec_e0 : flip8 *ᵥ e 0 = e 4 := by
  rw [flip8, permMatrix_mulVec]
  funext i
  fin_cases i <;> norm_num [switch8, e, Function.comp_def, Pi.single_apply]

private theorem density8_fixed (η : ℝ) : dephase η density8 = density8 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [dephase, density8, Matrix.vecMulVec_apply, e, Pi.single_apply]

private def boostVector (a b : ℝ) : Fin 8 → ℂ := (a : ℂ) • e 0 + (b : ℂ) • e 4

private theorem boost_mulVec_e0 (a b : ℝ) : boost a b flip8 *ᵥ e 0 = boostVector a b := by
  simp [boost, boostVector, Matrix.add_mulVec, Matrix.smul_mulVec, flip8_mulVec_e0]

private theorem boosted_density (a b : ℝ) :
    boost a b flip8 * density8 * boost a b flip8 =
      vecMulVec (boostVector a b) (star (boostVector a b)) := by
  let B := boost (d := 8) a b flip8
  have hB : Bᴴ = B := by
    simp [B, boost, flip8_hermitian, Matrix.conjTranspose_smul]
  have hs : star (e 0) ᵥ* B = star (boostVector a b) := by
    rw [← hB, ← Matrix.star_mulVec]
    change star (boost a b flip8 *ᵥ e 0) = star (boostVector a b)
    rw [boost_mulVec_e0]
  change B * vecMulVec (e 0) (star (e 0)) * B = _
  rw [Matrix.mul_vecMulVec, (show B *ᵥ e 0 = boostVector a b from boost_mulVec_e0 a b),
    Matrix.vecMulVec_mul, hs]

private theorem filtered_density (a b : ℝ) :
    filtered a b flip8 density8 =
      ((a ^ 2 + b ^ 2)⁻¹ : ℝ) • vecMulVec (boostVector a b) (star (boostVector a b)) := by
  have ht : (trace (vecMulVec (boostVector a b) (star (boostVector a b)))).re = a ^ 2 + b ^ 2 := by
    norm_num [trace, Matrix.vecMulVec_apply, boostVector, e, Pi.single_apply, Fin.sum_univ_succ,
      Complex.add_re, Complex.mul_re, Complex.mul_im]
    ring
  unfold filtered
  dsimp only
  rw [boosted_density, ht]

private def vplus : Fin 8 → ℂ := e 0 + e 4
private def vminus : Fin 8 → ℂ := e 0 - e 4

private def P (c : ℝ) : Op 8 := c • vecMulVec vplus (star vplus)
private def N (c : ℝ) : Op 8 := c • vecMulVec vminus (star vminus)

private theorem PN_orthogonal (c : ℝ) : P c * N c = 0 := by
  have hinner : star vplus ⬝ᵥ vminus = 0 := by
    norm_num [vplus, vminus, dotProduct, e, Pi.single_apply, Fin.sum_univ_succ]
  rw [P, N, Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, hinner]
  simp

private theorem defect_as_difference (a b η : ℝ) :
    filtered a b flip8 (dephase η density8) - dephase η (filtered a b flip8 density8) =
      P (η * a * b * (a ^ 2 + b ^ 2)⁻¹ / 2) - N (η * a * b * (a ^ 2 + b ^ 2)⁻¹ / 2) := by
  rw [density8_fixed, filtered_density]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [dephase, P, N, Matrix.vecMulVec_apply, boostVector, vplus, vminus, e,
      Pi.single_apply, Matrix.smul_apply, Complex.real_smul] <;> ring

/-- The order defect attains the trace-norm bound on a diagonal pure input. -/
theorem boost_pinching_trace_norm_attained (a b η : ℝ) (hba : b < a) (hb : 0 ≤ b)
    (hη : 0 ≤ η) :
    traceNorm (filtered a b flip8 (dephase η density8) - dephase η (filtered a b flip8 density8)) =
      η * (2 * a * b / (a ^ 2 + b ^ 2)) := by
  set c := η * a * b * (a ^ 2 + b ^ 2)⁻¹ / 2
  have ha : 0 < a := hb.trans_lt hba
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hP : (P c).PosSemidef := (Matrix.posSemidef_vecMulVec_self_star _).smul hc
  have hN : (N c).PosSemidef := (Matrix.posSemidef_vecMulVec_self_star _).smul hc
  rw [defect_as_difference, traceNorm_sub_orthogonal (P c) (N c) hP hN (PN_orthogonal c)]
  norm_num [trace, P, N, vplus, vminus, Matrix.vecMulVec_apply, Matrix.smul_apply,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.add_re, e, Pi.single_apply,
    Fin.sum_univ_succ]
  dsimp [c]
  ring

example :
    flip8ᴴ = flip8 ∧ flip8 * flip8 = 1 ∧ (∀ i, flip8 i i = 0) ∧
    density8.PosSemidef ∧ (trace density8).re = 1 ∧
    traceNorm (filtered (5 / 3) (4 / 3) flip8 (dephase (1 / 2) density8) -
      dephase (1 / 2) (filtered (5 / 3) (4 / 3) flip8 density8)) = 20 / 41 := by
  refine ⟨flip8_hermitian, flip8_involution, flip8_diagonal,
    Matrix.posSemidef_vecMulVec_self_star _, ?_, ?_⟩
  · rw [density8, trace_vecMulVec, dotProduct_comm]
    norm_num [e, dotProduct_single]
  · rw [boost_pinching_trace_norm_attained _ _ _ (by norm_num) (by norm_num) (by norm_num)]
    norm_num

end

end D5.S3.Quantum.Measurement.Dephasing.FixedPinchingBoostDefect
