/- GID: D5/S3/Quantum/Recovery/NoncommutingQubit/PetzMidpointCoherentOverlap
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/NoncommutingQubit/PetzMidpointCoherentOverlap
   mirror-E: none(waiver:finite-algebraic-proof)
   anchors: []
   utility: none
   digest: Midpoint Gram bounds and the phase-aligned overlap of two conditional densities. -/

import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import D5.S3.Quantum.Foundation.FiniteStateChannel
import D5.S3.Weil.ZetaLinear.RankTrace
import D5.S3.Zeros.GRH.Lib.General.LinearAlgebra.FramedCoefficient

/-!
# Coherent midpoint overlap

The matrix inequality and its phase-aligned conditional-state readout are from
the conditional-overlap argument for retained-block-diagonal references. The trace bound
uses the two contraction slacks in different Hilbert–Schmidt factors.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius
open RHLinalg (rtrace rtrace_add rtrace_sub trace_mul_nonneg_of_posSemidef)
open D5.S3.Quantum.Foundation.FiniteStateChannel (DensityState)

namespace PetzMidpointCoherentOverlap

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ

/-- The midpoint between the identity and the observer block. -/
def midpoint (Z : Mat) : Mat := (2 : ℝ)⁻¹ • (1 + Z)

/-- The midpoint between the identity and the Hermitian part of the block. -/
def midpointEffect (Z : Mat) : Mat :=
  (2 : ℝ)⁻¹ • (1 + (selfAdjointPart ℝ Z : Mat))

/-- Completing the square gives the exact slack for the Hermitian part of `A * Z`. -/
private theorem midpoint_slack (A Z : Mat) (hA : A.IsHermitian) :
    (midpoint Z)ᴴ * A * midpoint Z - (selfAdjointPart ℝ (A * Z) : Mat) =
      (1 - midpoint Z)ᴴ * A * (1 - midpoint Z) := by
  have hpart : (selfAdjointPart ℝ (A * Z) : Mat) = (2 : ℝ)⁻¹ • (A * Z + Zᴴ * A) := by
    simp only [selfAdjointPart_apply_coe, invOf_eq_inv, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_mul, hA.eq]
  have hlinear : (selfAdjointPart ℝ (A * Z) : Mat) =
      A * midpoint Z + (midpoint Z)ᴴ * A - A := by
    rw [hpart]
    simp only [midpoint, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_add, Matrix.conjTranspose_one, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      smul_add]
    module
  rw [hlinear]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  abel

/-- The midpoint congruence dominates the Hermitian part of `A * Z` in Löwner order. -/
private theorem selfAdjointPart_mul_le_midpoint (A Z : Mat) (hA : A.PosSemidef) :
    (selfAdjointPart ℝ (A * Z) : Mat) ≤ (midpoint Z)ᴴ * A * midpoint Z := by
  rw [Matrix.le_iff, midpoint_slack A Z hA.isHermitian]
  exact hA.conjTranspose_mul_mul_same (1 - midpoint Z)

/-- The two Gram slacks keep the two orientations of the contraction separate. -/
private theorem midpointEffect_gram_slacks (Z : Mat) :
    midpointEffect Z - (midpoint Z)ᴴ * midpoint Z = (4 : ℝ)⁻¹ • (1 - Zᴴ * Z) ∧
    midpointEffect Z - midpoint Z * (midpoint Z)ᴴ = (4 : ℝ)⁻¹ • (1 - Z * Zᴴ) := by
  constructor <;>
    simp only [midpointEffect, selfAdjointPart_apply_coe, invOf_eq_inv,
      Matrix.star_eq_conjTranspose, midpoint, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_add, Matrix.conjTranspose_one, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      smul_add, smul_sub, smul_smul] <;>
    module

/-- Each midpoint Gram matrix lies below the same effect. -/
theorem midpoint_grams_le_effect (Z : Mat)
    (hleft : Zᴴ * Z ≤ 1) (hright : Z * Zᴴ ≤ 1) :
    (midpoint Z)ᴴ * midpoint Z ≤ midpointEffect Z ∧
      midpoint Z * (midpoint Z)ᴴ ≤ midpointEffect Z := by
  obtain ⟨hleftSlack, hrightSlack⟩ := midpointEffect_gram_slacks Z
  have hquarter : 0 ≤ (4 : ℝ)⁻¹ := by norm_num
  constructor
  · rw [Matrix.le_iff, hleftSlack]
    exact (Matrix.le_iff.mp hleft).smul hquarter
  · rw [Matrix.le_iff, hrightSlack]
    exact (Matrix.le_iff.mp hright).smul hquarter

/-- The complementary effect is obtained by replacing `Z` with `-Z`. -/
private theorem midpointEffect_bounds (Z : Mat) (hleft : Zᴴ * Z ≤ 1) :
    0 ≤ midpointEffect Z ∧ midpointEffect Z ≤ 1 := by
  have effect_nonneg (X : Mat) (hX : Xᴴ * X ≤ 1) : 0 ≤ midpointEffect X := by
    have hGram : (midpoint X)ᴴ * midpoint X ≤ midpointEffect X := by
      rw [Matrix.le_iff, (midpointEffect_gram_slacks X).1]
      exact (Matrix.le_iff.mp hX).smul (by norm_num : 0 ≤ (4 : ℝ)⁻¹)
    exact (Matrix.posSemidef_conjTranspose_mul_self (midpoint X)).nonneg.trans hGram
  have hneg : (-Z)ᴴ * (-Z) ≤ 1 := by
    simpa only [Matrix.conjTranspose_neg, neg_mul_neg] using hleft
  have hcomplement : 1 - midpointEffect Z = midpointEffect (-Z) := by
    simp only [midpointEffect, selfAdjointPart_apply_coe, invOf_eq_inv,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_neg, smul_add, smul_neg,
      smul_smul]
    module
  refine ⟨effect_nonneg Z hleft, ?_⟩
  rw [Matrix.le_iff, hcomplement]
  exact (effect_nonneg (-Z) hneg).posSemidef

omit [DecidableEq n] in
private theorem rtrace_mul_selfAdjointPart {C : Mat} (hC : C.IsHermitian) (X : Mat) :
    rtrace (C * (selfAdjointPart ℝ X : Mat)) = rtrace (C * X) := by
  have hstar : (C * Xᴴ).trace = star ((C * X).trace) := by
    calc
      (C * Xᴴ).trace = ((X * C)ᴴ).trace := by rw [Matrix.conjTranspose_mul, hC.eq]
      _ = star ((X * C).trace) := Matrix.trace_conjTranspose _
      _ = star ((C * X).trace) := by rw [Matrix.trace_mul_comm X C]
  simp only [selfAdjointPart_apply_coe, invOf_eq_inv, Matrix.star_eq_conjTranspose,
    Matrix.mul_smul, Matrix.mul_add, rtrace, Matrix.trace_smul, Matrix.trace_add, hstar,
    RCLike.smul_re, map_add]
  simp only [RCLike.re_eq_complex_re, Complex.star_def, Complex.conj_re]
  ring

/-- The coherent overlap bound holds for arbitrary finite complex PSD matrices. -/
theorem coherent_midpoint_overlap (A B Z : Mat) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hleft : Zᴴ * Z ≤ 1) (hright : Z * Zᴴ ≤ 1) :
    rtrace (A * Z * B) ≤
      Real.sqrt (rtrace ((A * A) * midpointEffect Z)) *
        Real.sqrt (rtrace ((B * B) * midpointEffect Z)) := by
  let M := midpoint Z
  let E := midpointEffect Z
  obtain ⟨hleftGram, hrightGram⟩ := midpoint_grams_le_effect Z hleft hright
  have trace_mono {C X Y : Mat} (hC : C.PosSemidef) (hXY : X ≤ Y) :
      rtrace (C * X) ≤ rtrace (C * Y) := by
    have hslack : 0 ≤ rtrace (C * (Y - X)) :=
      trace_mul_nonneg_of_posSemidef hC (Matrix.le_iff.mp hXY)
    simpa only [Matrix.mul_sub, rtrace_sub, sub_nonneg] using hslack
  have hs_norm (C X : Mat) (hC : C.IsHermitian) :
      ‖C * X‖ ^ 2 = rtrace ((C * C) * (X * Xᴴ)) := by
    calc
      ‖C * X‖ ^ 2 = rtrace ((C * X)ᴴ * (C * X)) := by
        simpa only [rtrace, RCLike.re_eq_complex_re, Complex.ofReal_re] using
          (congrArg Complex.re (_root_.trace_star_mul_self_eq_norm_sq (X := C * X))).symm
      _ = rtrace (Xᴴ * ((C * C) * X)) := by
        simp only [Matrix.conjTranspose_mul, hC.eq, Matrix.mul_assoc]
      _ = rtrace ((C * C) * (X * Xᴴ)) := by
        unfold rtrace
        rw [Matrix.trace_mul_comm Xᴴ ((C * C) * X), Matrix.mul_assoc]
  have hA_sq : (A * A).PosSemidef := by simpa only [pow_two] using hA.pow 2
  have hB_sq : (B * B).PosSemidef := by simpa only [pow_two] using hB.pow 2
  have hsA : ‖A * M‖ ^ 2 ≤ rtrace ((A * A) * E) := by
    rw [hs_norm A M hA.isHermitian]
    exact trace_mono hA_sq hrightGram
  have hsB : ‖B * Mᴴ‖ ^ 2 ≤ rtrace ((B * B) * E) := by
    rw [hs_norm B Mᴴ hB.isHermitian, Matrix.conjTranspose_conjTranspose]
    exact trace_mono hB_sq hleftGram
  have hnormA := (Real.le_sqrt (norm_nonneg (A * M)) ((sq_nonneg _).trans hsA)).2 hsA
  have hnormB := (Real.le_sqrt (norm_nonneg (B * Mᴴ)) ((sq_nonneg _).trans hsB)).2 hsB
  have hcycle : (B * (Mᴴ * A * M)).trace = ((A * M) * (B * Mᴴ)).trace := by
    calc
      _ = ((B * Mᴴ) * (A * M)).trace := by simp only [Matrix.mul_assoc]
      _ = _ := Matrix.trace_mul_comm _ _
  calc
    rtrace (A * Z * B) = rtrace (B * (selfAdjointPart ℝ (A * Z) : Mat)) := by
      rw [rtrace_mul_selfAdjointPart hB.isHermitian]
      exact congrArg Complex.re (Matrix.trace_mul_comm (A * Z) B)
    _ ≤ rtrace (B * (Mᴴ * A * M)) :=
      trace_mono hB (selfAdjointPart_mul_le_midpoint A Z hA)
    _ = rtrace ((A * M) * (B * Mᴴ)) := by unfold rtrace; rw [hcycle]
    _ ≤ ‖((A * M) * (B * Mᴴ)).trace‖ := Complex.re_le_norm _
    _ ≤ ‖A * M‖ * ‖B * Mᴴ‖ :=
      _root_.norm_trace_mul_le (X := A * M) (Y := B * Mᴴ) le_rfl le_rfl
    _ ≤ Real.sqrt (rtrace ((A * A) * E)) * Real.sqrt (rtrace ((B * B) * E)) :=
      mul_le_mul hnormA hnormB (norm_nonneg _) (Real.sqrt_nonneg _)

/-- A unit phase makes the normalized overlap nonnegative and gives its effect weights. -/
private theorem phase_aligned_midpoint_weights (A B Z : Mat)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hA_one : (A * A).trace = 1)
    (hB_one : (B * B).trace = 1) (hleft : Zᴴ * Z ≤ 1) (hright : Z * Zᴴ ≤ 1) :
    ∃ phase : ℂ, ‖phase‖ = 1 ∧
      let X : Mat := phase • Z
      let x := ‖(A * Z * B).trace‖
      let u := rtrace ((A * A) * midpointEffect X)
      let v := rtrace ((B * B) * midpointEffect X)
      Xᴴ * X ≤ 1 ∧ X * Xᴴ ≤ 1 ∧ (A * X * B).trace = (x : ℂ) ∧
        0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧ x ^ 2 ≤ u * v ∧ x ^ 2 ≤ u ∧ x ^ 2 ≤ v ∧
        rtrace ((A * A) * X) = 2 * u - 1 ∧ rtrace ((B * B) * X) = 2 * v - 1 := by
  obtain ⟨phase, hphase, hphaseTrace⟩ := Complex.exists_norm_eq_mul_self (A * Z * B).trace
  let X : Mat := phase • Z
  let x := ‖(A * Z * B).trace‖
  let u := rtrace ((A * A) * midpointEffect X)
  let v := rtrace ((B * B) * midpointEffect X)
  have hunitLeft : star phase * phase = 1 := by
    simpa only [Complex.star_def, hphase, one_pow, Complex.ofReal_one] using
      Complex.conj_mul' phase
  have hunitRight : phase * star phase = 1 := by rw [mul_comm phase, hunitLeft]
  have hXleft : Xᴴ * X ≤ 1 := by
    change (phase • Z)ᴴ * (phase • Z) ≤ 1
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hunitLeft, one_smul]
    exact hleft
  have hXright : X * Xᴴ ≤ 1 := by
    change (phase • Z) * (phase • Z)ᴴ ≤ 1
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hunitRight, one_smul]
    exact hright
  have htrace : (A * X * B).trace = (x : ℂ) := by
    simpa only [X, x, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      using hphaseTrace.symm
  obtain ⟨hE0, hE1⟩ := midpointEffect_bounds X hXleft
  have weight_bounds {C : Mat} (hC : C.PosSemidef) (hC_one : C.trace = 1) :
      0 ≤ rtrace (C * midpointEffect X) ∧ rtrace (C * midpointEffect X) ≤ 1 ∧
        rtrace (C * X) = 2 * rtrace (C * midpointEffect X) - 1 := by
    have hnorm : rtrace C = 1 := by simp only [rtrace, hC_one, RCLike.one_re]
    have hcomplement := trace_mul_nonneg_of_posSemidef hC (Matrix.le_iff.mp hE1)
    change 0 ≤ rtrace (C * (1 - midpointEffect X)) at hcomplement
    have hup : rtrace (C * midpointEffect X) ≤ 1 := by
      simpa only [Matrix.mul_sub, Matrix.mul_one, rtrace_sub, hnorm, sub_nonneg] using hcomplement
    refine ⟨trace_mul_nonneg_of_posSemidef hC hE0.posSemidef, hup, ?_⟩
    have heffect : rtrace (C * midpointEffect X) =
        (2 : ℝ)⁻¹ * (rtrace C + rtrace (C * (selfAdjointPart ℝ X : Mat))) := by
      simp only [midpointEffect, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, rtrace,
        Matrix.trace_smul, Matrix.trace_add, RCLike.smul_re, map_add]
    rw [heffect, rtrace_mul_selfAdjointPart hC.isHermitian, hnorm]
    ring
  have hA_sq : (A * A).PosSemidef := by simpa only [pow_two] using hA.pow 2
  have hB_sq : (B * B).PosSemidef := by simpa only [pow_two] using hB.pow 2
  obtain ⟨hu0, hu1, hReadA⟩ := weight_bounds hA_sq hA_one
  obtain ⟨hv0, hv1, hReadB⟩ := weight_bounds hB_sq hB_one
  have hx : 0 ≤ x := norm_nonneg _
  have hoverlap : x ≤ Real.sqrt u * Real.sqrt v := by
    have h := coherent_midpoint_overlap A B X hA hB hXleft hXright
    change rtrace (A * X * B) ≤ Real.sqrt u * Real.sqrt v at h
    simpa only [rtrace, htrace, RCLike.re_eq_complex_re, Complex.ofReal_re] using h
  have hproduct : x ^ 2 ≤ u * v := by
    apply (Real.le_sqrt hx (mul_nonneg hu0 hv0)).mp
    rwa [Real.sqrt_mul hu0 v]
  have hxu : x ^ 2 ≤ u := hproduct.trans (mul_le_of_le_one_right hu0 hv1)
  have hxv : x ^ 2 ≤ v := hproduct.trans (mul_le_of_le_one_left hv0 hu1)
  exact ⟨phase, hphase, hXleft, hXright, htrace, hu0, hu1, hv0, hv1,
    hproduct, hxu, hxv, hReadA, hReadB⟩

/-- The ordinary-Petz conditional square roots give the geometric overlap, while
the arithmetic density gives the readout `2 * (p * u + q * v) - 1`. -/
theorem conditional_midpoint_weights (α β : DensityState n) (Z : Mat)
    (p q : ℝ) (hpq : p + q = 1) (hleft : Zᴴ * Z ≤ 1) (hright : Z * Zᴴ ≤ 1) :
    let a : Mat := CStarMatrix.ofMatrix.symm α.1
    let b : Mat := CStarMatrix.ofMatrix.symm β.1
    ∃ phase : ℂ, ‖phase‖ = 1 ∧
      let X : Mat := phase • Z
      let x := ‖(CFC.sqrt a * Z * CFC.sqrt b).trace‖
      let u := rtrace (a * midpointEffect X)
      let v := rtrace (b * midpointEffect X)
      Xᴴ * X ≤ 1 ∧ X * Xᴴ ≤ 1 ∧ (CFC.sqrt a * X * CFC.sqrt b).trace = (x : ℂ) ∧
        0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧ x ^ 2 ≤ u * v ∧ x ^ 2 ≤ u ∧ x ^ 2 ≤ v ∧
        rtrace ((p • a + q • b) * X) = 2 * (p * u + q * v) - 1 := by
  dsimp only
  let a : Mat := CStarMatrix.ofMatrix.symm α.1
  let b : Mat := CStarMatrix.ofMatrix.symm β.1
  have ha : 0 ≤ a := map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm α.nonnegative
  have hb : 0 ≤ b := map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm β.nonnegative
  have ha_square : CFC.sqrt a * CFC.sqrt a = a := by
    simpa only [pow_two] using CFC.sq_sqrt a ha
  have hb_square : CFC.sqrt b * CFC.sqrt b = b := by
    simpa only [pow_two] using CFC.sq_sqrt b hb
  have ha_one : (CFC.sqrt a * CFC.sqrt a).trace = 1 :=
    (congrArg Matrix.trace ha_square).trans α.trace_eq_one
  have hb_one : (CFC.sqrt b * CFC.sqrt b).trace = 1 :=
    (congrArg Matrix.trace hb_square).trans β.trace_eq_one
  have h := phase_aligned_midpoint_weights (CFC.sqrt a) (CFC.sqrt b) Z
    (CFC.sqrt_nonneg a).posSemidef (CFC.sqrt_nonneg b).posSemidef ha_one hb_one hleft hright
  simp only [ha_square, hb_square] at h
  obtain ⟨phase, hphase, hXleft, hXright, htrace, hu0, hu1, hv0, hv1, huv, hxu, hxv,
    hReadA, hReadB⟩ := h
  refine ⟨phase, hphase, hXleft, hXright, htrace, hu0, hu1, hv0, hv1, huv, hxu, hxv, ?_⟩
  let X : Mat := phase • Z
  let u := rtrace (a * midpointEffect X)
  let v := rtrace (b * midpointEffect X)
  change rtrace ((p • a + q • b) * X) = 2 * (p * u + q * v) - 1
  have hscale (t : ℝ) (Y : Mat) : rtrace (t • Y) = t * rtrace Y := by
    simp only [rtrace, Matrix.trace_smul, RCLike.smul_re]
  calc
    rtrace ((p • a + q • b) * X) = p * rtrace (a * X) + q * rtrace (b * X) := by
      simp only [Matrix.add_mul, Matrix.smul_mul, rtrace_add, hscale]
    _ = p * (2 * u - 1) + q * (2 * v - 1) := by
      change rtrace (a * X) = 2 * u - 1 at hReadA
      change rtrace (b * X) = 2 * v - 1 at hReadB
      rw [hReadA, hReadB]
    _ = 2 * (p * u + q * v) - (p + q) := by ring
    _ = 2 * (p * u + q * v) - 1 := by rw [hpq]

end PetzMidpointCoherentOverlap
