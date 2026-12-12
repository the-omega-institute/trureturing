/- GID: D5/S3/Geometry/Lorentz/NormalizedQubitSpinLink
   generality: I
   mirror-B: D5/B/S3/Geometry/Lorentz/NormalizedQubitSpinLink
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: Compatible normalized qubit spin links have a unique middle special-unitary factor. -/

import D5.S3.Geometry.Hyperbolic.BlochBallKleinModel
import D5.S3.Geometry.Lorentz.SL2CLorentzCover4D
import Mathlib.Analysis.Matrix.Order

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped Matrix ComplexOrder MatrixOrder
open D5.S3.Geometry.Lorentz.SL2CLorentzCover4D
open D5.S3.Geometry.Hyperbolic.BlochBallKleinModel
open D5.S3.Quantum.Information.ActualPureQubitCostInfimum

namespace D5.S3.Geometry.Lorentz.NormalizedQubitSpinLink

noncomputable section

/-- Positive square root of the real determinant of a full-rank density. -/
private def densityScale (X : H2) : ℝ := Real.sqrt X.det.re

private theorem densityScale_pos {X : H2} (hX : X.PosDef) : 0 < densityScale X :=
  Real.sqrt_pos.2 (Complex.lt_def.1 hX.det_pos).1

private theorem densityScale_sq {X : H2} (hX : X.PosDef) :
    ((densityScale X ^ 2 : ℝ) : ℂ) = X.det := by
  have h := Complex.nonneg_iff.1 hX.det_pos.le
  rw [densityScale, Real.sq_sqrt h.1]
  exact Complex.ext rfl h.2

private def normalizedDensity (X : H2) : H2 := ((densityScale X)⁻¹ : ℝ) • X

private theorem normalizedDensity_posDef {X : H2} (hX : X.PosDef) :
    (normalizedDensity X).PosDef := hX.smul (inv_pos.mpr (densityScale_pos hX))

private theorem normalizedDensity_det {X : H2} (hX : X.PosDef) :
    (normalizedDensity X).det = 1 := by
  rw [normalizedDensity, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.det_smul,
    Fintype.card_fin, ← densityScale_sq hX]
  push_cast
  rw [inv_pow]
  exact inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr
    (densityScale_pos hX).ne'))

private def densityBoostMatrix (X : H2) : H2 := CFC.sqrt (normalizedDensity X)

private theorem densityBoost_sq {X : H2} (hX : X.PosDef) :
    densityBoostMatrix X * densityBoostMatrix X = normalizedDensity X := by
  rw [← sq]
  exact CFC.sq_sqrt _ (normalizedDensity_posDef hX).posSemidef.nonneg

private theorem densityBoost_det {X : H2} (hX : X.PosDef) :
    (densityBoostMatrix X).det = 1 := by
  unfold densityBoostMatrix
  rw [Matrix.PosSemidef.det_sqrt (normalizedDensity_posDef hX).posSemidef,
    normalizedDensity_det hX]
  simp

private theorem densityBoost_posDef {X : H2} (hX : X.PosDef) :
    (densityBoostMatrix X).PosDef := by
  have h : (densityBoostMatrix X).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (normalizedDensity X))
  exact h.posDef_iff_det_ne_zero.mpr (by rw [densityBoost_det hX]; exact one_ne_zero)

/-- The positive determinant-one boost to the input density lift. -/
def densityBoost (X : H2) (hX : X.PosDef) : SL2C :=
  ⟨densityBoostMatrix X, densityBoost_det hX⟩

private def congruence (A : SL2C) (X : H2) : H2 := (A : H2) * X * (A : H2)ᴴ

private theorem congruence_mul (A B : SL2C) (X : H2) :
    congruence (A * B) X = congruence A (congruence B X) := by
  simp [congruence, Matrix.conjTranspose_mul, mul_assoc]

private theorem congruence_one (X : H2) : congruence 1 X = X := by simp [congruence]

private theorem congruence_smul (A : SL2C) (c : ℝ) (X : H2) :
    congruence A (c • X) = c • congruence A X := by
  simp [congruence]

private theorem congruence_det (A : SL2C) (X : H2) :
    (congruence A X).det = X.det := by
  simp [congruence, Matrix.det_mul, Matrix.det_conjTranspose]

private theorem congruence_posDef (A : SL2C) {X : H2} (hX : X.PosDef) :
    (congruence A X).PosDef :=
  hX.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).2 (by simp)))

private theorem congruence_boost_one {X : H2} (hX : X.PosDef) :
    congruence (densityBoost X hX) 1 = normalizedDensity X := by
  unfold congruence densityBoost
  change densityBoostMatrix X * 1 * (densityBoostMatrix X)ᴴ = _
  rw [mul_one, (densityBoost_posDef hX).isHermitian.eq, densityBoost_sq hX]

/-- The real trace of the unnormalized congruence output. -/
def traceFactor (A : SL2C) (X : H2) : ℝ := (congruence A X).trace.re

private theorem traceFactor_pos (A : SL2C) {X : H2} (hX : X.PosDef) :
    0 < traceFactor A X := (Complex.lt_def.1 (congruence_posDef A hX).trace_pos).1

private theorem traceFactor_eq_div (A : SL2C) {X Y : H2} (hX : X.PosDef) (hY : Y.PosDef)
    (h : congruence A X = traceFactor A X • Y) :
    traceFactor A X = densityScale X / densityScale Y := by
  have he := congrArg Matrix.det h
  rw [congruence_det, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.det_smul,
    Fintype.card_fin, ← densityScale_sq hX, ← densityScale_sq hY] at he
  have he' : densityScale X ^ 2 = (traceFactor A X * densityScale Y) ^ 2 := by
    have heR := congrArg Complex.re he
    simpa [RCLike.algebraMap_eq_ofReal, ← Complex.ofReal_pow, mul_pow,
      Complex.re_ofReal_mul] using heR
  have hprod : 0 < traceFactor A X * densityScale Y :=
    mul_pos (traceFactor_pos A hX) (densityScale_pos hY)
  apply (eq_div_iff (densityScale_pos hY).ne').2
  nlinarith [densityScale_pos hX]

private theorem traceFactor_eq_sqrt_ratio (A : SL2C) {X Y : H2} (hX : X.PosDef) (hY : Y.PosDef)
    (h : congruence A X = traceFactor A X • Y) :
    traceFactor A X = Real.sqrt (X.det.re / Y.det.re) := by
  rw [traceFactor_eq_div A hX hY h, densityScale, densityScale,
    Real.sqrt_div (Complex.nonneg_iff.mp hX.det_pos.le).1]

private theorem compatible_iff_normalized (A : SL2C) {X Y : H2}
    (hX : X.PosDef) (hY : Y.PosDef) (htraceY : Y.trace = 1) :
    congruence A X = traceFactor A X • Y ↔
      congruence A (normalizedDensity X) = normalizedDensity Y := by
  have hs := (densityScale_pos hX).ne'
  have ht := (densityScale_pos hY).ne'
  constructor
  · intro h
    rw [normalizedDensity, congruence_smul, h, smul_smul, traceFactor_eq_div A hX hY h]
    unfold normalizedDensity
    congr 1
    field_simp
  · intro h
    have he := congrArg (densityScale X • ·) h
    rw [normalizedDensity, congruence_smul, smul_smul, mul_inv_cancel₀ hs, one_smul,
      normalizedDensity, smul_smul, ← div_eq_mul_inv] at he
    have htr : traceFactor A X = densityScale X / densityScale Y := by
      have hr := congrArg (fun M : H2 => M.trace.re) he
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), trace_smul, smul_eq_mul, htraceY,
        mul_one] at hr
      exact hr
    rwa [htr]

/-- The unique special unitary middle factor for a fixed lift. -/
private theorem normalized_iff_existsUnique_su2 (A : SL2C) {X Y : H2}
    (hX : X.PosDef) (hY : Y.PosDef) :
    congruence A (normalizedDensity X) = normalizedDensity Y ↔
      ∃! U : SL2C, congruence U 1 = 1 ∧
        A = densityBoost Y hY * U * (densityBoost X hX)⁻¹ := by
  let S := densityBoost X hX
  let T := densityBoost Y hY
  rw [← congruence_boost_one hX, ← congruence_boost_one hY]
  change congruence A (congruence S 1) = congruence T 1 ↔
    ∃! U : SL2C, congruence U 1 = 1 ∧ A = T * U * S⁻¹
  constructor
  · intro h
    refine ⟨T⁻¹ * A * S, ⟨?_, by group⟩, ?_⟩
    rw [congruence_mul, congruence_mul, h, ← congruence_mul, inv_mul_cancel,
      congruence_one]
    intro V hV
    rw [hV.2]
    group
  · rintro ⟨U, ⟨hU, hA⟩, _⟩
    rw [hA, ← congruence_mul, show T * U * S⁻¹ * S = T * U by group,
      congruence_mul, hU]

private theorem spinLink_iff_existsUnique_su2 (A : SL2C) {X Y : H2}
    (hX : X.PosDef) (hY : Y.PosDef) (htraceY : Y.trace = 1) :
    congruence A X = traceFactor A X • Y ↔
      ∃! U : SL2C, (U : H2) * (U : H2)ᴴ = 1 ∧
        A = densityBoost Y hY * U * (densityBoost X hX)⁻¹ := by
  rw [compatible_iff_normalized A hX hY htraceY]
  simpa only [congruence, mul_one] using normalized_iff_existsUnique_su2 A hX hY

/-- The unit future vector represented by the determinant-normalized density. -/
private theorem density_bloch_reconstruct {X : H2} (hX : X.IsHermitian) (htr : X.trace = 1) :
    X = blochMatrix 1 (bloch X) := by
  simpa only [htr, Complex.one_re] using (bloch_geometry_of_isHermitian X hX).1

private theorem blochFilter_iff_compatible (A : SL2C) {X Y : H2}
    (hX : X.PosDef) (hY : Y.PosDef) (htraceX : X.trace = 1) (htraceY : Y.trace = 1) :
    blochFilter (A : H2) (bloch X) = bloch Y ↔ congruence A X = traceFactor A X • Y := by
  have hf : blochFilter (A : H2) (bloch X) =
      (traceFactor A X)⁻¹ • bloch (congruence A X) := by
    unfold blochFilter
    rw [← density_bloch_reconstruct hX.isHermitian htraceX]
    rfl
  have hb (c : ℝ) (M : H2) : bloch (c • M) = c • bloch M := blochLinear.map_smul c M
  rw [hf]
  have hp := (traceFactor_pos A hX).ne'
  constructor
  · intro h
    let Z := (traceFactor A X)⁻¹ • congruence A X
    have hZpos : Z.PosDef := (congruence_posDef A hX).smul (inv_pos.mpr (traceFactor_pos A hX))
    have hZbloch : bloch Z = bloch Y := (hb _ _).trans h
    have hZtrace : Z.trace = 1 := by
      have hm := Complex.nonneg_iff.mp (congruence_posDef A hX).trace_pos.le
      have htrace : (congruence A X).trace = (traceFactor A X : ℂ) := Complex.ext rfl hm.2.symm
      have hp' : (traceFactor A X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
      change ((traceFactor A X)⁻¹ • congruence A X).trace = 1
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), trace_smul, smul_eq_mul, htrace]
      change (((traceFactor A X)⁻¹ : ℝ) : ℂ) * (traceFactor A X : ℂ) = 1
      rw [Complex.ofReal_inv]
      exact inv_mul_cancel₀ hp'
    have hZY : Z = Y := by
      rw [density_bloch_reconstruct hZpos.isHermitian hZtrace, hZbloch,
        ← density_bloch_reconstruct hY.isHermitian htraceY]
    have he := congrArg (traceFactor A X • ·) hZY
    change traceFactor A X • ((traceFactor A X)⁻¹ • congruence A X) = _ at he
    rwa [smul_smul, mul_inv_cancel₀ hp, one_smul] at he
  · intro h
    conv_lhs => rw [h, hb, smul_smul, inv_mul_cancel₀ hp, one_smul]

/-- A fixed compatible spin lift has a unique special-unitary factor between the positive boosts. -/
theorem blochFilter_iff_existsUnique_su2 (A : SL2C) {X Y : H2}
    (hX : X.PosDef) (hY : Y.PosDef) (htraceX : X.trace = 1) (htraceY : Y.trace = 1) :
    blochFilter (A : H2) (bloch X) = bloch Y ↔
      ∃! U : SL2C, (U : H2) * (U : H2)ᴴ = 1 ∧
        A = densityBoost Y hY * U * (densityBoost X hX)⁻¹ :=
  (blochFilter_iff_compatible A hX hY htraceX htraceY).trans
    (spinLink_iff_existsUnique_su2 A hX hY htraceY)

/-- On a compatible link the trace factor equals the positive determinant ratio square root. -/
theorem blochFilter_traceFactor (A : SL2C) {X Y : H2}
    (hX : X.PosDef) (hY : Y.PosDef) (htraceX : X.trace = 1) (htraceY : Y.trace = 1)
    (h : blochFilter (A : H2) (bloch X) = bloch Y) :
    traceFactor A X = Real.sqrt (X.det.re / Y.det.re) :=
  traceFactor_eq_sqrt_ratio A hX hY ((blochFilter_iff_compatible A hX hY htraceX htraceY).mp h)

end
end D5.S3.Geometry.Lorentz.NormalizedQubitSpinLink
