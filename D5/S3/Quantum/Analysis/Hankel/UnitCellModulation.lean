/- GID: D5/S3/Quantum/Analysis/Hankel/UnitCellModulation
   generality: I
   mirror-B: D5/B/S3/Quantum/Analysis/Hankel/UnitCellModulation
   mirror-E: none(waiver:analytic-inequality)
   anchors: []
   utility: none
   digest: Unitary plane-wave modulation and its normalized rank-one trace-class projections. -/

import D5.S3.Quantum.Analysis.Hankel.FiniteWindow
import D5.S3.Quantum.Analysis.Hankel.TraceClassSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open MeasureTheory Set Real Filter ContinuousLinearMap InnerProductSpace
open scoped ENNReal InnerProductSpace

namespace D5.S3.Quantum.Analysis.Hankel.CauchyCell

open D5.S3.Quantum.Analysis.Hankel

noncomputable section

private def rotation (a x : ℝ) : ℂ :=
  Complex.exp (((a * x : ℝ) : ℂ) * Complex.I)

private theorem rotation_norm (a x : ℝ) : ‖rotation a x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem rotation_inv (a x : ℝ) : rotation a x * rotation (-a) x = 1 := by
  unfold rotation
  rw [← Complex.exp_add]
  have e : ((↑(a * x) : ℂ) * Complex.I + ↑(-a * x) * Complex.I) = 0 := by push_cast; ring
  rw [e, Complex.exp_zero]

private theorem rotatedMemLp {ell : ℝ} (a : ℝ) (u : Cell ell) :
    MemLp (fun x => rotation a x * u x) 2 (cellMeasure ell) := by
  have h : Continuous (rotation a) := by unfold rotation; fun_prop
  apply (Lp.memLp u).of_le_mul (c := 1) (h.aestronglyMeasurable.mul (Lp.memLp u).aestronglyMeasurable)
  exact Eventually.of_forall fun x => by rw [Pi.mul_apply, norm_mul, rotation_norm, one_mul]

private def rotated {ell : ℝ} (a : ℝ) (u : Cell ell) : Cell ell :=
  (rotatedMemLp a u).toLp (fun x => rotation a x * u x)

private theorem rotated_ae {ell : ℝ} (a : ℝ) (u : Cell ell) :
    (rotated a u : ℝ → ℂ) =ᵐ[cellMeasure ell] fun x => rotation a x * u x :=
  MemLp.coeFn_toLp _

private def rotationIso (ell a : ℝ) : Cell ell →ₗᵢ[ℂ] Cell ell where
  toFun := rotated a
  map_add' u v := by
    apply Lp.ext
    filter_upwards [rotated_ae a (u+v), rotated_ae a u, rotated_ae a v, Lp.coeFn_add u v,
      Lp.coeFn_add (rotated a u) (rotated a v)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₅,Pi.add_apply,h₂,h₃,h₄,Pi.add_apply,mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [rotated_ae a (c • u), rotated_ae a u, Lp.coeFn_smul c u,
      Lp.coeFn_smul c (rotated a u)] with x h₁ h₂ h₃ h₄
    rw [RingHom.id_apply, h₁,h₄,Pi.smul_apply,h₂,h₃,Pi.smul_apply]
    simp only [smul_eq_mul]
    ring
  norm_map' u := by
    change ‖rotated a u‖ = ‖u‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.memLp (rotated a u)).aestronglyMeasurable
      (Lp.memLp u).aestronglyMeasurable
    filter_upwards [rotated_ae a u] with x hx
    rw [hx, norm_mul, rotation_norm, one_mul]

def rotationUnitary (ell a : ℝ) : Cell ell ≃ₗᵢ[ℂ] Cell ell :=
  LinearIsometryEquiv.ofSurjective (rotationIso ell a) (by
    intro u
    refine ⟨rotated (-a) u, ?_⟩
    apply Lp.ext
    change (rotated a (rotated (-a) u) : ℝ → ℂ) =ᵐ[cellMeasure ell] u
    filter_upwards [rotated_ae a (rotated (-a) u), rotated_ae (-a) u] with x h₁ h₂
    rw [h₁,h₂,← mul_assoc,rotation_inv,one_mul])

/-- The cell unitary multiplies its representative by the unit-modulus phase. -/
theorem rotationUnitary_ae (ell a : ℝ) (u : Cell ell) :
    (rotationUnitary ell a u : ℝ → ℂ) =ᵐ[cellMeasure ell]
      fun x => Complex.exp (((a * x : ℝ) : ℂ) * Complex.I) * u x :=
  rotated_ae a u

def constantWave : Cell 1 :=
  (memLp_const (p := 2) (μ := cellMeasure 1) (1 : ℂ)).toLp (fun _ => 1)

theorem constantWave_ae : (constantWave : ℝ → ℂ) =ᵐ[cellMeasure 1] fun _ => 1 :=
  MemLp.coeFn_toLp _

theorem constantWave_norm : ‖constantWave‖ = 1 := by
  unfold constantWave
  rw [Lp.norm_toLp, eLpNorm_const' _ (by norm_num) (by norm_num)]
  have h : cellMeasure 1 Set.univ = 1 := by
    simp [cellMeasure]
  rw [h]
  simp

def unitCellWave (a : ℝ) : Cell 1 := rotationUnitary 1 a constantWave

theorem unitCellWave_ae (a : ℝ) :
    (unitCellWave a : ℝ → ℂ) =ᵐ[cellMeasure 1]
      fun x => Complex.exp (((a * x : ℝ) : ℂ) * Complex.I) := by
  filter_upwards [rotationUnitary_ae 1 a constantWave, constantWave_ae] with x hx h1
  rw [show unitCellWave a x = _ from hx, h1, mul_one]

theorem unitCellWave_norm (a : ℝ) : ‖unitCellWave a‖ = 1 := by
  rw [unitCellWave, LinearIsometryEquiv.norm_map, constantWave_norm]

private theorem exp_rotation_distance_le (a b x : ℝ) :
    ‖Complex.exp (((a * x : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((b * x : ℝ) : ℂ) * Complex.I)‖ ≤ |a - b| * |x| := by
  have hf :
      Complex.exp (((a * x : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((b * x : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((b * x : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * (((a - b) * x : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hf, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← abs_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Modulation on the unit cell is Lipschitz in operator norm. -/
theorem unit_modulation_lipschitz :
    LipschitzWith 1 (fun a : ℝ => (rotationUnitary 1 a).toLinearIsometry.toContinuousLinearMap) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simp only [dist_eq_norm, NNReal.coe_one, one_mul, Real.norm_eq_abs]
  apply opNorm_le_bound _ (abs_nonneg _)
  intro u
  change ‖rotationUnitary 1 a u - rotationUnitary 1 b u‖ ≤ |a - b| * ‖u‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [rotationUnitary_ae 1 a u, rotationUnitary_ae 1 b u,
    Lp.coeFn_sub (rotationUnitary 1 a u) (rotationUnitary 1 b u),
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hy hsub hxcell
  rw [hsub, Pi.sub_apply, hx, hy, ← sub_mul, norm_mul]
  have h : |x| ≤ 1 := by simpa only [abs_of_pos hxcell.1] using hxcell.2.le
  exact mul_le_mul_of_nonneg_right ((exp_rotation_distance_le a b x).trans
    ((mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (mul_one _))) (norm_nonneg _)

private theorem wave_dist_le (a b : ℝ) : ‖unitCellWave a - unitCellWave b‖ ≤ |a - b| := by
  let La := (rotationUnitary 1 a).toLinearIsometry.toContinuousLinearMap
  let Lb := (rotationUnitary 1 b).toLinearIsometry.toContinuousLinearMap
  change ‖La constantWave - Lb constantWave‖ ≤ _
  rw [← sub_apply]
  have h₁ := ContinuousLinearMap.le_opNorm (La - Lb) constantWave
  rw [constantWave_norm, mul_one] at h₁
  have h₂ := unit_modulation_lipschitz.dist_le_mul a b
  exact h₁.trans (by simpa only [dist_eq_norm, NNReal.coe_one, one_mul, Real.norm_eq_abs] using h₂)

def unitCellProjection (t : ℝ) : TraceClass (Cell 1) :=
  rankOneTrace (unitCellWave t) (unitCellWave t)

theorem unitCellProjection_norm (t : ℝ) : ‖unitCellProjection t‖ = 1 := by
  rw [unitCellProjection, rankOneTrace_norm, unitCellWave_norm, one_mul]

theorem unitCellProjection_lipschitz : LipschitzWith 2 unitCellProjection := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simp only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_ofNat]
  let u := unitCellWave a
  let v := unitCellWave b
  change ‖rankOneTrace u u - rankOneTrace v v‖ ≤ _
  have h : rankOneTrace u u - rankOneTrace v v =
      rankOneTrace (u - v) u + rankOneTrace v (u - v) := by
    apply Subtype.ext
    ext1 w
    change rankOne ℂ u u w - rankOne ℂ v v w = rankOne ℂ (u - v) u w + rankOne ℂ v (u - v) w
    simp only [rankOne_apply, inner_sub_left, sub_smul, smul_sub]
    abel
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [rankOneTrace_norm, rankOneTrace_norm, unitCellWave_norm a, unitCellWave_norm b,
    mul_one, one_mul, ← two_mul]
  exact mul_le_mul_of_nonneg_left (wave_dist_le a b) (by norm_num)

end
end D5.S3.Quantum.Analysis.Hankel.CauchyCell
