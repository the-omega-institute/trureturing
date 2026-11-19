import D5.S3.Quantum.Semigroups.WuRankOneEndpointApplication
import D5.S3.Quantum.Schatten.WuKernelSchattenDeficit

/-! The actual signed endpoint map in ordinary Schatten coordinates. -/

noncomputable section

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf

namespace WuRankOneEndpointFloor

def scale₁ : ℝ := (2 : ℝ) ^ (1 / 6 : ℝ)

def T₁ : MatrixMap Mode Mode ℂ := (scale₁ : ℂ) • A₁

theorem scale₁_nonneg : 0 ≤ scale₁ := by unfold scale₁; positivity

theorem T₁_apply (X : TwoMode) : T₁ X = scale₁ • A₁ X := by
  ext i j
  simp [T₁, Complex.real_smul]

theorem T₁_floor (v : Mode → ℂ) (hv : star v ⬝ᵥ v = 1) :
    (scale₁ * floor₁) • (1 : TwoMode) ≤ T₁ (vecMulVec v (star v)) := by
  have h := (Matrix.le_iff.mp (rank_one_floor v hv)).smul scale₁_nonneg
  rw [smul_sub, smul_smul] at h
  exact Matrix.le_iff.mpr (by simpa only [T₁_apply] using h)

private theorem T₁_vecMulVec_posSemidef (v : Mode → ℂ) :
    (T₁ (vecMulVec v (star v))).PosSemidef := by
  by_cases hv : v = 0
  · rw [hv, Matrix.zero_vecMulVec, map_zero]
    exact Matrix.PosSemidef.zero
  · let u : EuclideanSpace ℂ Mode := WithLp.toLp 2 v
    have hu : u ≠ 0 := by
      intro h
      exact hv (congrArg WithLp.ofLp h)
    let r := ‖u‖
    have hr : 0 < r := norm_pos_iff.mpr hu
    let w : EuclideanSpace ℂ Mode := (r⁻¹ : ℝ) • u
    have hw : ‖w‖ = 1 := by
      rw [show w = r⁻¹ • u from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hr.le)]
      exact inv_mul_cancel₀ hr.ne'
    let z : Mode → ℂ := WithLp.ofLp w
    have hz : star z ⬝ᵥ z = 1 := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
        inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) hw
    have hEq : v = (r : ℂ) • z := by
      ext i
      change v i = (r : ℂ) * (r⁻¹ : ℝ) • v i
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne']
      simp
    have hProj : vecMulVec v (star v) = (r ^ 2 : ℝ) • vecMulVec z (star z) := by
      conv_lhs => rw [hEq]
      ext i j
      simp [vecMulVec_apply, Complex.real_smul, pow_two]
      ring
    have hzero : 0 ≤ (scale₁ * floor₁) • (1 : TwoMode) :=
      (Matrix.PosSemidef.one.smul (mul_nonneg scale₁_nonneg floor_nonneg)).nonneg
    have hP := hzero.trans (T₁_floor z hz)
    rw [hProj, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul,
      ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact hP.posSemidef.smul (sq_nonneg r)

/-- Positivity follows by summing the transported rank-one floors. -/
theorem T₁_positive : T₁.IsPositive := by
  intro X hX
  obtain ⟨k, v, h⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  rw [h, map_sum]
  exact Matrix.posSemidef_sum _ fun i _ => T₁_vecMulVec_posSemidef (v i)

/-- Application to the scaled operator, conditional on the independent positive-cone bound. -/
theorem T₁_kernel_deficit {K₀ : ℝ}
    (hbound : ∀ X : TwoMode, X.PosSemidef →
      schattenNorm (T₁ X) 4 ≤ K₀ * schattenNorm X 3)
    (X : TwoMode) (hX : X.PosSemidef)
    (v : Mode → ℂ) (hv : star v ⬝ᵥ v = 1) (hker : X *ᵥ v = 0) :
    schattenNorm (T₁ X) 4 ^ (3 / 2 : ℝ) ≤
      (K₀ ^ (3 / 2 : ℝ) - (scale₁ * floor₁) ^ (3 / 2 : ℝ)) *
        schattenNorm X 3 ^ (3 / 2 : ℝ) :=
  KernelSchattenDeficit.kernel_schatten_deficit T₁ T₁_positive
    (mul_nonneg scale₁_nonneg floor_nonneg) hbound X hX v hv hker (T₁_floor v hv)

/-- The sharp contraction constant remains an explicit endpoint supplier. -/
theorem T₁_endpoint_deficit
    (endpoint : ∀ X : TwoMode, X.PosSemidef →
      schattenNorm (T₁ X) 4 ≤ schattenNorm X 3)
    (X : TwoMode) (hX : X.PosSemidef)
    (v : Mode → ℂ) (hv : star v ⬝ᵥ v = 1) (hker : X *ᵥ v = 0) :
    schattenNorm (T₁ X) 4 ^ (3 / 2 : ℝ) ≤
      (1 - (scale₁ * floor₁) ^ (3 / 2 : ℝ)) * schattenNorm X 3 ^ (3 / 2 : ℝ) := by
  simpa only [one_mul, Real.one_rpow] using
    T₁_kernel_deficit (K₀ := 1) (by simpa only [one_mul] using endpoint) X hX v hv hker

#print axioms T₁_floor
#print axioms T₁_positive
#print axioms T₁_kernel_deficit
#print axioms T₁_endpoint_deficit

end WuRankOneEndpointFloor
