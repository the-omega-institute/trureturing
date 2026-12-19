/- GID: D5/S3/Geometry/Lorentz/QuaternionBlochOrderedAction
   generality: I
   mirror-B: D5/B/S3/Geometry/Lorentz/QuaternionBlochOrderedAction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ordered quaternion filters give a normalized Einstein action, an outgoing centre readout and a signed rotation half-angle. -/

import D5.S3.Geometry.Lorentz.QuaternionBlochEinstein
import D5.S3.Geometry.Lorentz.QuaternionBlochMobius
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

open scoped Matrix Quaternion InnerProductSpace
open D5.S3.Geometry.Lorentz.QuaternionBlochCenter (BlochVec xyz spinFilter)
open D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral
  (rotate denominator numerator outgoing_on_input outgoing_trace_gt_deficit_product_sq_div_sixteen)
open D5.S3.Geometry.Lorentz.QuaternionBlochEinstein (spinFilter_einstein)
open D5.S3.Geometry.Lorentz.QuaternionBlochMobius (pure mobius ordered_quotients)
open D5.S3.Geometry.Lorentz.QuaternionBoostFactor (ordered_polar_factor outgoing_half_velocity)
open D5.S3.Geometry.Hyperbolic.BlochBallKleinModel (blochFilter)
open D5.S3.Quantum.Information.ActualPureQubitCostInfimum
  (bloch blochMatrix blochMatrix_trace bloch_blochMatrix)
open private raw_filter pureInput xyz_smul pair_rotate_norm pair_conj_pure pair_pureInput_xyz
  fixed_xyz_norm qnorm_sq from D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral

set_option autoImplicit false

namespace D5.S3.Geometry.Lorentz.QuaternionBlochOrderedAction

noncomputable section

/-- Half-velocity to Klein velocity in the fixed Pauli coordinates. -/
def klein (w : ℍ[ℝ]) : BlochVec := (2 / (1 + Quaternion.normSq w) : ℝ) • xyz w

/-- Left Einstein addition with the nonnegative square-root branch. -/
def einstein (u x : BlochVec) : BlochVec :=
  let H := Real.sqrt (1 - ‖u‖ ^ 2)
  (1 + ⟪u, x⟫_ℝ)⁻¹ • (H • x + (1 + ⟪u, x⟫_ℝ / (1 + H)) • u)

private theorem rotate_add (c : ℍ[ℝ]) (x y : BlochVec) :
    rotate c (x + y) = rotate c x + rotate c y := by
  have hp : pureInput (x + y) = pureInput x + pureInput y := by
    ext <;> simp [pureInput, PiLp.add_apply]
  rw [rotate, hp, mul_add, add_mul]
  ext i
  fin_cases i <;> simp [xyz, rotate]

private theorem rotate_smul (c : ℍ[ℝ]) (r : ℝ) (x : BlochVec) :
    rotate c (r • x) = r • rotate c x := by
  have hp : pureInput (r • x) = r • pureInput x := by
    ext <;> simp [pureInput, PiLp.smul_apply]
  rw [rotate, hp, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, xyz_smul, ← rotate]

private theorem rotate_inner (c : ℍ[ℝ]) (hc : c ≠ 0) (x y : BlochVec) :
    ⟪rotate c x, rotate c y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have h := norm_add_sq_real (rotate c x) (rotate c y)
  rw [← rotate_add, pair_rotate_norm c hc, pair_rotate_norm c hc, pair_rotate_norm c hc] at h
  linarith only [h, norm_add_sq_real x y]

private theorem rotate_einstein (c : ℍ[ℝ]) (hc : c ≠ 0) (u x : BlochVec) :
    rotate c (einstein u x) = einstein (rotate c u) (rotate c x) := by
  simp only [einstein, rotate_smul, rotate_add, pair_rotate_norm c hc, rotate_inner c hc]

private theorem rotate_klein (c w : ℍ[ℝ]) (hw : w.re = 0) (hc : c ≠ 0) :
    rotate c (klein w) = klein (c * w * c⁻¹) := by
  have hn : Quaternion.normSq (c * w * c⁻¹) = Quaternion.normSq w := by
    simp only [qnorm_sq, norm_mul, norm_inv]
    rw [mul_right_comm, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]
  rw [klein, rotate_smul, rotate, pair_pureInput_xyz w hw, klein, hn]

/-- The matrix product has positive raw trace. Its normalized readout is the
rotated pre-boost, or equivalently the outgoing boost of the rotated input. -/
theorem ordered_normalized_einstein (w₁ w₂ : ℍ[ℝ]) (x : BlochVec)
    (h₁ : w₁.re = 0) (h₂ : w₂.re = 0)
    (hn₁ : Quaternion.normSq w₁ < 1) (hn₂ : Quaternion.normSq w₂ < 1)
    (hx : ‖x‖ ≤ 1) :
    let c := 1 - w₁ * w₂
    let s := w₁ + w₂
    let g := spinFilter w₁ * spinFilter w₂
    c⁻¹ * s = pure (mobius (xyz w₂) (xyz w₁)) ∧
    s * c⁻¹ = pure (mobius (xyz w₁) (xyz w₂)) ∧
    0 < (Matrix.trace (g * blochMatrix 1 x * gᴴ)).re ∧
    blochFilter g x = rotate c (einstein (klein (c⁻¹ * s)) x) ∧
    blochFilter g x = einstein (klein (s * c⁻¹)) (rotate c x) := by
  dsimp only
  obtain ⟨hc, hpre, hnpre, _⟩ := ordered_polar_factor w₁ w₂ h₁ h₂ hn₁ hn₂
  obtain ⟨_, hleft, hright⟩ := ordered_quotients w₁ w₂ h₁ h₂ hn₁ hn₂
  let c := 1 - w₁ * w₂
  let pre := c⁻¹ * (w₁ + w₂)
  let out := (w₁ + w₂) * c⁻¹
  let z := rotate c x
  have hout : c * pre * c⁻¹ = out := outgoing_half_velocity w₁ w₂ hc
  have hOutPure : out.re = 0 := hout ▸ pair_conj_pure c pre hc hpre
  have hOutStrict : Quaternion.normSq out < 1 := by
    rw [← hout, qnorm_sq, norm_mul, norm_mul, norm_inv, mul_right_comm,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul, ← qnorm_sq]
    exact hnpre
  have hz : ‖z‖ ≤ 1 := (pair_rotate_norm c hc x).trans_le hx
  obtain ⟨htracePos, hmargin⟩ :=
    outgoing_trace_gt_deficit_product_sq_div_sixteen w₁ w₂ x h₁ h₂ hn₁ hn₂ hx
  have htrace := htracePos.trans hmargin
  have hmatrix := outgoing_on_input w₁ w₂ x h₁ h₂ hc hx htrace
  obtain ⟨_, hsingle⟩ := spinFilter_einstein out z hOutPure hOutStrict hz
  change blochFilter (spinFilter out) z = einstein (klein out) z at hsingle
  have hrightAction : blochFilter (spinFilter w₁ * spinFilter w₂) x =
      einstein (klein out) z := by
    rw [← hsingle]
    rw [hmatrix]
    unfold blochFilter
    rw [raw_filter, blochMatrix_trace, Complex.ofReal_re, bloch_blochMatrix]
  refine ⟨hleft, hright, htrace, ?_, hrightAction⟩
  rw [rotate_einstein c hc, rotate_klein c pre hpre hc, hout]
  exact hrightAction

/-- The centre readout is the Klein velocity of the right Möbius quotient. -/
theorem ordered_einstein_center (w₁ w₂ : ℍ[ℝ])
    (h₁ : w₁.re = 0) (h₂ : w₂.re = 0)
    (hn₁ : Quaternion.normSq w₁ < 1) (hn₂ : Quaternion.normSq w₂ < 1) :
    blochFilter (spinFilter w₁ * spinFilter w₂) 0 =
      klein (pure (mobius (xyz w₁) (xyz w₂))) := by
  obtain ⟨_, hright, _, _, haction⟩ :=
    ordered_normalized_einstein w₁ w₂ 0 h₁ h₂ hn₁ hn₂ (by simp)
  rw [haction, hright]
  have hz (c : ℍ[ℝ]) : rotate c 0 = 0 := by
    rw [rotate, show pureInput (0 : BlochVec) = 0 by ext <;> simp [pureInput],
      mul_zero, zero_mul]
    ext i
    fin_cases i <;> simp [xyz]
  rw [hz]
  simp [einstein]

private theorem rotate_rescale (c : ℍ[ℝ]) (hc : c ≠ 0) (r : ℝ) (hr : r ≠ 0) :
    rotate (r • c) = rotate c := by
  have hi : (r • c)⁻¹ = r⁻¹ • c⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_inv_cancel₀ hr,
      one_smul, mul_inv_cancel₀ hc]
  funext x
  simp only [rotate, hi, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    inv_mul_cancel₀ hr, one_smul]

/-- The positive-real unit lift gives the principal half-angle. The vector tangent
uses the oriented cross product in the `(i,j,k)` Pauli coordinates. -/
theorem ordered_signed_half_angle (w₁ w₂ : ℍ[ℝ])
    (h₁ : w₁.re = 0) (h₂ : w₂.re = 0)
    (hn₁ : Quaternion.normSq w₁ < 1) (hn₂ : Quaternion.normSq w₂ < 1) :
    let c := 1 - w₁ * w₂
    let q := ‖c‖⁻¹ • c
    let α := Real.arctan (‖xyz c‖ / c.re)
    let axis := ‖xyz c‖⁻¹ • xyz c
    let cross : BlochVec := WithLp.toLp 2 (crossProduct (xyz w₁) (xyz w₂))
    ‖q‖ = 1 ∧ 0 < q.re ∧ rotate q = rotate c ∧
    0 ≤ α ∧ α < Real.pi / 2 ∧ (xyz c ≠ 0 → ‖axis‖ = 1) ∧
    q.re = Real.cos α ∧ xyz q = Real.sin α • axis ∧
    Real.tan α • axis = (q.re)⁻¹ • xyz q ∧
    (q.re)⁻¹ • xyz q = -(1 + ⟪xyz w₁, xyz w₂⟫_ℝ)⁻¹ • cross := by
  dsimp only
  let c := 1 - w₁ * w₂
  let q := ‖c‖⁻¹ • c
  let v := xyz c
  let cross : BlochVec := WithLp.toLp 2 (crossProduct (xyz w₁) (xyz w₂))
  have hre : c.re = 1 + ⟪xyz w₁, xyz w₂⟫_ℝ := by
    simp [c, xyz, PiLp.inner_apply, Fin.sum_univ_three, h₁, h₂]
    ring
  have hv : v = -cross := by
    ext i
    fin_cases i <;> simp [v, c, xyz, cross, cross_apply, h₁, h₂]
    ring
  have hw₁ : ‖xyz w₁‖ < 1 := by
    rw [fixed_xyz_norm w₁ h₁]
    exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp
      (by simpa only [qnorm_sq, one_pow] using hn₁)
  have hw₂ : ‖xyz w₂‖ < 1 := by
    rw [fixed_xyz_norm w₂ h₂]
    exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp
      (by simpa only [qnorm_sq, one_pow] using hn₂)
  have hprod : ‖xyz w₁‖ * ‖xyz w₂‖ < 1 := by
    simpa only [one_mul] using mul_lt_mul'' hw₁ hw₂ (norm_nonneg _) (norm_nonneg _)
  have hr : 0 < c.re := by
    rw [hre]
    linarith only [hprod, (abs_le.mp (abs_real_inner_le_norm (xyz w₁) (xyz w₂))).1]
  have hc : c ≠ 0 := by
    intro he
    simp [he] at hr
  have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hqre : q.re = ‖c‖⁻¹ * c.re := by simp [q]
  have hqxyz : xyz q = ‖c‖⁻¹ • v := xyz_smul _ _
  have hqnorm : ‖q‖ = 1 := by
    change ‖(‖c‖⁻¹ • c : ℍ[ℝ])‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hratio : (q.re)⁻¹ • xyz q = c.re⁻¹ • v := by
    rw [hqre, hqxyz, smul_smul]
    congr 1
    field_simp [hn.ne', hr.ne']
  have hsplit : ‖c‖ ^ 2 = c.re ^ 2 + ‖v‖ ^ 2 := by
    rw [← qnorm_sq, Quaternion.normSq_def', EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change c.re ^ 2 + c.imI ^ 2 + c.imJ ^ 2 + c.imK ^ 2 =
      c.re ^ 2 + (c.imI ^ 2 + c.imJ ^ 2 + c.imK ^ 2)
    ring
  have hsqrt : Real.sqrt (1 + (‖v‖ / c.re) ^ 2) = ‖c‖ / c.re := by
    rw [← Real.sqrt_sq (div_nonneg hn.le hr.le)]
    congr 1
    field_simp [hr.ne']
    linarith only [hsplit]
  refine ⟨hqnorm, hqre ▸ mul_pos (inv_pos.mpr hn) hr,
    rotate_rescale c hc _ (inv_ne_zero hn.ne'),
    Real.arctan_nonneg.mpr (div_nonneg (norm_nonneg v) hr.le), Real.arctan_lt_pi_div_two _,
    ?_, ?_, ?_, ?_, ?_⟩
  · change v ≠ 0 → ‖(‖v‖⁻¹ • v)‖ = 1
    intro hvne
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvne)]
  · rw [hqre, Real.cos_arctan, hsqrt]
    field_simp [hr.ne', hn.ne']
  · change xyz q = Real.sin (Real.arctan (‖v‖ / c.re)) • (‖v‖⁻¹ • v)
    rw [hqxyz, Real.sin_arctan, hsqrt, smul_smul]
    by_cases hzero : v = 0
    · simp [hzero]
    · congr 1
      field_simp [hr.ne', hn.ne', norm_ne_zero_iff.mpr hzero]
  · change Real.tan (Real.arctan (‖v‖ / c.re)) • (‖v‖⁻¹ • v) = q.re⁻¹ • xyz q
    rw [Real.tan_arctan, hratio, smul_smul]
    by_cases hzero : v = 0
    · simp [hzero]
    · congr 1
      field_simp [hr.ne', norm_ne_zero_iff.mpr hzero]
  · rw [hratio, hv, hre, smul_neg, neg_smul]


end

end D5.S3.Geometry.Lorentz.QuaternionBlochOrderedAction
