/- GID: D5/S3/Geometry/Lorentz/QuaternionBlochMixedRadiusAttainedLimit
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/QuaternionBlochMixedRadiusAttainedLimit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Mixed-radius secant maxima tend to a common sphere and ball derivative maximum. -/

import D5.S3.Geometry.Lorentz.QuaternionBlochMixedRadius
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.LeftRightNhds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section

namespace D5.S3.Geometry.Lorentz.QuaternionBlochMixedRadiusAttainedLimit

section

open scoped InnerProductSpace
open D5.S3.Geometry.Lorentz.QuaternionBlochCenter (BlochVec)
open D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral.Aligned


namespace MixedJacobian

private def linearNumerator (e : BlochVec) (h : ℝ) : BlochVec →L[ℝ] BlochVec :=
  h • ContinuousLinearMap.id ℝ BlochVec + (1 - h) • (innerSL ℝ e).smulRight e

private def linearDenominator (e : BlochVec) (k : ℝ) : BlochVec →L[ℝ] ℝ :=
  k • innerSL ℝ e

private theorem denominator_eq (e x : BlochVec) (k : ℝ) :
    1 + linearDenominator e k x = axialDen e k x := by
  simp only [linearDenominator, axialDen, smul_apply, innerSL_apply_apply, smul_eq_mul]

private theorem map_eq (e x : BlochVec) (k h : ℝ) :
    alignedMap e k h x =
      (axialDen e k x)⁻¹ • (linearNumerator e h x + k • e) := by
  unfold alignedMap
  apply congrArg ((axialDen e k x)⁻¹ • ·)
  simp only [linearNumerator, add_apply,
    smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul, add_smul]
  abel

def jacobian (e : BlochVec) (k h : ℝ) (x : BlochVec) : BlochVec →L[ℝ] BlochVec :=
  (axialDen e k x)⁻¹ • linearNumerator e h +
    ((-((axialDen e k x)^2)⁻¹) • linearDenominator e k).smulRight
      (linearNumerator e h x + k • e)

private theorem hasFDerivAt_alignedMap (e x : BlochVec) (k h : ℝ) (hd : axialDen e k x ≠ 0) :
    HasFDerivAt (alignedMap e k h) (jacobian e k h x) x := by
  have hden : HasFDerivAt (axialDen e k) (linearDenominator e k) x := by
    rw [show axialDen e k = fun y => 1 + linearDenominator e k y from
      funext fun y => (denominator_eq e y k).symm]
    exact ((linearDenominator e k).hasFDerivAt (x := x)).const_add 1
  have hinv := (hasDerivAt_inv hd).comp_hasFDerivAt x hden
  rw [show alignedMap e k h =
      fun y => (axialDen e k y)⁻¹ • (linearNumerator e h y + k • e) from
    funext fun y => map_eq e y k h]
  have hprod := hinv.smul ((linearNumerator e h).hasFDerivAt (x := x) |>.add_const (k • e))
  change HasFDerivAt
    (fun y => (axialDen e k y)⁻¹ • (linearNumerator e h y + k • e))
    (jacobian e k h x) x at hprod
  exact hprod

end MixedJacobian

end

section

open scoped InnerProductSpace Topology
open Filter NormedSpace


private theorem exists_inward_unit_gain
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : E →L[ℝ] F) {x : E} (hx : x ≠ 0) {r : ℝ} (hr : r < ‖J‖) :
    ∃ w : E, ‖w‖ = 1 ∧ ⟪x, w⟫_ℝ < 0 ∧ r < ‖J w‖ := by
  obtain ⟨v, hv, hgain⟩ : ∃ v : E, ‖v‖ = 1 ∧ r < ‖J v‖ := by
    by_cases hr₀ : 0 ≤ r
    · by_contra! hn
      exact hr.not_ge (J.opNorm_le_of_unit_norm hr₀ hn)
    · exact ⟨normalize x, norm_normalize hx, (lt_of_not_ge hr₀).trans_le (norm_nonneg _)⟩
  rcases lt_trichotomy ⟪x, v⟫_ℝ 0 with hin | htan | hout
  · exact ⟨v, hv, hin, hgain⟩
  · let p : ℝ → E := fun t => v - t • x
    have hp : Continuous p := by
      unfold p
      fun_prop
    have hp₀ : p 0 = v := by simp [p]
    have hL : Continuous (fun t => r * ‖p t‖) := continuous_const.mul hp.norm
    have hR : Continuous (fun t => ‖J (p t)‖) := (J.continuous.comp hp).norm
    have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), r * ‖p t‖ < ‖J (p t)‖ :=
      hL.continuousAt.eventually_lt hR.continuousAt (by simpa only [hp₀, hv, mul_one] using hgain)
    have hev' : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), r * ‖p t‖ < ‖J (p t)‖ :=
      hev.filter_mono nhdsWithin_le_nhds
    obtain ⟨t, htGain, ht⟩ := (hev'.and eventually_mem_nhdsWithin).exists
    have htp : 0 < t := ht
    have hinner : ⟪x, p t⟫_ℝ < 0 := by
      rw [show p t = v - t • x by rfl, inner_sub_right, real_inner_smul_right,
        htan, zero_sub, neg_lt_zero, real_inner_self_eq_norm_sq]
      exact mul_pos htp (sq_pos_of_pos (norm_pos_iff.mpr hx))
    have hpne : p t ≠ 0 := by
      intro hpzero
      simp [hpzero] at hinner
    refine ⟨normalize (p t), norm_normalize hpne, ?_, ?_⟩
    · rw [NormedSpace.normalize, real_inner_smul_right]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hpne)) hinner
    · rw [NormedSpace.normalize, map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hpne)), ← div_eq_inv_mul]
      exact (lt_div_iff₀ (norm_pos_iff.mpr hpne)).2 htGain
  · exact ⟨-v, by simpa using hv, by simpa using neg_neg_of_pos hout, by simpa using hgain⟩

end

section

open scoped InnerProductSpace Topology Matrix.Norms.L2Operator
open Set
open D5.S3.Geometry.Lorentz.QuaternionBlochCenter (BlochVec)
open D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral.Aligned
open D5.S3.Geometry.Lorentz.QuaternionBlochMixedRadius


private theorem probe_inward_ray {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v : E) (hv : ‖v‖ = 1) (hin : ⟪x, v⟫_ℝ < 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, r < ‖x‖ ∧ ∀ b ∈ Ioo r ‖x‖,
      ∃ t ∈ Ioo (0 : ℝ) δ, ‖x + t • v‖ = b := by
  let s := min (δ / 2) (-⟪x, v⟫_ℝ)
  have hs : 0 < s := lt_min (by linarith) (neg_pos.mpr hin)
  have hsδ : s < δ := (min_le_left _ _).trans_lt (by linarith)
  have hsi : s ≤ -⟪x, v⟫_ℝ := min_le_right _ _
  have hr : ‖x + s • v‖ < ‖x‖ := by
    have hneg := mul_neg_of_pos_of_neg hs (show s + 2 * ⟪x, v⟫_ℝ < 0 by linarith)
    have hsq : ‖x + s • v‖ ^ 2 < ‖x‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hv, mul_one,
        Real.norm_eq_abs, abs_of_pos hs]
      nlinarith only [hneg]
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  refine ⟨‖x + s • v‖, hr, ?_⟩
  intro b hb
  have hc : Continuous (fun t : ℝ => ‖x + t • v‖) := by fun_prop
  have hb' : b ∈ Icc ‖x + s • v‖ ‖x + (0 : ℝ) • v‖ := by
    simpa only [zero_smul, add_zero] using ⟨hb.1.le, hb.2.le⟩
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc' hs.le hc.continuousOn hb'
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne ht.1 ?_
    intro htzero
    subst t
    simp only [zero_smul, add_zero] at heq
    exact (ne_of_lt hb.2) heq.symm
  exact ⟨t, ⟨ht0, ht.2.trans_lt hsδ⟩, heq⟩

end

section

open scoped InnerProductSpace Topology Matrix
open Filter Set MixedJacobian
open D5.S3.Geometry.Lorentz.QuaternionBlochCenter (BlochVec)
open D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral.Aligned
open D5.S3.Geometry.Lorentz.QuaternionBlochMixedRadius
open D5.S3.Geometry.Hyperbolic.BlochBallKleinModel (blochFilter)


namespace MixedRadiusAudit

private theorem denominator_pos_on_ball (e x : BlochVec) (he : ‖e‖ = 1)
    {k A : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) (hx : ‖x‖ ≤ A) (hA : A ≤ 1) :
    0 < axialDen e k x := by
  have h := abs_real_inner_le_norm e x
  rw [he, one_mul] at h
  have hlow := (abs_le.mp h).1
  unfold axialDen
  linarith [mul_le_mul_of_nonneg_left hlow hk,
    mul_le_mul_of_nonneg_left (hx.trans hA) hk]

def mixedMaximum (f : BlochVec → BlochVec) (A B : ℝ) : ℝ :=
  sSup {L : ℝ | ∃ x y : BlochVec, ‖x‖ = A ∧ ‖y‖ = B ∧ L = ‖f x - f y‖ / ‖x - y‖}

private theorem aligned_mixed_tendsto_of_sphere_witness
    (e j : BlochVec) (he : ‖e‖ = 1) (hj : ‖j‖ = 1) (hej : ⟪e, j⟫_ℝ = 0)
    (a b A : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (hA₀ : 0 < A) (hA₁ : A ≤ 1)
    (xA : BlochVec) (hxA : ‖xA‖ = A)
    (hball : ∀ x : BlochVec, ‖x‖ ≤ A →
      ‖jacobian e (axial (gain a b)) (transverse (gain a b)) x‖ ≤
      ‖jacobian e (axial (gain a b)) (transverse (gain a b)) xA‖) :
    Tendsto (mixedMaximum (blochFilter (ordered e a b)) A) (𝓝[Ico 0 A] A)
      (𝓝 ‖jacobian e (axial (gain a b)) (transverse (gain a b)) xA‖) := by
  let k := axial (gain a b)
  let h := transverse (gain a b)
  let f := blochFilter (ordered e a b)
  let F := alignedMap e k h
  let J := jacobian e k h
  obtain ⟨_, _, _, hk, hk1, _, _⟩ := aligned_parameters a b ha₀ ha₁ hb₀ hb₁
  have hderiv (x : BlochVec) (hx : ‖x‖ ≤ A) : HasFDerivAt F (J x) x :=
    hasFDerivAt_alignedMap e x k h (denominator_pos_on_ball e x he hk hk1 hx hA₁).ne'
  have hagree (x : BlochVec) (hx : ‖x‖ ≤ A) : f x = F x :=
    (aligned_normalized e he a b ha₀ ha₁ hb₀ hb₁ x (hx.trans hA₁)).2
  have hgreat (B : ℝ) (hB : B ∈ Ico 0 A) :
      IsGreatest {L : ℝ | ∃ x y : BlochVec, ‖x‖ = A ∧ ‖y‖ = B ∧ L = ‖f x - f y‖ / ‖x - y‖}
        (mixedMaximum f A B) := by
    obtain ⟨p, hp, q, hq, _, hmax⟩ :=
      aligned_mixed_radius_secant e j he hj hej a b A B ha₀ ha₁ hb₀ hb₁ hB.1 hB.2 hA₁
    rw [mixedMaximum, hmax.csSup_eq]
    exact hmax
  change Tendsto (mixedMaximum f A) (𝓝[Ico 0 A] A) (𝓝 ‖J xA‖)
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have hxA_ne : xA ≠ 0 := by
      intro hx
      rw [hx, norm_zero] at hxA
      exact hA₀.ne' hxA.symm
    obtain ⟨v, hv, hin, hgain⟩ := exists_inward_unit_gain (J xA) hxA_ne hr
    let ray : ℝ → BlochVec := fun t => xA + t • v
    have hray : HasDerivAt ray v 0 := by
      simpa [ray] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add xA
    have hcomp : HasDerivAt (F ∘ ray) (J xA v) 0 := by
      have hd : HasFDerivAt F (J xA) (ray 0) := by
        simpa [ray] using hderiv xA hxA.le
      exact hd.comp_hasDerivAt 0 hray
    have hlimit := hcomp.tendsto_slope_zero_right.norm
    have hlocal := hlimit.eventually (lt_mem_nhds hgain)
    obtain ⟨δ, hδ, hgood⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hlocal
    obtain ⟨r₀, hr₀, hhit⟩ := probe_inward_ray xA v hv hin hδ
    rw [hxA] at hr₀ hhit
    filter_upwards [eventually_mem_nhdsWithin, (nhdsWithin_le_nhds (s := Ico 0 A))
      (lt_mem_nhds hr₀)] with B hB hBr
    obtain ⟨t, ht, hyt⟩ := hhit B ⟨hBr, hB.2⟩
    have hgain_t := hgood ht
    change r < ‖t⁻¹ • (F (ray (0 + t)) - F (ray 0))‖ at hgain_t
    have hchord : ‖ray t - xA‖ = t := by
      simp [ray, norm_smul, hv, Real.norm_eq_abs, abs_of_pos ht.1]
    have hbound := (hgreat B hB).2
      ⟨xA, ray t, hxA, hyt, rfl⟩
    apply lt_of_lt_of_le _ hbound
    rw [hagree xA hxA.le, hagree (ray t) (hyt.trans_le hB.2.le),
      norm_sub_rev, norm_sub_rev xA (ray t), hchord]
    simpa [ray, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht.1, abs_of_pos (inv_pos.mpr ht.1), div_eq_inv_mul] using hgain_t
  · intro r hr
    filter_upwards [eventually_mem_nhdsWithin] with B hB
    obtain ⟨x, y, hx, hy, hvalue⟩ := (hgreat B hB).1
    rw [hvalue]
    have hxmem : x ∈ Metric.closedBall (0 : BlochVec) A := by
      simpa [Metric.mem_closedBall] using hx.le
    have hymem : y ∈ Metric.closedBall (0 : BlochVec) A := by
      simpa [Metric.mem_closedBall] using hy.trans_le hB.2.le
    have hle := (convex_closedBall (0 : BlochVec) A).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hderiv z (by simpa [Metric.mem_closedBall] using hz)).hasFDerivWithinAt)
      (fun z hz => hball z (by simpa [Metric.mem_closedBall] using hz)) hymem hxmem
    have hne : x - y ≠ 0 := by
      intro heq
      have hxy := sub_eq_zero.mp heq
      exact hB.2.ne (hy.symm.trans ((congrArg norm hxy).symm.trans hx))
    rw [hagree x hx.le, hagree y (hy.trans_le hB.2.le)]
    exact ((div_le_iff₀ (norm_pos_iff.mpr hne)).2 hle).trans_lt hr

end MixedRadiusAudit

end

section

open scoped InnerProductSpace Topology
open Set MixedJacobian ContinuousLinearMap
open D5.S3.Geometry.Lorentz.QuaternionBlochCenter (BlochVec)
open D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral.Aligned


namespace MixedRadiusAudit

open MixedJacobian (linearNumerator linearDenominator)

private theorem continuousAt_jacobian (e x : BlochVec) (k h : ℝ) (hd : axialDen e k x ≠ 0) :
    ContinuousAt (jacobian e k h) x := by
  have hc : Continuous (axialDen e k) := by
    unfold axialDen
    fun_prop
  unfold jacobian
  apply ContinuousAt.add
  · exact (hc.continuousAt.inv₀ hd).smul continuousAt_const
  · change ContinuousAt
      (fun y => smulRightL ℝ BlochVec BlochVec
        ((-((axialDen e k y)^2)⁻¹) • linearDenominator e k)
        (linearNumerator e h y + k • e)) x
    have hc' := ((hc.continuousAt.pow 2).inv₀ (pow_ne_zero 2 hd)).neg
    apply ContinuousAt.clm_apply
    · exact (smulRightL ℝ BlochVec BlochVec).continuous.continuousAt.comp
        (hc'.smul continuousAt_const)
    · exact ContinuousAt.add (by fun_prop) continuousAt_const

private theorem jacobian_convex_on_slice (e x y : BlochVec) (k h α β : ℝ)
    (hden : axialDen e k x = axialDen e k y)
    (hsum : α + β = 1) :
    jacobian e k h (α • x + β • y) = α • jacobian e k h x + β • jacobian e k h y := by
  have heq : k * ⟪e, x⟫_ℝ = k * ⟪e, y⟫_ℝ := by
    unfold axialDen at hden
    linarith
  have hden' : axialDen e k (α • x + β • y) = axialDen e k x := by
    simp only [axialDen, inner_add_right, real_inner_smul_right]
    rw [show k * (α * ⟪e, x⟫_ℝ + β * ⟪e, y⟫_ℝ) =
          α * (k * ⟪e, x⟫_ℝ) + β * (k * ⟪e, y⟫_ℝ) by ring,
      ← heq, ← add_mul, hsum, one_mul]
  unfold jacobian
  rw [hden', ← hden]
  let C := (axialDen e k x)⁻¹ • linearNumerator e h
  let T := smulRightL ℝ BlochVec BlochVec
    ((-((axialDen e k x)^2)⁻¹) • linearDenominator e k)
  let Q := linearNumerator e h
  let K := k • e
  change C + T (Q (α • x + β • y) + K) =
    α • (C + T (Q x + K)) + β • (C + T (Q y + K))
  have hK : α • K + β • K = K := by rw [← add_smul, hsum, one_smul]
  have hC : α • C + β • C = C := by
    ext1 v
    simp only [add_apply, smul_apply]
    rw [← add_smul, hsum, one_smul]
  have hN : Q (α • x + β • y) + K = α • (Q x + K) + β • (Q y + K) := by
    simp only [map_add, map_smul, smul_add]
    rw [add_add_add_comm, hK]
  rw [hN, map_add, map_smul, map_smul]
  simp only [smul_add]
  rw [add_add_add_comm, hC]

private theorem transverse_sphere_endpoints (e j x : BlochVec)
    (hj : ‖j‖ = 1) (hej : ⟪e, j⟫_ℝ = 0) {A : ℝ} (hx : ‖x‖ < A) :
    ∃ p q : BlochVec, ∃ α β : ℝ,
      ‖p‖ = A ∧ ‖q‖ = A ∧ ⟪e, p⟫_ℝ = ⟪e, q⟫_ℝ ∧
      0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧ x = α • p + β • q := by
  have hA : 0 ≤ A := (norm_nonneg _).trans hx.le
  let z := ⟪x, j⟫_ℝ
  let r := Real.sqrt (z^2 + (A^2 - ‖x‖^2))
  have hgap : ‖x‖^2 < A^2 := (sq_lt_sq₀ (norm_nonneg _) hA).2 hx
  have hrsq : r^2 = z^2 + (A^2 - ‖x‖^2) := Real.sq_sqrt (by positivity)
  have hr : |z| < r := by
    apply (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
    rw [sq_abs, hrsq]
    linarith
  have hp : 0 < r - z := sub_pos.mpr ((le_abs_self _).trans_lt hr)
  have hq : 0 < r + z := by linarith [neg_le_abs z]
  let p := x + (r-z) • j
  let q := x - (r+z) • j
  have hpn : ‖p‖ = A := by
    apply (sq_eq_sq₀ (norm_nonneg _) hA).1
    rw [show p = x + (r-z) • j by rfl, norm_add_sq_real, real_inner_smul_right,
      norm_smul, hj, mul_one, Real.norm_of_nonneg hp.le]
    change ‖x‖^2 + 2 * ((r-z)*z) + (r-z)^2 = A^2
    nlinarith only [hrsq]
  have hqn : ‖q‖ = A := by
    apply (sq_eq_sq₀ (norm_nonneg _) hA).1
    rw [show q = x - (r+z) • j by rfl, norm_sub_sq_real, real_inner_smul_right,
      norm_smul, hj, mul_one, Real.norm_of_nonneg hq.le]
    change ‖x‖^2 - 2 * ((r+z)*z) + (r+z)^2 = A^2
    nlinarith only [hrsq]
  have hd : 0 < (r+z) + (r-z) := add_pos hq hp
  let α := (r+z) / ((r+z)+(r-z))
  let β := (r-z) / ((r+z)+(r-z))
  have hsum : α + β = 1 := by
    dsimp only [α, β]
    rw [← add_div, div_self hd.ne']
  have hcancel : α*(r-z) = β*(r+z) := by
    dsimp only [α, β]
    ring
  refine ⟨p, q, α, β, hpn, hqn, ?_, (div_pos hq hd).le, (div_pos hp hd).le, hsum, ?_⟩
  · simp [p, q, inner_add_right, inner_sub_right, real_inner_smul_right, hej]
  · simp only [p, q, smul_add, smul_sub, smul_smul]
    rw [hcancel]
    calc
      x = (α + β) • x := by rw [hsum, one_smul]
      _ = _ := by rw [add_smul]; abel

private theorem jacobian_attains_common_maximum
    (e j : BlochVec) (he : ‖e‖ = 1) (hj : ‖j‖ = 1) (hej : ⟪e, j⟫_ℝ = 0)
    (k h A : ℝ) (hA : 0 ≤ A)
    (hden : ∀ x : BlochVec, ‖x‖ ≤ A → axialDen e k x ≠ 0) :
    ∃ xA : BlochVec, ‖xA‖ = A ∧ ∀ x : BlochVec, ‖x‖ ≤ A →
      ‖jacobian e k h x‖ ≤ ‖jacobian e k h xA‖ := by
  let S := Metric.sphere (0 : BlochVec) A
  have hn : S.Nonempty := ⟨A • e, by simp [S, norm_smul,
    Real.norm_of_nonneg hA, he]⟩
  have hc : ContinuousOn (fun x => ‖jacobian e k h x‖) S := by
    intro x hx
    have hxA : ‖x‖ = A := by simpa [S, Metric.mem_sphere] using hx
    exact (continuousAt_jacobian e x k h (hden x hxA.le)).norm.continuousWithinAt
  obtain ⟨xA, hxA, hmax⟩ := (isCompact_sphere (0 : BlochVec) A).exists_isMaxOn hn hc
  refine ⟨xA, by simpa [S, Metric.mem_sphere] using hxA, fun x hx => ?_⟩
  rcases hx.eq_or_lt with hxs | hxi
  · exact hmax (by simpa [S, Metric.mem_sphere] using hxs)
  obtain ⟨p, q, α, β, hp, hq, heq, hα, hβ, hsum, hx⟩ :=
    transverse_sphere_endpoints e j x hj hej hxi
  have hmp := hmax (show p ∈ S by simpa [S, Metric.mem_sphere] using hp)
  have hmq := hmax (show q ∈ S by simpa [S, Metric.mem_sphere] using hq)
  change ‖jacobian e k h p‖ ≤ ‖jacobian e k h xA‖ at hmp
  change ‖jacobian e k h q‖ ≤ ‖jacobian e k h xA‖ at hmq
  rw [hx, jacobian_convex_on_slice e p q k h α β (by simp [axialDen, heq]) hsum]
  calc
    _ ≤ ‖α • jacobian e k h p‖ + ‖β • jacobian e k h q‖ := norm_add_le _ _
    _ ≤ ‖jacobian e k h xA‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ,
        ← one_mul ‖jacobian e k h xA‖, ← hsum, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hmp hα) (mul_le_mul_of_nonneg_left hmq hβ)


end MixedRadiusAudit

end

section

open scoped InnerProductSpace Topology
open Filter Set MixedJacobian
open D5.S3.Geometry.Lorentz.QuaternionBlochCenter (BlochVec)
open D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral.Aligned
open D5.S3.Geometry.Hyperbolic.BlochBallKleinModel (blochFilter)


namespace MixedRadiusAudit

private theorem attained_left_limit_aux
    (e j : BlochVec) (he : ‖e‖ = 1) (hj : ‖j‖ = 1) (hej : ⟪e, j⟫_ℝ = 0)
    (a b A : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (hA₀ : 0 < A) (hA₁ : A ≤ 1) :
    let J := jacobian e (axial (gain a b)) (transverse (gain a b))
    let M := mixedMaximum (blochFilter (ordered e a b)) A
    ∃ L : ℝ,
      IsGreatest ((fun x => ‖J x‖) '' Metric.sphere (0 : BlochVec) A) L ∧
      IsGreatest ((fun x => ‖J x‖) '' Metric.closedBall (0 : BlochVec) A) L ∧
      Tendsto M (𝓝[Ico 0 A] A) (𝓝 L) ∧ Tendsto M (𝓝[<] A) (𝓝 L) := by
  dsimp only
  let k := axial (gain a b)
  let h := transverse (gain a b)
  let J := jacobian e k h
  obtain ⟨_, _, _, hk, hk1, _, _⟩ := aligned_parameters a b ha₀ ha₁ hb₀ hb₁
  obtain ⟨xA, hxA, hmax⟩ := jacobian_attains_common_maximum e j he hj hej k h A hA₀.le
    (fun x hx => (denominator_pos_on_ball e x he hk hk1 hx hA₁).ne')
  have hlim := aligned_mixed_tendsto_of_sphere_witness e j he hj hej a b A
    ha₀ ha₁ hb₀ hb₁ hA₀ hA₁ xA hxA hmax
  refine ⟨‖J xA‖, ⟨⟨xA, ?_, rfl⟩, ?_⟩, ⟨⟨xA, ?_, rfl⟩, ?_⟩, hlim, ?_⟩
  · simpa using hxA
  · rintro _ ⟨x, hx, rfl⟩
    exact hmax x (by simpa using (Metric.mem_sphere.mp hx).le)
  · simpa using hxA.le
  · rintro _ ⟨x, hx, rfl⟩
    exact hmax x (by simpa using Metric.mem_closedBall.mp hx)
  · rwa [nhdsWithin_Ico_eq_nhdsLT hA₀] at hlim


end MixedRadiusAudit

end

open scoped InnerProductSpace Topology
open Filter Set MixedJacobian
open D5.S3.Geometry.Lorentz.QuaternionBlochCenter (BlochVec)
open D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral.Aligned
open D5.S3.Geometry.Hyperbolic.BlochBallKleinModel (blochFilter)


def withinDomain (A : ℝ) : Filter (Ico 0 A) :=
  comap Subtype.val (𝓝[Ico 0 A] A)

def leftDomain (A : ℝ) : Filter (Ico 0 A) :=
  comap Subtype.val (𝓝[<] A)

private theorem leftDomain_eq {A : ℝ} (hA : 0 < A) : leftDomain A = withinDomain A := by
  rw [leftDomain, withinDomain, nhdsWithin_Ico_eq_nhdsLT hA]

private theorem tendsto_restrict_iff (A L : ℝ) (m : ℝ → ℝ) :
    Tendsto (fun B : Ico 0 A => m B.val) (withinDomain A) (𝓝 L) ↔
      Tendsto m (𝓝[Ico 0 A] A) (𝓝 L) := by
  apply tendsto_comap'_iff
  rw [Subtype.range_coe]
  exact self_mem_nhdsWithin

open MixedRadiusAudit in
theorem aligned_mixed_radius_attained_left_limit
    (e j : BlochVec) (he : ‖e‖ = 1) (hj : ‖j‖ = 1) (hej : ⟪e, j⟫_ℝ = 0)
    (a b A : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (hA₀ : 0 < A) (hA₁ : A ≤ 1) :
    let J := jacobian e (axial (gain a b)) (transverse (gain a b))
    let M := fun B : Ico 0 A => mixedMaximum (blochFilter (ordered e a b)) A B.val
    ∃ L : ℝ,
      IsGreatest ((fun x => ‖J x‖) '' Metric.sphere (0 : BlochVec) A) L ∧
      IsGreatest ((fun x => ‖J x‖) '' Metric.closedBall (0 : BlochVec) A) L ∧
      Tendsto M (withinDomain A) (𝓝 L) ∧ Tendsto M (leftDomain A) (𝓝 L) := by
  obtain ⟨L, hSphere, hBall, hIco, _⟩ :=
    MixedRadiusAudit.attained_left_limit_aux e j he hj hej
      a b A ha₀ ha₁ hb₀ hb₁ hA₀ hA₁
  have hm := (tendsto_restrict_iff A L (mixedMaximum (blochFilter (ordered e a b)) A)).mpr hIco
  exact ⟨L, hSphere, hBall, hm, by rwa [leftDomain_eq hA₀]⟩

end D5.S3.Geometry.Lorentz.QuaternionBlochMixedRadiusAttainedLimit
