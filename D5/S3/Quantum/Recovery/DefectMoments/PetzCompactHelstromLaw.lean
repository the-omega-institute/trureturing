/- GID: D5/S3/Quantum/Recovery/DefectMoments/PetzCompactHelstromLaw
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/DefectMoments/PetzCompactHelstromLaw
   mirror-E: none(waiver:finite-matrix-proof)
   anchors: []
   utility: none
   digest: The compact Helstrom measure represents the interior entropy loss by its resolvent. -/

import D5.S3.Quantum.Recovery.DefectMoments.PetzHelstromInteriorTrajectory
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval

/-!
The compact Helstrom measure for finite positive trace-preserving maps.
The interior loss identity uses the affine change of variables established in
`PetzHelstromInteriorTrajectory`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Matrix MeasureTheory RHLinalg Set
open scoped CStarAlgebra ComplexOrder ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator
open D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral (forwardProfile continuous_forwardProfile hermPosPart_eq_cfc)
open D5.S3.Quantum.Recovery.DefectMoments.PetzHelstromInteriorTrajectory
  (relativeEntropyLoss_mixture_div_sq_eq_integral_helstromGap_of_support)
open D5.S3.Quantum.Recovery.DefectMoments.PetzPhysicalHelstromDensity
  (helstromGap helstromGap_nonneg helstromGap_eq_forwardProfile_sub map_pencil)

namespace D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

private theorem forwardProfile_eq_rtrace_posPart {R X : Matrix n n ℂ}
    (hR : R.IsHermitian) (hX : X.IsHermitian) (u : ℝ) :
    forwardProfile hR hX u = rtrace (R - u • X)⁺ := by
  rw [forwardProfile, hermPosPart_eq_cfc]

private theorem gap_eq_posPart_sub (T : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ)
    (hpos : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace)
    {R X : Matrix n n ℂ} (hR : R.PosSemidef) (hX : X.PosSemidef) (u : ℝ) :
    helstromGap T R X u = rtrace (R - u • X)⁺ - rtrace (T R - u • T X)⁺ := by
  rw [helstromGap_eq_forwardProfile_sub T htr hR.isHermitian hX.isHermitian
    (hpos R hR).isHermitian (hpos X hX).isHermitian]
  simp only [forwardProfile_eq_rtrace_posPart]

theorem continuous_helstromGap (T : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ)
    (hpos : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace)
    {R X : Matrix n n ℂ} (hR : R.PosSemidef) (hX : X.PosSemidef) :
    Continuous (helstromGap T R X) := by
  have heq := funext (helstromGap_eq_forwardProfile_sub T htr hR.isHermitian hX.isHermitian
    (hpos R hR).isHermitian (hpos X hX).isHermitian)
  rw [heq]
  exact (continuous_forwardProfile hR.isHermitian hX.isHermitian).sub
    (continuous_forwardProfile (hpos R hR).isHermitian (hpos X hX).isHermitian)

/-- Domination by `B • X` kills both positive parts at and above `B`. -/
theorem helstromGap_eq_zero_of_le (T : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ)
    (hpos : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace)
    {R X : Matrix n n ℂ} (hR : R.PosSemidef) (hX : X.PosSemidef)
    {B u : ℝ} (hDom : R ≤ B • X) (hu : B ≤ u) : helstromGap T R X u = 0 := by
  have hn := (Matrix.le_iff.mp hDom).add (hX.smul (sub_nonneg.mpr hu))
  have he : (B • X - R) + (u - B) • X = u • X - R := by
    rw [sub_smul]
    abel
  rw [he] at hn
  have hin : R - u • X ≤ 0 := by
    rw [← neg_nonneg, neg_sub]
    exact hn.nonneg
  have hout : T R - u • T X ≤ 0 := by
    rw [← map_pencil T R X u, ← neg_nonneg, ← T.map_neg, neg_sub]
    exact (hpos _ hn).nonneg
  have hsa := (hR.isHermitian.sub (hX.isHermitian.smul (IsSelfAdjoint.all u))).isSelfAdjoint
  have hTsa := ((hpos R hR).isHermitian.sub
    ((hpos X hX).isHermitian.smul (IsSelfAdjoint.all u))).isSelfAdjoint
  rw [gap_eq_posPart_sub T hpos htr hR hX,
    (CFC.posPart_eq_zero_iff _ hsa).2 hin, (CFC.posPart_eq_zero_iff _ hTsa).2 hout]
  simp [rtrace]

/-- Project the rescaled threshold onto the closed unit interval. -/
def normalizedThreshold (B u : ℝ) : unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (u / B)

theorem continuous_normalizedThreshold (B : ℝ) : Continuous (normalizedThreshold B) :=
  continuous_projIcc.comp (continuous_id.div_const B)

private theorem coe_normalizedThreshold_of_mem {B u : ℝ} (hB : 0 < B)
    (hu : u ∈ Icc (0 : ℝ) B) : (normalizedThreshold B u : ℝ) = u / B := by
  have hmem : u / B ∈ unitInterval := unitInterval.div_mem hu.1 hB.le hu.2
  exact congrArg (fun x : unitInterval => (x : ℝ)) (Set.projIcc_of_mem zero_le_one hmem)

/-- Push forward the truncated Lebesgue density by the normalized threshold map. -/
def compactHelstromMeasure (T : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ)
    (R X : Matrix n n ℂ) (B : ℝ) : Measure unitInterval :=
  Measure.map (normalizedThreshold B)
    ((volume.restrict (Icc (0 : ℝ) B)).withDensity (fun u => ENNReal.ofReal (helstromGap T R X u)))

theorem isFiniteMeasure_compactHelstromMeasure (T : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ)
    (hpos : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace)
    {R X : Matrix n n ℂ} (hR : R.PosSemidef) (hX : X.PosSemidef) (B : ℝ) :
    IsFiniteMeasure (compactHelstromMeasure T R X B) := by
  have hg : IntegrableOn (helstromGap T R X) (Icc (0 : ℝ) B) :=
    (continuous_helstromGap T hpos htr hR hX).integrableOn_Icc
  have : IsFiniteMeasure ((volume.restrict (Icc (0 : ℝ) B)).withDensity
      (fun u => ENNReal.ofReal (helstromGap T R X u))) :=
    isFiniteMeasure_withDensity_ofReal hg.hasFiniteIntegral
  unfold compactHelstromMeasure
  infer_instance

/-- Integrating a continuous test against the pushforward uses the physical gap as its weight. -/
theorem integral_compactHelstromMeasure (T : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ)
    (hpos : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace)
    {R X : Matrix n n ℂ} (hR : R.PosSemidef) (hX : X.PosSemidef) (B : ℝ)
    (f : unitInterval → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂compactHelstromMeasure T R X B) =
      ∫ u in Icc (0 : ℝ) B, helstromGap T R X u * f (normalizedThreshold B u) := by
  have hg : Measurable (fun u => ENNReal.ofReal (helstromGap T R X u)) :=
    (continuous_helstromGap T hpos htr hR hX).measurable.ennreal_ofReal
  rw [compactHelstromMeasure,
    integral_map_of_stronglyMeasurable (continuous_normalizedThreshold B).measurable
      hf.stronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hg
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  change (ENNReal.ofReal (helstromGap T R X u)).toReal • f (normalizedThreshold B u) =
    helstromGap T R X u * f (normalizedThreshold B u)
  rw [ENNReal.toReal_ofReal (helstromGap_nonneg T (fun A hA => (hpos A hA.posSemidef).nonneg)
    htr hR.isHermitian hX.isHermitian u), smul_eq_mul]

/-- The normalized scalar resolvent is the actual transform of the threshold density. -/
theorem integral_resolvent_eq_threshold_integral (T : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ)
    (hpos : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace)
    {R X : Matrix n n ℂ} (hR : R.PosSemidef) (hX : X.PosSemidef)
    {B s : ℝ} (hB : 0 < B) (hs : 0 ≤ s) :
    (∫ x : unitInterval, (1 + s * (x : ℝ))⁻¹ ∂compactHelstromMeasure T R X B) =
      ∫ u in Icc (0 : ℝ) B, helstromGap T R X u * (1 + s * (u / B))⁻¹ := by
  let f (x : unitInterval) : ℝ := (1 + s * (x : ℝ))⁻¹
  have hf : Continuous f :=
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).inv₀
      (fun x => (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hs x.property.1)).ne')
  change (∫ x, f x ∂compactHelstromMeasure T R X B) = _
  rw [integral_compactHelstromMeasure T hpos htr hR hX B f hf.measurable]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  simp only [f, coe_normalizedThreshold_of_mem hB hu]

omit [DecidableEq n] in
private theorem kernel_inclusion_of_domination {R X : Matrix n n ℂ}
    (hR : R.PosSemidef) {B : ℝ} (hDom : R ≤ B • X) :
    ∀ v, X *ᵥ v = 0 → R *ᵥ v = 0 := by
  intro v hv
  apply hR.dotProduct_mulVec_zero_iff.mp
  apply le_antisymm _ (hR.dotProduct_mulVec_nonneg v)
  simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, hv, smul_zero, zero_sub,
    dotProduct_neg, neg_nonneg] using (Matrix.le_iff.mp hDom).dotProduct_mulVec_nonneg v

/-- Finite Umegaki loss for `((1 - t) • X + t • R, X)` and its image under `T`. -/
def affineUmegakiLoss (T : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ)
    (R X : Matrix n n ℂ) (t : ℝ) : ℝ :=
  let Rt := (1 - t) • X + t • R
  (Rt * (CFC.log Rt - CFC.log X)).trace.re -
    (T Rt * (CFC.log (T Rt) - CFC.log (T X))).trace.re

/-- At `s = t * B / (1 - t)`, the resolvent integral is `(1 - t)` times the
affine Umegaki loss divided by `t ^ 2`. Domination supplies both support inclusions. -/
theorem integral_resolvent_eq_affineUmegakiLoss_of_interior
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ)
    (hpos : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace)
    {R X : Matrix n n ℂ} (hR : R.PosSemidef) (hX : X.PosSemidef)
    {B : ℝ} (hB : 0 < B) (hDom : R ≤ B • X)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    (∫ x : unitInterval, (1 + (t * B / (1 - t)) * (x : ℝ))⁻¹
        ∂compactHelstromMeasure T R X B) =
      (1 - t) * (affineUmegakiLoss T R X t / t ^ 2) := by
  have htref := sub_pos.mpr ht1
  have hs : 0 ≤ t * B / (1 - t) := div_nonneg (mul_nonneg ht.le hB.le) htref.le
  have hTdom : T R ≤ B • T X := by
    have h := hpos _ (Matrix.le_iff.mp hDom)
    have hsmul : T (B • X) = B • T X := (T.restrictScalars ℝ).map_smul B X
    rw [map_sub, hsmul] at h
    exact Matrix.le_iff.mpr h
  have hin := kernel_inclusion_of_domination hR hDom
  have hout := kernel_inclusion_of_domination (hpos R hR) hTdom
  have hloss := (relativeEntropyLoss_mixture_div_sq_eq_integral_helstromGap_of_support
    T hpos htr hR hX hin hout ht ht1).2
  let f (u : ℝ) := helstromGap T R X u / (1 - t + t * u)
  have hcut : (∫ u in Ioi (0 : ℝ), f u) = ∫ u in Icc (0 : ℝ) B, f u := by
    rw [integral_Icc_eq_integral_Ioc]
    have hsubset : Ioc (0 : ℝ) B ⊆ Ioi 0 := fun _ hu => hu.1
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsubset
    intro u hu
    have huB : B < u := lt_of_not_ge (fun huB => hu.2 ⟨hu.1, huB⟩)
    simp only [f, helstromGap_eq_zero_of_le T hpos htr hR hX hDom huB.le, zero_div]
  calc
    _ = ∫ u in Icc (0 : ℝ) B,
        helstromGap T R X u * (1 + (t * B / (1 - t)) * (u / B))⁻¹ :=
      integral_resolvent_eq_threshold_integral T hpos htr hR hX hB hs
    _ = ∫ u in Icc (0 : ℝ) B, (1 - t) * f u := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro u _
      have hden : 1 + (t * B / (1 - t)) * (u / B) = (1 - t + t * u) / (1 - t) := by
        field_simp [hB.ne', htref.ne'] <;> ring
      change helstromGap T R X u * (1 + (t * B / (1 - t)) * (u / B))⁻¹ = (1 - t) * f u
      rw [hden, inv_div]
      simp only [f, div_eq_mul_inv]
      ring
    _ = (1 - t) * (∫ u in Ioi (0 : ℝ), f u) := by
      rw [integral_const_mul, hcut]
    _ = _ := congrArg (fun y : ℝ => (1 - t) * y) hloss.symm

/-- Every positive resolvent parameter is reached by the interior point `s / (B + s)`. -/
theorem integral_resolvent_eq_affineUmegakiLoss
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ)
    (hpos : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htr : ∀ A, (T A).trace = A.trace)
    {R X : Matrix n n ℂ} (hR : R.PosSemidef) (hX : X.PosSemidef)
    {B : ℝ} (hB : 0 < B) (hDom : R ≤ B • X) (s : ℝ) (hs : 0 < s) :
    let t := s / (B + s)
    (∫ x : unitInterval, (1 + s * (x : ℝ))⁻¹ ∂compactHelstromMeasure T R X B) =
      (1 - t) * (affineUmegakiLoss T R X t / t ^ 2) := by
  let t := s / (B + s)
  change (∫ x : unitInterval, (1 + s * (x : ℝ))⁻¹ ∂compactHelstromMeasure T R X B) =
    (1 - t) * (affineUmegakiLoss T R X t / t ^ 2)
  have hsum := add_pos hB hs
  have ht : 0 < t := div_pos hs hsum
  have ht1 : t < 1 := (div_lt_one₀ hsum).2 (lt_add_of_pos_left s hB)
  have hremaining : 1 - t = B / (B + s) := by
    dsimp only [t]
    field_simp [hsum.ne'] <;> ring
  have hparam : t * B / (1 - t) = s := by
    rw [hremaining]
    dsimp only [t]
    field_simp [hsum.ne', hB.ne'] <;> ring
  have h := integral_resolvent_eq_affineUmegakiLoss_of_interior T hpos htr hR hX hB hDom ht ht1
  rw [hparam] at h
  exact h

end D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw
