/- GID: D5/S3/Geometry/AlphaGeometry/HermitianFourthRootShape
   generality: G
   mirror-B: D5/B/S3/Geometry/AlphaGeometry/HermitianFourthRootShape
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The scaled quartic second fundamental form on positive density matrices. -/

import D5.S3.Geometry.AlphaGeometry.HermitianFourthRootChart
import D5.S3.Geometry.AlphaGeometry.HermitianImmersionGauss

/-! The outward normal and second fundamental form of the quartic density immersion. -/

set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped BigOperators MatrixOrder ComplexOrder Matrix Topology Matrix.Norms.Elementwise
open Filter

namespace D5.S3.Geometry.AlphaGeometry.HermitianFourthRootShape

open HermitianFourthRootChart HermitianDensityCoordinates HermitianCubeDerivative
open HermitianCubeDerivative.Traces.RankOne EuclideanHypersurfaceGauss

private def pairing (n : ℕ) : Herm n →L[ℝ] Herm n →L[ℝ] ℝ :=
  (((LinearMap.mul ℝ (A := Matrix (Fin n) (Fin n) ℂ)).compr₂
    (Complex.reCLM.toLinearMap.comp (Matrix.traceLinearMap (Fin n) ℝ ℂ))).compl₁₂
    (Herm n).subtype (Herm n).subtype).toContinuousBilinearMap

private lemma pairing_symm {n : ℕ} (U V : Herm n) :
    pairing n U V = pairing n V U :=
  herm_inner_symm U.val V.val

private def s6 {n : ℕ} (Y : Herm n) : ℝ := pairing n (cube Y) (cube Y)

private lemma s6_eq_moment {n : ℕ} (Y : Herm n) :
    s6 Y = ∑ i, Y.property.isHermitian.eigenvalues i ^ 6 := by
  change herm_inner (cube Y).val (cube Y).val = _
  rw [cube_val]
  change (Y.val ^ 3 * Y.val ^ 3).trace.re = _
  rw [← pow_add]
  exact trace_pow_eq_eigenvalues Y 6

private lemma s6_pos {n : ℕ} (hn : 0 < n) (Y : Herm n) (hY : Y.val.PosDef) :
    0 < s6 Y := by
  rw [s6_eq_moment]
  apply Finset.sum_pos
  · intro i _
    exact pow_pos (hY.eigenvalues_pos i) 6
  · let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finset.univ_nonempty

private def normal4 {n : ℕ} (Y : Herm n) : Herm n :=
  (Real.sqrt (s6 Y))⁻¹ • cube Y

-- Reuse the existing derivative of the cube on the real Hermitian space.
private def K {n : ℕ} (Y : Herm n) : Herm n →L[ℝ] Herm n :=
  (cubeDerivative Y).toContinuousLinearMap

private lemma s6_hasFDerivAt {n : ℕ} (Y : Herm n) :
    HasFDerivAt s6 ((2 : ℝ) • (pairing n (cube Y)).comp (K Y)) Y := by
  have h := (pairing n).hasFDerivAt_of_bilinear (cube_hasFDerivAt Y) (cube_hasFDerivAt Y)
  convert h using 1 <;> try rfl
  ext1 H
  change 2 * pairing n (cube Y) (K Y H) =
    pairing n (cube Y) (K Y H) + pairing n (K Y H) (cube Y)
  rw [pairing_symm (K Y H) (cube Y)]
  ring

private lemma normal4_differentiableAt {n : ℕ} (Y : Herm n) (hY : 0 < s6 Y) :
    DifferentiableAt ℝ normal4 Y := by
  have hs := (s6_hasFDerivAt Y).sqrt hY.ne'
  have hi := (hasDerivAt_inv (Real.sqrt_pos.mpr hY).ne').comp_hasFDerivAt Y hs
  exact (hi.smul (cube_hasFDerivAt Y)).differentiableAt

private lemma normal4_unit {n : ℕ} (Y : Herm n) (hY : 0 < s6 Y) :
    pairing n (normal4 Y) (normal4 Y) = 1 := by
  let d := Real.sqrt (s6 Y)
  have hd : d ≠ 0 := (Real.sqrt_pos.mpr hY).ne'
  have hsq : d ^ 2 = s6 Y := Real.sq_sqrt hY.le
  change herm_inner (d⁻¹ • (cube Y).val) (d⁻¹ • (cube Y).val) = 1
  rw [herm_inner_smul_left, herm_inner_smul_right]
  change d⁻¹ * (d⁻¹ * s6 Y) = 1
  rw [← hsq]
  field_simp [hd]

private def P {n : ℕ} (Y : Herm n) : Module.End ℝ (Herm n) :=
  rankOneProjection (pairing n (normal4 Y)).toLinearMap (normal4 Y)

private lemma projection_apply {n : ℕ} (Y H : Herm n) :
    P Y H = H - pairing n (normal4 Y) H • normal4 Y := rfl

private lemma normal4_derivative {n : ℕ} (Y H : Herm n) (hY : 0 < s6 Y) :
    fderiv ℝ normal4 Y H = (Real.sqrt (s6 Y))⁻¹ • P Y (K Y H) := by
  let d := Real.sqrt (s6 Y)
  have hd : d ≠ 0 := (Real.sqrt_pos.mpr hY).ne'
  have hs := (s6_hasFDerivAt Y).sqrt hY.ne'
  have hi := (hasDerivAt_inv hd).comp_hasFDerivAt Y hs
  have h := hi.smul (cube_hasFDerivAt Y)
  have hF : HasFDerivAt normal4 _ Y := h
  rw [hF.fderiv, projection_apply]
  change d⁻¹ • K Y H +
    (-(d ^ 2)⁻¹ * ((1 / (2 * d)) * (2 * pairing n (cube Y) (K Y H)))) • cube Y =
    d⁻¹ • (K Y H - pairing n (d⁻¹ • cube Y) (K Y H) • (d⁻¹ • cube Y))
  rw [show pairing n (d⁻¹ • cube Y) (K Y H) =
      d⁻¹ * pairing n (cube Y) (K Y H) from
    herm_inner_smul_left _ _ _]
  have hc :
      -(d ^ 2)⁻¹ * ((1 / (2 * d)) * (2 * pairing n (cube Y) (K Y H))) =
        -(d⁻¹ * (d⁻¹ * (d⁻¹ * pairing n (cube Y) (K Y H)))) := by
    field_simp [hd]
  rw [hc]
  module

def shape4 {n : ℕ} (Y : Herm n) : Module.End ℝ (Herm n) :=
  (4 * Real.sqrt (s6 Y))⁻¹ • (P Y * (K Y).toLinearMap * P Y)

private lemma normal4_chain_rule_scaled {n : ℕ}
    (Y : Coordinates n → Herm n) (x H : Coordinates n)
    (hY : DifferentiableAt ℝ Y x) (hS : 0 < s6 (Y x))
    (htan : pairing n (normal4 (Y x)) (fderiv ℝ Y x H) = 0) :
    fderiv ℝ (normal4 ∘ Y) x H =
      shape4 (Y x) ((4 : ℝ) • fderiv ℝ Y x H) := by
  rw [fderiv_comp x (normal4_differentiableAt _ hS) hY,
    ContinuousLinearMap.comp_apply, normal4_derivative _ _ hS]
  have hP : P (Y x) (fderiv ℝ Y x H) = fderiv ℝ Y x H := by
    rw [projection_apply, htan, zero_smul, sub_zero]
  change (Real.sqrt (s6 (Y x)))⁻¹ • P (Y x) (K (Y x) (fderiv ℝ Y x H)) =
    (4 * Real.sqrt (s6 (Y x)))⁻¹ •
      P (Y x) (K (Y x) (P (Y x) ((4 : ℝ) • fderiv ℝ Y x H)))
  simp only [map_smul, hP, smul_smul]
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), mul_one]

def coordinateFrame {n : ℕ} (x : Coordinates n) (i : Fin (n ^ 2 - 1)) : Herm n :=
  fderiv ℝ immersion4 x (Pi.single i 1)

def coordinateNormal {n : ℕ} (x : Coordinates n) : Herm n :=
  normal4 (root4 (rhoH x))

def secondForm4 {n : ℕ} (x : Coordinates n) (i j : Fin (n ^ 2 - 1)) : ℝ :=
  pairing n (coordinateNormal x)
    (fderiv ℝ (fun t => coordinateFrame t i) x (Pi.single j 1))

def metric4 {n : ℕ} (x : Coordinates n) : Matrix (Fin (n ^ 2 - 1)) (Fin (n ^ 2 - 1)) ℝ :=
  fun i j => herm_inner
    (fderiv ℝ (alphaEmbed4 ∘ rho) x (Pi.single i 1))
    (fderiv ℝ (alphaEmbed4 ∘ rho) x (Pi.single j 1))

private lemma metric4_eq_gram {n : ℕ} (x : Coordinates n)
    (hx : (rho x).PosDef) :
    metric4 x =
      Matrix.of (fun i j => herm_inner (coordinateFrame x i).val (coordinateFrame x j).val) := by
  have he : alphaEmbed4 ∘ (@rho n) = (fun t : Coordinates n => (immersion4 t).val) :=
    funext fun t => (immersion4_val t).symm
  have hd := (Herm n).subtypeL.hasFDerivAt.comp x
    ((immersion4_contDiffAt x hx).differentiableAt (by simp)).hasFDerivAt
  change HasFDerivAt (fun t : Coordinates n => (immersion4 t).val) _ x at hd
  ext i j
  change herm_inner
    (fderiv ℝ (alphaEmbed4 ∘ rho) x (Pi.single i 1))
    (fderiv ℝ (alphaEmbed4 ∘ rho) x (Pi.single j 1)) = _
  rw [he, hd.fderiv]
  rfl

-- This is the local algebra in the Gauss structure proof.
private lemma secondForm_from_normalDerivative {n : ℕ}
    (F N : Coordinates n → Herm n) (x v : Coordinates n)
    (hF : DifferentiableAt ℝ F x) (hN : DifferentiableAt ℝ N x)
    (horth : (fun t => pairing n (N t) (F t)) =ᶠ[𝓝 x] (fun _ => (0 : ℝ))) :
    pairing n (N x) (fderiv ℝ F x v) =
      -pairing n (F x) (fderiv ℝ N x v) := by
  have h := congrArg (fun L : Coordinates n →L[ℝ] ℝ => L v) (horth.fderiv_eq (𝕜 := ℝ))
  rw [(pairing n).fderiv_of_bilinear hN hF] at h
  change pairing n (N x) (fderiv ℝ F x v) + pairing n (fderiv ℝ N x v) (F x) =
    fderiv ℝ (fun _ : Coordinates n => (0 : ℝ)) x v at h
  rw [pairing_symm (fderiv ℝ N x v) (F x)] at h
  rw [fderiv_const_apply] at h
  simp only [zero_apply] at h
  linarith

private lemma secondForm4_of_chart_normal_derivative {n : ℕ}
    (x : Coordinates n) (i j : Fin (n ^ 2 - 1))
    (hF : DifferentiableAt ℝ (fun t => coordinateFrame t i) x)
    (hN : DifferentiableAt ℝ coordinateNormal x)
    (horth : (fun t => pairing n (coordinateNormal t) (coordinateFrame t i)) =ᶠ[𝓝 x]
      (fun _ => (0 : ℝ)))
    (hDN : fderiv ℝ coordinateNormal x (Pi.single j 1) =
      shape4 (root4 (rhoH x)) (coordinateFrame x j)) :
    secondForm4 x i j =
      -pairing n (coordinateFrame x i) (shape4 (root4 (rhoH x)) (coordinateFrame x j)) := by
  unfold secondForm4
  rw [secondForm_from_normalDerivative _ _ _ _ hF hN horth, hDN]


private def chartRoot {n : ℕ} (x : Coordinates n) : Herm n := root4 (rhoH x)

private lemma chartRoot_smooth {n : ℕ} (x : Coordinates n) (hx : (rho x).PosDef) :
    ContDiffAt ℝ (⊤ : ℕ∞) chartRoot x :=
  (root4_contDiffAt (rhoH x) (by rwa [rhoH_val])).comp x (rhoH_contDiff n).contDiffAt

private lemma chartRoot_s6_pos {n : ℕ} (hn : 0 < n) (x : Coordinates n) (hx : (rho x).PosDef) :
    0 < s6 (chartRoot x) :=
  s6_pos hn _ (root4_posdef (rhoH x) (by rwa [rhoH_val]))

private lemma chartRoot_normal_tangent {n : ℕ} (hn : 0 < n) (x v : Coordinates n)
    (hx : (rho x).PosDef) :
    pairing n (normal4 (chartRoot x)) (fderiv ℝ chartRoot x v) = 0 := by
  have hd := (S4_hasFDerivAt (chartRoot x)).comp x
    ((chartRoot_smooth x hx).differentiableAt (by simp)).hasFDerivAt
  have he : (S4 ∘ (@chartRoot n)) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [(positive_chart_open n).mem_nhds hx] with t ht
    exact chart_level_one hn t ht
  have hz := congrArg (fun L : Coordinates n →L[ℝ] ℝ => L v) (he.fderiv_eq (𝕜 := ℝ))
  rw [hd.fderiv] at hz
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_apply] at hz
  have hz' : 4 * herm_inner (cube (chartRoot x)).val (fderiv ℝ chartRoot x v).val = 0 := by
    rw [cube_val]
    exact hz
  change herm_inner ((Real.sqrt (s6 (chartRoot x)))⁻¹ • (cube (chartRoot x)).val)
    (fderiv ℝ chartRoot x v).val = 0
  rw [herm_inner_smul_left, (mul_eq_zero.mp hz').resolve_left (by norm_num), mul_zero]

private lemma immersion4_fderiv {n : ℕ} (x v : Coordinates n) (hx : (rho x).PosDef) :
    fderiv ℝ immersion4 x v = (4 : ℝ) • fderiv ℝ chartRoot x v := by
  have hd := ((chartRoot_smooth x hx).differentiableAt (by simp)).hasFDerivAt.const_smul (4 : ℝ)
  exact congrArg (fun L : Coordinates n →L[ℝ] Herm n => L v) hd.fderiv

private lemma coordinate_normal_differentiableAt {n : ℕ} (hn : 0 < n) (x : Coordinates n)
    (hx : (rho x).PosDef) : DifferentiableAt ℝ coordinateNormal x :=
  (normal4_differentiableAt _ (chartRoot_s6_pos hn x hx)).comp x
    ((chartRoot_smooth x hx).differentiableAt (by simp))

lemma immersion4_shape_derivative {n : ℕ} (hn : 0 < n) (x v : Coordinates n)
    (hx : (rho x).PosDef) :
    fderiv ℝ coordinateNormal x v =
      shape4 (root4 (rhoH x)) (fderiv ℝ immersion4 x v) := by
  rw [immersion4_fderiv x v hx]
  exact normal4_chain_rule_scaled chartRoot x v
    ((chartRoot_smooth x hx).differentiableAt (by simp)) (chartRoot_s6_pos hn x hx)
    (chartRoot_normal_tangent hn x v hx)

lemma secondForm4_eq_shape {n : ℕ} (hn : 0 < n) (x : Coordinates n) (hx : (rho x).PosDef)
    (i j : Fin (n ^ 2 - 1)) :
    secondForm4 x i j =
      -herm_inner (coordinateFrame x i).val
        (shape4 (root4 (rhoH x)) (coordinateFrame x j)).val := by
  apply secondForm4_of_chart_normal_derivative
  · have hFrame : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => coordinateFrame t i) x :=
      ((immersion4_contDiffAt x hx).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
        contDiffAt_const
    exact hFrame.differentiableAt (by simp)
  · exact coordinate_normal_differentiableAt hn x hx
  · filter_upwards [(positive_chart_open n).mem_nhds hx] with t ht
    change herm_inner (normal4 (chartRoot t)).val (fderiv ℝ immersion4 t (Pi.single i 1)).val = 0
    rw [immersion4_fderiv t _ ht]
    change herm_inner (normal4 (chartRoot t)).val ((4 : ℝ) •
      (fderiv ℝ chartRoot t (Pi.single i 1)).val) = 0
    rw [herm_inner_smul_right, show herm_inner (normal4 (chartRoot t)).val
      (fderiv ℝ chartRoot t (Pi.single i 1)).val = 0 from chartRoot_normal_tangent hn t _ ht,
      mul_zero]
  · exact immersion4_shape_derivative hn x _ hx

private def quarticImmersion {n : ℕ} (hn : 0 < n) :
    HermitianImmersionGauss.OrientedImmersion n where
  immersion := immersion4
  normal := coordinateNormal
  region := {x | (rho x).PosDef}
  open_region := positive_chart_open n
  smooth := immersion4_contDiffAt
  normal_differentiable := coordinate_normal_differentiableAt hn
  injective_derivative := immersion4_derivative_injective hn
  unit x hx := normal4_unit _ (chartRoot_s6_pos hn x hx)
  orthogonal x hx v := by
    change herm_inner (normal4 (chartRoot x)).val (fderiv ℝ immersion4 x v).val = 0
    rw [immersion4_fderiv x v hx]
    change herm_inner (normal4 (chartRoot x)).val ((4 : ℝ) • (fderiv ℝ chartRoot x v).val) = 0
    rw [herm_inner_smul_right, show herm_inner (normal4 (chartRoot x)).val
      (fderiv ℝ chartRoot x v).val = 0 from chartRoot_normal_tangent hn x v hx, mul_zero]

private lemma shape4_kills_normal {n : ℕ} (Y : Herm n) (hy : 0 < s6 Y) :
    shape4 Y (normal4 Y) = 0 := by
  have hP : P Y (normal4 Y) = 0 := by
    rw [projection_apply, normal4_unit Y hy, one_smul, sub_self]
  change (4 * Real.sqrt (s6 Y))⁻¹ • P Y (K Y (P Y (normal4 Y))) = 0
  simp [hP]

theorem scalarCurvature_metric4_eq_shape {n : ℕ} (hn : 0 < n) (x : Coordinates n)
    (hx : (rho x).PosDef) :
    scalarCurvature metric4 x =
      (LinearMap.trace ℝ (Herm n) (shape4 (root4 (rhoH x)))) ^ 2 -
        LinearMap.trace ℝ (Herm n) (shape4 (root4 (rhoH x)) ^ 2) := by
  let C := quarticImmersion hn
  have he : metric4 =ᶠ[𝓝 x] C.rootMetric := by
    filter_upwards [(positive_chart_open n).mem_nhds hx] with t ht
    exact metric4_eq_gram t ht
  rw [scalarCurvature_congr_nhds _ _ _ he]
  exact C.coordinate_shape_gauss hn x hx (shape4 (root4 (rhoH x)))
    (shape4_kills_normal _ (chartRoot_s6_pos hn x hx))
    (fun v => (immersion4_shape_derivative hn x v hx).symm)

end D5.S3.Geometry.AlphaGeometry.HermitianFourthRootShape
