/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfile
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfile
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Exact unit-circle reduction and its smooth extension at a moving cap. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction

/-! The scaled moving-cap Hessian after minimization over unit directions. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open JointDirectionReduction
open FixedCapWeakGap FixedCapAnchorRadial SignedDirectionGain WeightedCappedLimit QuarticDepthInfima

open private coordinateMixed anchor_mixed from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
open private mixedCoefficient from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Anchor

noncomputable section

private def movingNormalized (rho c t w r q : ℝ) : ℝ :=
  let m := 1 - t * q
  let g := t * r
  r ^ 2 * CubicDepthInfima.gapSquareCoefficient c (m, g ^ 2) +
    (q - w) ^ 2 * radialCoefficient c rho m +
    regularizedHessian (outerResidue c) (depths (t, r, q)) gapDirection / r ^ 3

private theorem moving_normalized_exact {rho c t w r q : ℝ}
    (hc : c ∈ Ioo 0 1) (ht : 0 < t) (hBase : 0 < 1 - t * w) (hrho : rho < 1)
    (hContact : c * (1 - t * w) = rho) (hRoot : anchorRadialNumerator rho = 0)
    (hx : depths (t, r, q) ∈ depthTriangle 1) :
    movingNormalized rho c t w r q =
      (lineHessian (normalizeCost 1 0 (t ^ 5) c) (depths (t, r, q)) gapDirection -
        diagonalCurvature c (1 - t * w)) / t ^ 2 := by
  let x := depths (t, r, q)
  let m := 1-t*q
  let g := t*r
  have hxy : x = (m-g, m+g) := rfl
  have hLower : 0 < m-g := hx.1
  have hLt : m-g < m+g := hx.2.1
  have hUpper : m+g ≤ 1 := hx.2.2
  have hm : 0 < m := by linarith
  have hg : 0 < g := by linarith
  have hm_le : m ≤ 1 := by linarith
  have hcm := (mul_le_of_le_one_right hc.1.le hm_le).trans_lt hc.2
  have hgm : |g| < m := by rwa [abs_of_pos hg, ← sub_pos]
  have hAnchor := anchor_trial_exact (c := c) hm hcm hgm
  have hFlip := recovery_basis_quadratic (w := 0) ⟨hc.1.le, hc.2.le⟩ hx 0 (-1)
  have hVec : (0 : ℝ) • meanDirection + (-1 : ℝ) • gapDirection = antiDirection := by
    apply Prod.ext <;> simp [gapDirection, antiDirection]
  rw [hVec] at hFlip
  norm_num at hFlip
  rw [← hxy, hFlip] at hAnchor
  have hRad := critical_radial_decomposition hc.1 hBase hm (hContact.symm ▸ hrho) hcm
    (hContact.symm ▸ hRoot)
  rw [hContact] at hRad
  have hRadEq : diagonalCurvature c m =
      diagonalCurvature c (1-t*w) + (m-(1-t*w))^2 * radialCoefficient c rho m := by
    linarith only [hRad]
  have hTotal := hessian_add_weights (α := 1) (β := 0) (γ := t^5)
    ⟨hc.1, hc.2.le⟩ (p := (x, gapDirection)) ⟨hx, gap_direction_unit⟩
  simp only [zero_mul, add_zero] at hTotal
  have hGap : halfGap x = g := by rw [hxy]; unfold halfGap; ring
  have hReg := gap_hessian_has_regularization (gap_domain_open c) (residues_smooth c).2
    (capped_mem_gap_domain hc hx.1 hx.2.1.le hx.2.2)
    (show halfGap x ≠ 0 by rw [hGap]; exact hg.ne') (d := gapDirection)
  rw [← show normalizeCost 0 0 1 c =
    (fun p => outerResidue c p/(p.2-p.1)) from funext (outer_split c), hGap] at hReg
  change r^2*CubicDepthInfima.gapSquareCoefficient c (m, g^2)+(q-w)^2*radialCoefficient c rho m+
    regularizedHessian (outerResidue c) x gapDirection/r^3 = _
  change _ = (lineHessian (normalizeCost 1 0 (t^5) c) x gapDirection-diagonalCurvature c (1-t*w))/t^2
  rw [CubicDepthInfima.gap_square_coefficient_eq, hTotal, hAnchor, hRadEq, ← hReg]
  have hr : 0 < r := pos_of_mul_pos_right hg ht.le
  dsimp only [m, g]
  field_simp [ht.ne', hr.ne']
  ring



theorem regularizedHessian_smooth_in_cap {rho : ℝ} (hrho : rho ∈ Ioo 0 1)
    (d : ℝ × ℝ) :
    ContDiffAt ℝ 3 (fun p : ℝ × (ℝ × ℝ) => regularizedHessian (outerResidue p.1) p.2 d)
      (rho, (1, 1)) ∧
    ContDiffAt ℝ 5 (fun p : ℝ × (ℝ × ℝ) => outerResidue p.1 p.2) (rho, (1,1)) ∧
    ContDiffAt ℝ 4 (fun p : ℝ × (ℝ × ℝ) => fderiv ℝ (outerResidue p.1) p.2 d) (rho, (1,1)) ∧
    ContDiffAt ℝ 3 (fun p : ℝ × (ℝ × ℝ) =>
      iteratedFDeriv ℝ 2 (outerResidue p.1) p.2 (fun _ => d)) (rho, (1,1)) := by
  let p₀ : ℝ × (ℝ × ℝ) := (rho, (1,1))
  let pull (p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) := (p.1.1,p.2)
  let R (p : ℝ × (ℝ × ℝ)) := outerResidue p.1 p.2
  have h₂ : 2-rho ≠ 0 := by linarith [hrho.2]
  have h₃ : 2-rho-rho ≠ 0 := by linarith [hrho.2]
  have hR : ContDiffAt ℝ 5 R p₀ := by
    unfold R outerResidue
    fun_prop (disch := norm_num [p₀,h₂,h₃])
  let P (p : ℝ × (ℝ × ℝ)) := fderiv ℝ (outerResidue p.1) p.2 d
  have hPull : ContDiffAt ℝ 5 pull (p₀,p₀.2) := by unfold pull; fun_prop
  have hSlice : ContDiffAt ℝ 5
      (Function.uncurry (fun p : ℝ × (ℝ × ℝ) => outerResidue p.1)) (p₀,p₀.2) :=
    (show ContDiffAt ℝ 5 (R ∘ pull) (p₀,p₀.2) from hR.comp (p₀,p₀.2) hPull)
  have hP : ContDiffAt ℝ 4 P p₀ :=
    (hSlice.fderiv contDiffAt_snd (by norm_num)).clm_apply contDiffAt_const
  have hP' : ContDiffAt ℝ 4
      (Function.uncurry (fun (p : ℝ × (ℝ × ℝ)) z => P (p.1,z))) (p₀,p₀.2) :=
    hP.comp (p₀,p₀.2) (hPull.of_le (by norm_num))
  have hD2 : ContDiffAt ℝ 3
      (fun p : ℝ × (ℝ × ℝ) => fderiv ℝ (fun z => P (p.1,z)) p.2 d) p₀ :=
    (hP'.fderiv contDiffAt_snd (by norm_num)).clm_apply contDiffAt_const
  have hEq : (fun p : ℝ × (ℝ × ℝ) => fderiv ℝ (fun z => P (p.1,z)) p.2 d) =ᶠ[𝓝 p₀]
      (fun p => iteratedFDeriv ℝ 2 (outerResidue p.1) p.2 (fun _ => d)) := by
    filter_upwards [hR.eventually (by norm_num)] with p hp
    have hL : ContDiffAt ℝ 5 (fun z : ℝ × ℝ => (p.1,z)) p.2 := by fun_prop
    have hLocal : ContDiffAt ℝ 5 (outerResidue p.1) p.2 :=
      (show ContDiffAt ℝ 5 (R ∘ fun z : ℝ × ℝ => (p.1,z)) p.2 from
        (show ContDiffAt ℝ 5 R (p.1,p.2) from hp).comp p.2 hL)
    have hDiff := hLocal.fderiv_right (m := 4) (by norm_num)
    have hD := hDiff.differentiableAt (by norm_num)
    have hd := hD.hasFDerivAt.clm_apply (hasFDerivAt_const d p.2)
    rw [iteratedFDeriv_two_apply]
    change fderiv ℝ (fun z => fderiv ℝ (outerResidue p.1) z d) p.2 d = _
    rw [hd.fderiv]
    simp
  have h2 := hD2.congr_of_eventuallyEq hEq.symm
  have h1 := hP.of_le (m := 3) (by norm_num)
  have h0 := hR.of_le (m := 3) (by norm_num)
  refine ⟨?_,hR,hP,h2⟩
  change ContDiffAt ℝ 3 (fun p : ℝ × (ℝ × ℝ) => regularizedHessian (outerResidue p.1) p.2 d) p₀
  unfold regularizedHessian
  have hg : ContDiffAt ℝ 3 (fun p : ℝ × (ℝ × ℝ) => halfGap p.2) p₀ := by
    unfold halfGap
    fun_prop
  exact ((((hg.pow 2).div_const 2).mul h2).sub ((hg.mul contDiffAt_const).mul h1)).add
    (contDiffAt_const.mul h0)

open private normalized_zero_time from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.BoundaryDepthOptimization

def movingCap (rho : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ := rho / (1 - p.1 * p.2.1)

private def movingProfile (rho : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  movingNormalized rho (movingCap rho p) p.1 p.2.1 p.2.2.1 p.2.2.2

private theorem moving_profile_zero {rho r : ℝ} (hrho : rho ∈ Ioo 0 1) (w q : ℝ) :
    movingProfile rho (0,w,r,q) = r^2*anchorScaleCoefficient rho 1 +
      (q-w)^2*radialCoefficient rho rho 1 + leadingGap rho 1/r^3 := by
  have hh := normalized_zero_time (r := r) (q := q) hrho
  unfold normalizedHessian at hh
  unfold movingProfile movingCap movingNormalized
  simp only [zero_mul, sub_zero, div_one, zero_pow (by decide : (2:ℕ) ≠ 0)] at hh ⊢
  linear_combination hh

private theorem moving_profile_smooth {rho r w q : ℝ} (hrho : rho ∈ Ioo 0 1) (hr : r ≠ 0) :
    ContDiffAt ℝ 3 (movingProfile rho) (0,w,r,q) := by
  let p₀ : ℝ × ℝ × ℝ × ℝ := (0,w,r,q)
  let c := movingCap rho
  let m (p : ℝ × ℝ × ℝ × ℝ) := 1-p.1*p.2.2.2
  let g (p : ℝ × ℝ × ℝ × ℝ) := p.1*p.2.2.1
  let x (p : ℝ × ℝ × ℝ × ℝ) := depths (p.1,p.2.2)
  have hc : ContDiffAt ℝ 3 c p₀ := by
    unfold c movingCap
    fun_prop (disch := norm_num [p₀])
  have hm : ContDiffAt ℝ 3 m p₀ := by unfold m; fun_prop
  have hg : ContDiffAt ℝ 3 g p₀ := by unfold g; fun_prop
  have hx : ContDiffAt ℝ 3 x p₀ := by unfold x depths; fun_prop
  have hC₀ : c p₀ = rho := by simp [c,movingCap,p₀]
  have hm₀ : m p₀ = 1 := by simp [m,p₀]
  have hg₀ : g p₀ = 0 := by simp [g,p₀]
  have hx₀ : x p₀ = (1,1) := by simp [x,depths,p₀]
  let R (p : ℝ × (ℝ × ℝ)) := regularizedHessian (outerResidue p.1) p.2 gapDirection
  have hR : ContDiffAt ℝ 3 R (rho,(1,1)) := (regularizedHessian_smooth_in_cap hrho gapDirection).1
  have hR' : ContDiffAt ℝ 3 R (c p₀,x p₀) := by rwa [hC₀,hx₀]
  have hRComp : ContDiffAt ℝ 3 (fun p => R (c p,x p)) p₀ :=
    (show ContDiffAt ℝ 3 (R ∘ fun p => (c p,x p)) p₀ from hR'.comp p₀ (hc.prodMk hx))
  have hD : ContDiffAt ℝ 3 (fun p => radialCoefficient (c p) rho (m p)) p₀ := by
    unfold radialCoefficient U
    fun_prop (disch := norm_num [hC₀,hm₀,hrho.1.ne',(sub_pos.mpr hrho.2).ne'])
  have hA : ContDiffAt ℝ 3 (fun p => CubicDepthInfima.gapSquareCoefficient (c p) (m p,(g p)^2))
      p₀ := by
    unfold CubicDepthInfima.gapSquareCoefficient
    fun_prop (disch := norm_num [hC₀,hm₀,hg₀,(sub_pos.mpr hrho.2).ne'])
  change ContDiffAt ℝ 3 (fun p =>
      p.2.2.1^2*CubicDepthInfima.gapSquareCoefficient (c p) (m p,(g p)^2) +
        (p.2.2.2-p.2.1)^2*radialCoefficient (c p) rho (m p) + R (c p,x p)/p.2.2.1^3) p₀
  fun_prop (disch := simpa [p₀] using pow_ne_zero 3 hr)


private def movingScaledMixed (rho c t w r q : ℝ) : ℝ :=
  let u := c * (q - w)
  let m := 1 - t * q
  let x := c * m
  let j := t * r / m
  let a := -76 + 106 * rho - 72 * rho ^ 2 - (53 - 72 * rho) * t * u - 24 * (t * u) ^ 2
  let k := 24 * x ^ 3 - 42 * x ^ 2 + 20 * x - 8
  r * (u * a + t * r ^ 2 * k / m ^ 2 - t ^ 3 * r ^ 4 * x ^ 2 / m ^ 4) /
    (2 * m ^ 6 * (1 - x) ^ 2 * (1 - j ^ 2) ^ 4)

private theorem moving_scaled_mixed_exact {rho c t w r q : ℝ}
    (hroot : anchorRadialNumerator rho = 0) (hContact : c * (1 - t * w) = rho)
    (hm : 0 < 1 - t * q) (hg : |t * r| < 1 - t * q) (hCap : c * (1 - t * q) < 1) :
    coordinateMixed (normalizeCost 1 0 0 c) (depths (t,r,q)) =
      t ^ 2 * movingScaledMixed rho c t w r q := by
  let m := 1 - t * q
  let g := t * r
  let x := c * m
  let u := c * (q - w)
  let j := g / m
  have hx : x = rho - t * u := by
    dsimp [x,m,u]
    linear_combination hContact
  have hN : -anchorRadialNumerator x =
      t * u * (-76 + 106 * rho - 72 * rho ^ 2 - (53 - 72 * rho) * t * u - 24 * (t * u) ^ 2) := by
    rw [hx]
    unfold anchorRadialNumerator at hroot ⊢
    linear_combination -hroot
  have hJ : j ^ 2 < 1 := by
    have hAbs : |j| < 1 := by
      unfold j g m
      rwa [abs_div, abs_of_pos hm, div_lt_one hm]
    simpa only [sq_abs, one_pow] using
      (sq_lt_sq₀ (abs_nonneg j) (zero_le_one : (0 : ℝ) ≤ 1)).2 hAbs
  have hJNe := (sub_pos.mpr hJ).ne'
  have hX := (sub_pos.mpr hCap).ne'
  change coordinateMixed (normalizeCost 1 0 0 c) (m-g,m+g) = _
  rw [anchor_mixed hm hg hCap]
  unfold mixedCoefficient movingScaledMixed
  dsimp only
  change g * ((-anchorRadialNumerator x + _ * j ^ 2 - x ^ 2 * j ^ 4) / _) = _
  rw [hN]
  dsimp [g, j, m, x, u]
  field_simp [hm.ne', hX, hJNe]

open private coordinateMixed from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
open private outerScaledMixed outerScaledMixed_exact jointSeparation_exact
  pointwise_direction_minimum scaledGain_factor from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction

def movingJointMixed (rho c w : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  movingScaledMixed rho c p.1 w p.2.1 p.2.2 + outerScaledMixed c p

private theorem moving_joint_mixed_exact {rho c t w r q : ℝ} (hc : c ∈ Ioo 0 1)
    (hRoot : anchorRadialNumerator rho = 0) (hContact : c*(1-t*w) = rho) (ht : 0 < t) (hr : 0 < r)
    (hFeas : depths (t, r, q) ∈ depthTriangle 1) :
    coordinateMixed (normalizeCost 1 0 (t ^ 5) c) (depths (t, r, q)) =
      t ^ 2 * movingJointMixed rho c w (t, r, q) := by
  let x := depths (t, r, q)
  let m := 1 - t * q
  let g := t * r
  have hLower : 0 < m - g := hFeas.1
  have hUpper : m + g ≤ 1 := hFeas.2.2
  have hg : 0 < g := mul_pos ht hr
  have hm : 0 < m := by linarith
  have hMQ : m ≤ 1 := by linarith
  have hCap : c * m < 1 := (mul_le_of_le_one_right hc.1.le hMQ).trans_lt hc.2
  have hAbs : |g| < m := by rwa [abs_of_pos hg, ← sub_pos]
  have hAnchor := moving_scaled_mixed_exact hRoot hContact hm hAbs hCap
  have hOuter := outerScaledMixed_exact hc ht hr hFeas
  have ha := hessian_add_weights (α := 1) (β := 0) (γ := t ^ 5) ⟨hc.1, hc.2.le⟩
    (p := (x, (0, 1))) ⟨hFeas, by norm_num [euclideanSquare]⟩
  have hb := hessian_add_weights (α := 1) (β := 0) (γ := t ^ 5) ⟨hc.1, hc.2.le⟩
    (p := (x, (1, 0))) ⟨hFeas, by norm_num [euclideanSquare]⟩
  simp only [zero_mul, add_zero] at ha hb
  have hMix : coordinateMixed (normalizeCost 1 0 (t ^ 5) c) x =
      coordinateMixed (normalizeCost 1 0 0 c) x +
        t ^ 5 * coordinateMixed (normalizeCost 0 0 1 c) x := by
    unfold coordinateMixed
    rw [ha, hb]
    ring
  rw [hMix]
  dsimp only [x]
  rw [hAnchor]
  rw [show t ^ 5 = t ^ 2 * t ^ 3 by ring, mul_assoc, hOuter, movingJointMixed, mul_add]


def reducedMovingProfile (rho c w : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  movingNormalized rho c p.1 w p.2.1 p.2.2 -
    p.1^2 * scaledGain (movingJointMixed rho c w) (jointSeparation c) p

def movingJointDirection (rho c w : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  let B := p.1^2 * movingJointMixed rho c w p
  let T := jointSeparation c p + p.1^4 * scaledGain (movingJointMixed rho c w) (jointSeparation c) p
  let s := Real.sqrt (B^2+T^2)
  (-B/s) • meanDirection + (T/s) • gapDirection

theorem reduced_moving_exact :
    let readH (p : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 p.2.1 p.1) p.2.2.1 p.2.2.2
    ∀ {rho c t w r q : ℝ}, c ∈ Ioo 0 1 → 0 < t →
    0 < 1-t*w → rho < 1 → c*(1-t*w) = rho →
    anchorRadialNumerator rho = 0 → 0 < r →
    depths (t,r,q) ∈ depthTriangle 1 → 0 < jointSeparation c (t,r,q) →
    let H (d : ℝ × ℝ) := readH (c,t^5,depths (t,r,q),d)
    let V := diagonalCurvature c (1-t*w) + t^2*reducedMovingProfile rho c w (t,r,q)
    let dStar := movingJointDirection rho c w (t,r,q)
    euclideanSquare dStar = 1 ∧ H dStar = V ∧
      ∀ d : ℝ × ℝ, euclideanSquare d = 1 →
        V ≤ H d ∧ (H d = V ↔ d = dStar ∨ d = -dStar) := by
  intro readH rho c t w r q hc ht hw hrho hContact hRoot hr hx hPos H V dStar
  let D := H meanDirection - H gapDirection
  let B := coordinateMixed (normalizeCost 1 0 (t ^ 5) c) (depths (t, r, q))
  let C := 2 * B ^ 2 / (Real.sqrt (D ^ 2 + 4 * B ^ 2) + D)
  let T := D + C
  let s := Real.sqrt (B ^ 2 + T ^ 2)
  let a := -B / s
  let b := T / s
  have hSep : D = jointSeparation c (t, r, q) := jointSeparation_exact hc ht hr hx
  have hB : B = t ^ 2 * movingJointMixed rho c w (t, r, q) := moving_joint_mixed_exact hc hRoot hContact ht hr hx
  have hGain : C = t ^ 4 * scaledGain (movingJointMixed rho c w) (jointSeparation c) (t, r, q) := by
    change 2 * B ^ 2 / (Real.sqrt (D ^ 2 + 4 * B ^ 2) + D) = _
    rw [hSep, hB]
    exact scaledGain_factor (t, r, q)
  have hStarEq : a • meanDirection + b • gapDirection = dStar := by
    unfold dStar movingJointDirection
    change (-B / s) • meanDirection + (T / s) • gapDirection = _
    dsimp only [s, T]
    rw [hSep, hB, hGain]
  have hDiag : H gapDirection < H meanDirection := sub_pos.mp (by rwa [hSep] : 0 < D)
  obtain ⟨hUnit, hValue, hMin⟩ :=
    pointwise_direction_minimum (w := t ^ 5) ⟨hc.1.le, hc.2.le⟩ hx hDiag
  change euclideanSquare (a • meanDirection + b • gapDirection) = 1 at hUnit
  change H (a • meanDirection + b • gapDirection) = H gapDirection - C at hValue
  have hValueEq : H gapDirection - C = V := by
    have hn : movingNormalized rho c t w r q =
        (H gapDirection - diagonalCurvature c (1-t*w)) / t ^ 2 := moving_normalized_exact hc ht hw hrho hContact hRoot hx
    have hH := (eq_div_iff (pow_ne_zero 2 ht.ne')).mp hn
    rw [hGain]
    unfold V reducedMovingProfile
    change H gapDirection - t ^ 4 * scaledGain (movingJointMixed rho c w) (jointSeparation c) (t, r, q) =
      diagonalCurvature c (1-t*w) + t ^ 2 * (movingNormalized rho c t w r q -
        t ^ 2 * scaledGain (movingJointMixed rho c w) (jointSeparation c) (t, r, q))
    linear_combination -hH
  rw [hStarEq] at hUnit hValue
  refine ⟨hUnit, hValue.trans hValueEq, ?_⟩
  intro d hd
  have hMinAt := hMin d hd
  change H gapDirection - C ≤ H d ∧ (H d = H gapDirection - C ↔
      d = a • meanDirection + b • gapDirection ∨ d = -(a • meanDirection + b • gapDirection)) at hMinAt
  rwa [hStarEq, hValueEq] at hMinAt


open private anchorSeparation anchorSeparation_zero_pos outerScaledDiagonal smooth_scaledGain from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction
open private meanEntry gapEntry from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
open private meanDiagonal gapDiagonal D from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Anchor

def movingJointProfile (rho : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  reducedMovingProfile rho (movingCap rho p) p.2.1 (p.1, p.2.2)

theorem moving_joint_profile_zero {rho r w q : ℝ} (hrho : rho ∈ Ioo 0 1) :
    movingJointProfile rho (0,w,r,q) = r^2*anchorScaleCoefficient rho 1 +
      (q-w)^2*radialCoefficient rho rho 1 + leadingGap rho 1/r^3 := by
  have := moving_profile_zero (r := r) hrho w q
  simpa [movingJointProfile, reducedMovingProfile, movingProfile, movingCap] using this

private theorem moving_cap_smooth_at_zero (rho w r q : ℝ) :
    ContDiffAt ℝ 3 (movingCap rho) (0,w,r,q) := by
  unfold movingCap
  fun_prop (disch := norm_num)

private theorem moving_outer_diagonal_smooth {rho r w q : ℝ}
    (hrho : rho ∈ Ioo 0 1) (hr : r ≠ 0) (d : ℝ × ℝ) :
    ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ × ℝ =>
      outerScaledDiagonal (movingCap rho p) d (p.1,p.2.2)) (0,w,r,q) := by
  let p₀ : ℝ × ℝ × ℝ × ℝ := (0,w,r,q)
  let c := movingCap rho
  let lift (p : ℝ × ℝ × ℝ × ℝ) := (p.1,p.2.2)
  have hc : ContDiffAt ℝ 3 c p₀ := moving_cap_smooth_at_zero rho w r q
  let x := depths ∘ lift
  have hx : ContDiffAt ℝ 3 x p₀ := by unfold x lift depths; fun_prop
  have hc₀ : c p₀ = rho := by simp [c,movingCap,p₀]
  have hx₀ : x p₀ = (1,1) := by simp [x,lift,depths,p₀]
  have hr₀ : p₀.2.2.1 ≠ 0 := hr
  let R (p : ℝ × (ℝ × ℝ)) := regularizedHessian (outerResidue p.1) p.2 d
  have hR : ContDiffAt ℝ 3 R (rho,(1,1)) := (regularizedHessian_smooth_in_cap hrho d).1
  have hR' : ContDiffAt ℝ 3 R (c p₀,x p₀) := by rwa [hc₀,hx₀]
  have hRC : ContDiffAt ℝ 3 (fun p => R (c p,x p)) p₀ :=
    (show ContDiffAt ℝ 3 (R ∘ fun p => (c p,x p)) p₀ from hR'.comp p₀ (hc.prodMk hx))
  exact hRC.div (by fun_prop) (pow_ne_zero _ hr₀)

private theorem moving_joint_mixed_smooth {rho r w q : ℝ}
    (hrho : rho ∈ Ioo 0 1) (hr : r ≠ 0) :
    ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ × ℝ =>
      movingJointMixed rho (movingCap rho p) p.2.1 (p.1,p.2.2)) (0,w,r,q) := by
  let p₀ : ℝ × ℝ × ℝ × ℝ := (0,w,r,q)
  let c := movingCap rho
  let lift (p : ℝ × ℝ × ℝ × ℝ) := (p.1,p.2.2)
  have hc : ContDiffAt ℝ 3 c p₀ := moving_cap_smooth_at_zero rho w r q
  have hc₀ : c p₀ = rho := by simp [c,movingCap,p₀]
  have hAnchorB : ContDiffAt ℝ 3 (fun p =>
      movingScaledMixed rho (c p) p.1 p.2.1 p.2.2.1 p.2.2.2) p₀ := by
    unfold movingScaledMixed
    fun_prop (disch := norm_num [p₀,
      hc₀, (sub_pos.mpr hrho.2).ne'])
  have hOB : ContDiffAt ℝ 3 (fun p => outerScaledMixed (c p) (lift p)) p₀ := by
    have hEq : (fun p => outerScaledMixed (c p) (lift p)) =
        (fun p => (outerScaledDiagonal (c p) (0,1) (lift p) -
          outerScaledDiagonal (c p) (1,0) (lift p))/2) := by
      funext p
      unfold outerScaledMixed outerScaledDiagonal
      ring
    rw [hEq]
    exact ((moving_outer_diagonal_smooth hrho hr (w := w) (q := q) (0,1)).sub
      (moving_outer_diagonal_smooth hrho hr (w := w) (q := q) (1,0))).div_const 2
  exact hAnchorB.add hOB

theorem moving_joint_profile_smooth {rho r w q : ℝ}
    (hrho : rho ∈ Ioo 0 1) (hr : r ≠ 0) :
    ContDiffAt ℝ 3 (movingJointProfile rho) (0,w,r,q) ∧
    ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ × ℝ => jointSeparation (movingCap rho p) (p.1,p.2.2))
      (0,w,r,q) ∧ 0 < jointSeparation (movingCap rho (0,w,r,q)) (0,r,q) ∧
    ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ × ℝ =>
      scaledGain (movingJointMixed rho (movingCap rho p) p.2.1)
        (jointSeparation (movingCap rho p)) (p.1,p.2.2)) (0,w,r,q) := by
  let p₀ : ℝ × ℝ × ℝ × ℝ := (0,w,r,q)
  let c := movingCap rho
  let lift (p : ℝ × ℝ × ℝ × ℝ) := (p.1,p.2.2)
  have hc : ContDiffAt ℝ 3 c p₀ := moving_cap_smooth_at_zero rho w r q
  have hc₀ : c p₀ = rho := by simp [c,movingCap,p₀]
  have hOuter (d : ℝ × ℝ) : ContDiffAt ℝ 3
      (fun p => outerScaledDiagonal (c p) d (lift p)) p₀ :=
    moving_outer_diagonal_smooth hrho hr d
  have hC : c (0,w,r,q) = rho := hc₀
  let sep (p : ℝ × ℝ × ℝ × ℝ) := jointSeparation (c p) (lift p)
  have hAnchor : ContDiffAt ℝ 3 (fun p => anchorSeparation (c p) (lift p)) p₀ := by
    unfold anchorSeparation meanDiagonal gapDiagonal D meanEntry gapEntry lift
    fun_prop (disch := norm_num [p₀,
      hC, (sub_pos.mpr hrho.2).ne'])
  have hSep : ContDiffAt ℝ 3 sep p₀ :=
    hAnchor.add ((by fun_prop : ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ × ℝ => p.1^2) p₀).mul
      ((hOuter meanDirection).sub (hOuter gapDirection)))
  have hSepPos : 0 < sep p₀ := by
    change 0 < jointSeparation (c p₀) (0,r,q)
    rw [hc₀]
    simpa [jointSeparation] using anchorSeparation_zero_pos (r := r) (q := q) hrho.2
  let mix (p : ℝ × ℝ × ℝ × ℝ) := movingJointMixed rho (c p) p.2.1 (lift p)
  have hMix : ContDiffAt ℝ 3 mix p₀ := moving_joint_mixed_smooth hrho hr
  let gain (p : ℝ × ℝ × ℝ × ℝ) := scaledGain (movingJointMixed rho (c p) p.2.1)
    (jointSeparation (c p)) (lift p)
  have hGain : ContDiffAt ℝ 3 gain p₀ := by
    have ht : ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ × ℝ => p.1) p₀ := contDiffAt_fst
    have h₁ : ContDiffAt ℝ 3 (fun p => sep p^2 + 4*(p.1^2*mix p)^2) p₀ := by fun_prop
    have h₂ : 0 < sep p₀^2 + 4*(p₀.1^2*mix p₀)^2 := by positivity
    have hS := h₁.sqrt h₂.ne'
    have hN := (contDiffAt_const (c := (2 : ℝ))).mul (hMix.pow 2)
    have hD := hS.add hSep
    exact hN.div hD (ne_of_gt (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hSepPos))
  exact ⟨(moving_profile_smooth hrho hr).sub
    ((by fun_prop : ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ × ℝ => p.1^2) p₀).mul hGain),
    hSep,hSepPos,hGain⟩

/-- The reduced moving-cap profile extends smoothly at zero scale. -/
theorem moving_joint_profile_extension :
    let readProfile (input : ℝ × ℝ × ℝ × ℝ × ℝ) :=
      let (rho, t, w, r, q) := input
      movingJointProfile rho (t,w,r,q)
    ∀ {rho r w q : ℝ}, rho ∈ Ioo 0 1 → r ≠ 0 →
    ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ × ℝ => readProfile (rho,p)) (0,w,r,q) ∧
    ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ × ℝ => jointSeparation (movingCap rho p) (p.1,p.2.2))
      (0,w,r,q) ∧ 0 < jointSeparation (movingCap rho (0,w,r,q)) (0,r,q) ∧
    readProfile (rho,0,w,r,q) = r^2*anchorScaleCoefficient rho 1 +
      (q-w)^2*radialCoefficient rho rho 1 + leadingGap rho 1/r^3 := by
  intro readProfile rho r w q hrho hr
  obtain ⟨hProfile,hSep,hSepPos,_⟩ := moving_joint_profile_smooth hrho hr (w := w) (q := q)
  exact ⟨hProfile,hSep,hSepPos,moving_joint_profile_zero hrho⟩

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile
