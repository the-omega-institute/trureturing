/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactJointDirection
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactJointDirection
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Actual Hessian excess controls both depth and direction error at moving-cap contact. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactNearMinimizer

/-! The joint depth and angular error near an attained moving-cap Hessian minimum. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactJointDirection

noncomputable section


private theorem directional_excess {A B Q E u v : ℝ}
    (hT : 0 < A - Q + E)
    (hRoot : E * (A - Q + E) = B ^ 2)
    (hUnit : u ^ 2 + v ^ 2 = 1) :
    let T := A - Q + E
    let s := Real.sqrt (B ^ 2 + T ^ 2)
    (A * u ^ 2 + 2 * B * u * v + Q * v ^ 2 - (Q - E)) =
      (T + E) * ((-B / s) * v - (T / s) * u) ^ 2 := by
  let T := A - Q + E
  let s := Real.sqrt (B ^ 2 + T ^ 2)
  change _ = (T + E) * ((-B / s) * v - (T / s) * u) ^ 2
  have hs : 0 < s := Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (sq_nonneg B) (sq_pos_of_pos hT))
  have hs_sq : s ^ 2 = B ^ 2 + T ^ 2 := Real.sq_sqrt (by positivity)
  calc
    A * u ^ 2 + 2 * B * u * v + Q * v ^ 2 - (Q - E) =
        (T * u + B * v) ^ 2 / T := by
      apply (eq_div_iff hT.ne').mpr
      dsimp only [T]
      linear_combination v ^ 2 * hRoot + (Q - E) * (A - Q + E) * hUnit
    _ = (T + E) * ((-B / s) * v - (T / s) * u) ^ 2 := by
      rw [show (-B / s) * v - (T / s) * u = -(T * u + B * v) / s by
        field_simp [hs.ne']
        ring, div_pow, neg_sq, hs_sq, ← hRoot]
      change _ = (T + E) * ((T * u + B * v) ^ 2 / (E * T + T ^ 2))
      rw [show E * T + T ^ 2 = (T + E) * T by ring]
      have hGE : T + E ≠ 0 := by
        intro h
        have hSq : s ^ 2 = (T + E) * T := by
          rw [hs_sq, ← hRoot]
          change E * T + T ^ 2 = _
          ring
        rw [h, zero_mul] at hSq
        exact (sq_pos_of_pos hs).ne' hSq
      field_simp [hT.ne', hGE]

private theorem transfer_direction_square {G G0 x y h δ : ℝ}
    (hG : |G - G0| ≤ δ) (hG0 : 0 ≤ G0)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hxy : |y - x| ≤ δ * h) :
    |G * y ^ 2 - G0 * x ^ 2| ≤ δ * (2 + 2 * G0) * (x ^ 2 + h ^ 2) := by
  have hdiff : (y - x) ^ 2 ≤ δ ^ 2 * h ^ 2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg (y - x)) hxy 2
    rwa [sq_abs, mul_pow] at hsq
  have hδsq : δ ^ 2 ≤ δ := by nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hδ1)]
  have hbound : (y - x) ^ 2 ≤ δ * h ^ 2 :=
    hdiff.trans (mul_le_mul_of_nonneg_right hδsq (sq_nonneg h))
  have hsmall : (y - x) ^ 2 ≤ h ^ 2 :=
    hbound.trans (mul_le_of_le_one_left (sq_nonneg h) hδ1)
  have hy : y ^ 2 ≤ 2 * (x ^ 2 + h ^ 2) := by
    nlinarith only [hsmall, sq_nonneg (2 * x - y)]
  have hcross : 2 * (|x| * |y - x|) ≤ δ * (x ^ 2 + h ^ 2) := by
    have hYoung : 2 * |x| * h ≤ x ^ 2 + h ^ 2 := by
      nlinarith only [sq_nonneg (|x| - h), sq_abs x]
    calc
      2 * (|x| * |y - x|) ≤ 2 * (|x| * (δ * h)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxy (abs_nonneg _)) (by norm_num)
      _ = δ * (2 * |x| * h) := by ring
      _ ≤ δ * (x ^ 2 + h ^ 2) := mul_le_mul_of_nonneg_left hYoung hδ
  have hTransport : |y ^ 2 - x ^ 2| ≤ 2 * δ * (x ^ 2 + h ^ 2) := by
    rw [show y ^ 2 - x ^ 2 = (y - x) ^ 2 + 2 * (x * (y - x)) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    nlinarith only [hcross, hbound, mul_nonneg hδ (sq_nonneg x)]
  rw [show G * y ^ 2 - G0 * x ^ 2 = (G - G0) * y ^ 2 + G0 * (y ^ 2 - x ^ 2) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul (G - G0) (y ^ 2), abs_of_nonneg (sq_nonneg y), abs_mul G0, abs_of_nonneg hG0]
  have hgap := (mul_le_mul_of_nonneg_right hG (sq_nonneg y)).trans
    (mul_le_mul_of_nonneg_left hy hδ)
  have hangle := mul_le_mul_of_nonneg_left hTransport hG0
  calc
    |G - G0| * y ^ 2 + G0 * |y ^ 2 - x ^ 2| ≤
        δ * (2 * (x ^ 2 + h ^ 2)) + G0 * (2 * δ * (x ^ 2 + h ^ 2)) := add_le_add hgap hangle
    _ = _ := by ring

private theorem direction_normalization_factor {t M T : ℝ} (hT : 0 < T) :
    let s := Real.sqrt ((t ^ 2 * M) ^ 2 + T ^ 2)
    (- (t ^ 2 * M) / s, T / s) =
      (0, 1) + t ^ 2 • (-M / s, -(t ^ 2 * M ^ 2) / (s * (s + T))) := by
  let s := Real.sqrt ((t ^ 2 * M) ^ 2 + T ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hT))
  have hsT := add_pos hs hT
  have hs_sq : s ^ 2 = (t ^ 2 * M) ^ 2 + T ^ 2 := Real.sq_sqrt (by positivity)
  change (-(t ^ 2 * M) / s, T / s) =
    (0 + t ^ 2 * (-M / s), 1 + t ^ 2 * (-(t ^ 2 * M ^ 2) / (s * (s + T))))
  congr 1
  · ring
  · field_simp [hs.ne', hsT.ne']
    linear_combination -hs_sq

open Filter Set Topology in
private theorem direction_correction_smooth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t M T : E → ℝ} {x : E}
    (ht : ContDiffAt ℝ 1 t x) (hM : ContDiffAt ℝ 1 M x)
    (hT : ContDiffAt ℝ 1 T x) (hTpos : 0 < T x) :
    let s (z : E) := Real.sqrt ((t z ^ 2 * M z) ^ 2 + T z ^ 2)
    ContDiffAt ℝ 1 (fun z => (-M z / s z, -(t z ^ 2 * M z ^ 2) / (s z * (s z + T z)))) x := by
  let s (z : E) := Real.sqrt ((t z ^ 2 * M z) ^ 2 + T z ^ 2)
  have hs0 : 0 < s x := Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hTpos))
  have hs : ContDiffAt ℝ 1 s x := by
    apply ContDiffAt.sqrt ((ht.pow 2 |>.mul hM |>.pow 2).add (hT.pow 2))
    exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hTpos)).ne'
  exact (hM.neg.div hs hs0.ne').prodMk
    (((ht.pow 2).mul (hM.pow 2)).neg.div (hs.mul (hs.add hT))
        (mul_ne_zero hs0.ne' (add_pos hs0 hTpos).ne'))

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactCurve JointDirectionReduction
open QuarticDepthInfima FixedCapWeakGap WeightedCappedLimit FixedCapAnchorRadial

open private outerScaledMixed outerScaledDiagonal from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction

open private movingScaledMixed from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile

private theorem moving_mixed_smooth {rho k : ℝ} (hρ : rho ∈ Ioo 0 1) (hk : k ≠ 0) :
    ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ × ℝ =>
      movingJointMixed rho (movingCap rho p) p.2.1 (p.1,p.2.2)) (0,k,k,k) := by
  let x₀ : ℝ × ℝ × ℝ × ℝ := (0,k,k,k)
  let c := movingCap rho
  let lift (p : ℝ × ℝ × ℝ × ℝ) := (p.1,p.2.2)
  let x := depths ∘ lift
  have hc : ContDiffAt ℝ 3 c x₀ := by
    unfold c movingCap
    fun_prop (disch := norm_num [x₀])
  have hc₀ : c x₀ = rho := by simp [c,movingCap,x₀]
  have hx : ContDiffAt ℝ 3 x x₀ := by unfold x lift depths; fun_prop
  have hx₀ : x x₀ = (1,1) := by simp [x,lift,depths,x₀]
  have hAnchor : ContDiffAt ℝ 3 (fun p => movingScaledMixed rho (c p)
      p.1 p.2.1 p.2.2.1 p.2.2.2) x₀ := by
    unfold movingScaledMixed
    fun_prop (disch := norm_num [x₀,hc₀,(sub_pos.mpr hρ.2).ne'])
  have hOuter (d : ℝ × ℝ) : ContDiffAt ℝ 3
      (fun p => outerScaledDiagonal (c p) d (lift p)) x₀ := by
    let R (p : ℝ × (ℝ × ℝ)) := regularizedHessian (outerResidue p.1) p.2 d
    have hR : ContDiffAt ℝ 3 R (rho,(1,1)) := (regularizedHessian_smooth_in_cap hρ d).1
    have hR' : ContDiffAt ℝ 3 R (c x₀,x x₀) := by rwa [hc₀,hx₀]
    have hComp := hR'.comp x₀ (hc.prodMk hx)
    exact hComp.div (by fun_prop) (pow_ne_zero _ hk)
  have hEq : (fun p => outerScaledMixed (c p) (lift p)) =
      (fun p => (outerScaledDiagonal (c p) (0,1) (lift p) -
        outerScaledDiagonal (c p) (1,0) (lift p))/2) := by
    funext p
    unfold outerScaledMixed outerScaledDiagonal
    ring
  have hOuterMixed : ContDiffAt ℝ 3 (fun p => outerScaledMixed (c p) (lift p)) x₀ := by
    rw [hEq]
    exact ((hOuter (0,1)).sub (hOuter (1,0))).div_const 2
  exact hAnchor.add hOuterMixed

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open SignedDirectionGain
open private direction_basis_image from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.GlobalDirectionGain
open private coordinateMixed from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
open private jointSeparation_exact scaledGain_factor from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction
open private moving_joint_mixed_exact moving_normalized_exact movingNormalized from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile

private def directionDet (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

private theorem directionDet_basis (a b u v : ℝ) :
    directionDet (a • meanDirection + b • gapDirection) (u • meanDirection + v • gapDirection) =
      a * v - b * u := by
  let s := Real.sqrt 2 / 2
  have hs : s ^ 2 = 1 / 2 := half_sqrt_two_sq
  change (a*s + b*(-s)) * (u*s + v*s) - (a*s + b*s) * (u*s + v*(-s)) = _
  linear_combination (2 * (a * v - b * u)) * hs

private theorem moving_pointwise_direction_excess {rho c t w r q : ℝ}
    (hc : c ∈ Ioo 0 1) (ht : 0 < t) (hw : 0 < 1-t*w) (hρ : rho < 1)
    (hContact : c*(1-t*w) = rho) (hRoot : anchorRadialNumerator rho = 0) (hr : 0 < r)
    (hx : depths (t,r,q) ∈ depthTriangle 1) (hPos : 0 < jointSeparation c (t,r,q))
    {d : ℝ × ℝ} (hd : euclideanSquare d = 1) :
    let H := lineHessian (normalizeCost 1 0 (t^5) c) (depths (t,r,q))
    let dStar := movingJointDirection rho c w (t,r,q)
    let G := Real.sqrt ((jointSeparation c (t,r,q))^2 +
      4*(t^2*movingJointMixed rho c w (t,r,q))^2)
    H d - H dStar = G * (directionDet dStar d)^2 := by
  intro H dStar G
  let B := coordinateMixed (normalizeCost 1 0 (t^5) c) (depths (t,r,q))
  let D := H meanDirection - H gapDirection
  let R := Real.sqrt (D^2 + 4*B^2)
  let E := 2*B^2/(R+D)
  let T := D+E
  let s := Real.sqrt (B^2+T^2)
  have hD : D = jointSeparation c (t,r,q) := jointSeparation_exact hc ht hr hx
  have hB : B = t^2*movingJointMixed rho c w (t,r,q) :=
    moving_joint_mixed_exact hc hRoot hContact ht hr hx
  have hR : R = G := by unfold R G; rw [hD,hB]
  have hDpos : 0 < D := hD.symm ▸ hPos
  have hRD : 0 < R+D := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hDpos
  have hR2 : R^2 = D^2 + 4*B^2 := Real.sq_sqrt (by positivity)
  have hE0 : 0 ≤ E := div_nonneg (by positivity) hRD.le
  have hE : E = (R-D)/2 := by
    apply (div_eq_iff hRD.ne').mpr
    nlinarith only [hR2]
  have hT : 0 < T := add_pos_of_pos_of_nonneg hDpos hE0
  have hRootE : E*(H meanDirection-H gapDirection+E) = B^2 := by
    change E*(D+E) = B^2
    rw [hE]
    nlinarith only [hR2]
  have hGap : T+E = G := by
    rw [← hR]
    change D+E+E = R
    linarith only [hE]
  have hGain : E = t^4*scaledGain (movingJointMixed rho c w) (jointSeparation c) (t,r,q) := by
    unfold E R
    rw [hB,hD]
    exact scaledGain_factor (t,r,q)
  have hStarEq : (-B / s) • meanDirection + (T / s) • gapDirection = dStar := by
    unfold dStar movingJointDirection s T
    dsimp only
    rw [hB,hD,hGain]
  have hMinValue : H dStar = H gapDirection - E := by
    obtain ⟨_,hValue,_⟩ :=
      reduced_moving_exact hc ht hw hρ hContact hRoot hr hx hPos
    change H dStar = _ at hValue
    rw [hValue]
    unfold reducedMovingProfile
    have hNorm := moving_normalized_exact hc ht hw hρ hContact hRoot hx
    change movingNormalized rho c t w r q =
      (H gapDirection - diagonalCurvature c (1-t*w))/t^2 at hNorm
    have hNorm' := (eq_div_iff (pow_ne_zero 2 ht.ne')).mp hNorm
    rw [hGain]
    linear_combination hNorm'
  have hdImage : d ∈ {p : ℝ × ℝ | euclideanSquare p = 1} := hd
  rw [← direction_basis_image] at hdImage
  obtain ⟨⟨u,v⟩,huv,rfl⟩ := hdImage
  have hUnit : u^2 + v^2 = 1 := huv
  have hBasis := recovery_basis_quadratic (w := t^5) ⟨hc.1.le,hc.2.le⟩ hx u v
  change H (u • meanDirection + v • gapDirection) =
    H meanDirection*u^2+2*B*u*v+H gapDirection*v^2 at hBasis
  rw [hBasis,hMinValue,← hStarEq,directionDet_basis]
  exact (directional_excess hT hRootE hUnit).trans (by rw [hGap])

private theorem moving_direction_drift {rho k : ℝ} (hρ : rho ∈ Ioo 0 1) (hk : k ≠ 0) :
    ∃ C ≥ (0:ℝ), ∃ R > (0:ℝ),
      ∀ p ∈ Metric.ball ((0,k) : ℝ × ℝ) R,
      ∀ z ∈ Metric.ball ((k,k) : ℝ × ℝ) R,
      ∀ z' ∈ Metric.ball ((k,k) : ℝ × ℝ) R,
      ∀ d : ℝ × ℝ, euclideanSquare d = 1 →
        let dir (x : ℝ × ℝ) := movingJointDirection rho (capAt rho p) p.2 (p.1,x)
        |directionDet (dir z) d - directionDet (dir z') d| ≤
          C * p.1^2 * dist z z' := by
  let o : ℝ × ℝ × ℝ × ℝ := (0,k,k,k)
  let lift (v : ℝ × ℝ × ℝ × ℝ) := (v.1,v.2.2)
  let S (v : ℝ × ℝ × ℝ × ℝ) := jointSeparation (movingCap rho v) (lift v)
  let M (v : ℝ × ℝ × ℝ × ℝ) := movingJointMixed rho (movingCap rho v) v.2.1 (lift v)
  let E (v : ℝ × ℝ × ℝ × ℝ) := scaledGain
    (movingJointMixed rho (movingCap rho v) v.2.1)
    (jointSeparation (movingCap rho v)) (lift v)
  let T (v : ℝ × ℝ × ℝ × ℝ) := S v + v.1^4 * E v
  let s (v : ℝ × ℝ × ℝ × ℝ) := Real.sqrt ((v.1^2*M v)^2+(T v)^2)
  let corr (v : ℝ × ℝ × ℝ × ℝ) :=
    (-M v/s v, -(v.1^2*(M v)^2)/(s v*(s v+T v)))
  obtain ⟨_,hS,hSpos,hE⟩ := moving_joint_profile_smooth (w := k) (q := k) hρ hk
  have hM : ContDiffAt ℝ 3 M o := moving_mixed_smooth hρ hk
  have hT : ContDiffAt ℝ 3 T o := hS.add ((contDiffAt_fst.pow 4).mul hE)
  have hTpos : 0 < T o := by simpa [T,o,S,lift] using hSpos
  have hTNear : ∀ᶠ v in 𝓝 o, 0 < T v := hT.continuousAt.eventually (Ioi_mem_nhds hTpos)
  have hCorr : ContDiffAt ℝ 1 corr o :=
    direction_correction_smooth contDiffAt_fst (hM.of_le (by norm_num))
      (hT.of_le (by norm_num)) hTpos
  obtain ⟨L,U,hU,hLip⟩ := hCorr.exists_lipschitzOnWith
  obtain ⟨R,hR,hBox⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hTNear)
  refine ⟨2*(L:ℝ),by positivity,R,hR,?_⟩
  intro p hp z hz z' hz' d hd dir
  let v : ℝ × ℝ × ℝ × ℝ := (p.1,p.2,z)
  let v' : ℝ × ℝ × ℝ × ℝ := (p.1,p.2,z')
  have onBox (x : ℝ × ℝ) (hx : x ∈ Metric.ball (k,k) R) :
      (p.1,p.2,x) ∈ U ∩ {v | 0 < T v} := by
    apply hBox
    rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq]
    rw [Metric.mem_ball,Prod.dist_eq] at hp
    exact max_lt ((le_max_left _ _).trans_lt hp) (max_lt
      ((le_max_right _ _).trans_lt hp) (Metric.mem_ball.mp hx))
  have hv := onBox z hz
  have hv' := onBox z' hz'
  have hDist : dist v v' = dist z z' := by simp [v,v',Prod.dist_eq, dist_nonneg]
  have hDelta := hLip.dist_le_mul v hv.1 v' hv'.1
  rw [hDist,Prod.dist_eq,Real.dist_eq,Real.dist_eq] at hDelta
  have hA := (le_max_left _ _).trans hDelta
  have hB := (le_max_right _ _).trans hDelta
  have hdImage : d ∈ {x : ℝ × ℝ | euclideanSquare x = 1} := hd
  rw [← direction_basis_image] at hdImage
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := hdImage
  have hab' : a^2+b^2 = 1 := hab
  have ha : |a| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by
    rw [sq_abs]
    nlinarith only [hab', sq_nonneg b])
  have hb : |b| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by
    rw [sq_abs]
    nlinarith only [hab', sq_nonneg a])
  have hCoord (x : ℝ × ℝ) (hx : 0 < T (p.1,p.2,x)) :
      dir x = (p.1^2*(corr (p.1,p.2,x)).1) • meanDirection +
        (1+p.1^2*(corr (p.1,p.2,x)).2) • gapDirection := by
    have h := direction_normalization_factor (t := p.1) (M := M (p.1,p.2,x)) hx
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change -(p.1^2*M (p.1,p.2,x))/s (p.1,p.2,x) = 0 +
      p.1^2*(corr (p.1,p.2,x)).1 at h₁
    change T (p.1,p.2,x)/s (p.1,p.2,x) = 1 +
      p.1^2*(corr (p.1,p.2,x)).2 at h₂
    rw [zero_add] at h₁
    change (-(p.1^2*M (p.1,p.2,x))/s (p.1,p.2,x)) • meanDirection +
      (T (p.1,p.2,x)/s (p.1,p.2,x)) • gapDirection = _
    rw [h₁,h₂]
  rw [hCoord z hv.2,hCoord z' hv'.2,directionDet_basis,directionDet_basis]
  change |(p.1^2*(corr v).1*b-(1+p.1^2*(corr v).2)*a) -
    (p.1^2*(corr v').1*b-(1+p.1^2*(corr v').2)*a)| ≤ _
  rw [show (p.1^2*(corr v).1*b-(1+p.1^2*(corr v).2)*a) -
      (p.1^2*(corr v').1*b-(1+p.1^2*(corr v').2)*a) =
      p.1^2*(((corr v).1-(corr v').1)*b-((corr v).2-(corr v').2)*a) by ring,
    abs_mul,abs_of_nonneg (sq_nonneg p.1)]
  have hsub : |((corr v).1-(corr v').1)*b-((corr v).2-(corr v').2)*a| ≤
      |((corr v).1-(corr v').1)*b|+|((corr v).2-(corr v').2)*a|  := by
    simpa only [sub_eq_add_neg, abs_neg] using
      (abs_add_le (((corr v).1-(corr v').1)*b) (-(((corr v).2-(corr v').2)*a)))
  have hLeft : |((corr v).1-(corr v').1)*b| ≤ (L:ℝ)*dist z z' := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans hA
  have hRight : |((corr v).2-(corr v').2)*a| ≤ (L:ℝ)*dist z z' := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ha).trans hB
  calc
    _ ≤ p.1^2*((L:ℝ)*dist z z'+(L:ℝ)*dist z z') :=
      mul_le_mul_of_nonneg_left (hsub.trans (add_le_add hLeft hRight)) (sq_nonneg _)
    _ = _ := by ring

private theorem moving_direction_remainder {rho k : ℝ} (hρ : rho ∈ Ioo 0 1) (hk : k ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    let G0 := jointSeparation rho (0,k,k)
    ∃ R > 0,
      ∀ p ∈ Metric.ball ((0,k) : ℝ × ℝ) R, 0 < p.1 →
      ∀ z ∈ Metric.ball ((k,k) : ℝ × ℝ) R,
      ∀ z' ∈ Metric.ball ((k,k) : ℝ × ℝ) R,
      ∀ d : ℝ × ℝ, euclideanSquare d = 1 →
        let dir (x : ℝ × ℝ) := movingJointDirection rho (capAt rho p) p.2 (p.1,x)
        let G := Real.sqrt ((jointSeparation (capAt rho p) (p.1,z))^2 +
          4*(p.1^2*movingJointMixed rho (capAt rho p) p.2 (p.1,z))^2)
        |G*(directionDet (dir z) d/p.1)^2 - G0*(directionDet (dir z') d/p.1)^2| ≤
          η*((z.1-z'.1)^2+(z.2-z'.2)^2+(directionDet (dir z') d/p.1)^2) := by
  intro G0
  let o : ℝ × ℝ × ℝ × ℝ := (0,k,k,k)
  let S (v : ℝ × ℝ × ℝ × ℝ) := jointSeparation (movingCap rho v) (v.1,v.2.2)
  let M (v : ℝ × ℝ × ℝ × ℝ) := movingJointMixed rho (movingCap rho v) v.2.1 (v.1,v.2.2)
  let G (v : ℝ × ℝ × ℝ × ℝ) := Real.sqrt ((S v)^2 + 4*(v.1^2*M v)^2)
  obtain ⟨_,hS,hSpos,_⟩ := moving_joint_profile_smooth (w := k) (q := k) hρ hk
  have hS0 : S o = G0 := by simp [S,G0,o,movingCap]
  have hG0 : 0 < G0 := hS0 ▸ (show 0 < S o from hSpos)
  have hS' : ContinuousAt S o := hS.continuousAt
  have hM : ContinuousAt M o := (moving_mixed_smooth hρ hk).continuousAt
  have hGc : ContinuousAt G o := by
    unfold G
    fun_prop
  have hGAt : G o = G0 := by
    dsimp only [G]
    have hZero : o.1 = 0 := rfl
    simp [hZero, hS0, Real.sqrt_sq hG0.le]
  let δ := min 1 (η/(2+2*G0))
  have hDen : 0 < 2+2*G0 := by positivity
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hη hDen)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hηBound : δ*(2+2*G0) ≤ η := (le_div_iff₀ hDen).mp (min_le_right _ _)
  have hGapNear : ∀ᶠ v in 𝓝 o, |G v-G0| < δ :=
    (show ContinuousAt (fun v => |G v-G0|) o from (hGc.sub continuousAt_const).abs).eventually
      (Iio_mem_nhds (by simpa [hGAt] using hδ))
  obtain ⟨R₁,hR₁,hGapBall⟩ := Metric.eventually_nhds_iff_ball.mp hGapNear
  obtain ⟨C,hC,R₂,hR₂,hDrift⟩ := moving_direction_drift hρ hk
  let R := min R₁ (min R₂ (δ/(C+1)))
  have hR : 0 < R := lt_min hR₁ (lt_min hR₂ (div_pos hδ (by positivity)))
  refine ⟨R,hR,?_⟩
  intro p hp ht z hz z' hz' d hd dir Gp
  have inBall₁ : (p.1,p.2,z) ∈ Metric.ball o R₁ := by
    apply Metric.mem_ball.mpr
    have hpd := Metric.mem_ball.mp hp
    rw [Prod.dist_eq] at hpd
    rw [Prod.dist_eq,Prod.dist_eq]
    exact (max_lt ((le_max_left _ _).trans_lt hpd) (max_lt
      ((le_max_right _ _).trans_lt hpd) (Metric.mem_ball.mp hz))).trans_le (min_le_left _ _)
  have hRp : R ≤ R₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hSmallT : p.1 ≤ δ/(C+1) := by
    have hpd := Metric.mem_ball.mp hp
    rw [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos ht] at hpd
    exact ((le_max_left _ _).trans hpd.le).trans
      ((min_le_right _ _).trans (min_le_right _ _))
  have hCt : C*p.1 ≤ δ := by
    have h := (le_div_iff₀ (by positivity : 0 < C+1)).mp hSmallT
    nlinarith only [h, ht.le]
  let a := directionDet (dir z') d
  let b := directionDet (dir z) d
  let err := (z.1-z'.1)^2+(z.2-z'.2)^2
  have hErr : 0 ≤ err := by dsimp [err]; positivity
  have hDist : dist z z' ≤ Real.sqrt err := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    apply max_le
    · apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [sq_abs,Real.sq_sqrt hErr]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [sq_abs,Real.sq_sqrt hErr]
      exact le_add_of_nonneg_left (sq_nonneg _)
  have hDelta : |b/p.1-a/p.1| ≤ δ*Real.sqrt err := by
    have hDrift' := hDrift p (Metric.ball_subset_ball hRp hp)
      z (Metric.ball_subset_ball hRp hz) z' (Metric.ball_subset_ball hRp hz') d hd
    change |b-a| ≤ C*p.1^2*dist z z' at hDrift'
    rw [← sub_div,abs_div,abs_of_pos ht]
    apply (div_le_iff₀ ht).mpr
    calc
      _ ≤ C*p.1^2*dist z z' := hDrift'
      _ = p.1*(C*p.1*dist z z') := by ring
      _ ≤ p.1*(δ*Real.sqrt err) := mul_le_mul_of_nonneg_left
        (mul_le_mul hCt hDist dist_nonneg hδ.le) ht.le
      _ = _ := by ring
  have hGap : |Gp-G0| ≤ δ := (hGapBall (p.1,p.2,z) inBall₁).le
  have hTrans := transfer_direction_square hGap hG0.le hδ.le hδ1 hDelta
  rw [Real.sq_sqrt hErr] at hTrans
  exact hTrans.trans (by
    rw [add_comm err]
    exact mul_le_mul_of_nonneg_right hηBound (add_nonneg (sq_nonneg _) hErr))

open MovingCapWeakGap.ContactNearMinimizer
open MovingCapWeakGap.ContactDeficit
open private moving_cap_exact_depth_error from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactNearMinimizer

set_option maxHeartbeats 1200000 in
/-- At the same positive scale and cap, the normalized Hessian excess has a depth
Taylor term and a spectral penalty for the angle to the attained minimizing line. -/
theorem moving_cap_joint_depth_direction_error :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (c, w, x, d) := input
      lineHessian (normalizeCost 1 0 w c) x d
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*leadingGap rho 1/(2*A))^((5 : ℝ)⁻¹)
    let G0 := jointSeparation rho (0,k,k)
    let H (p : ℝ × ℝ) (sample : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,sample.1,sample.2)
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∀ η > 0, ∃ R > 0, ∃ α > 0, ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
      ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
        let x := scaledDepth p.1 y.1
        let μ := (movingGradient rho (p,x)).2
        let depthErr (z : ℝ × ℝ) := (z.1-x.1)^2+(z.2-x.2)^2
        let directionErr (d : ℝ × ℝ) := (directionDet y.2 d / p.1)^2
        let model (z d : ℝ × ℝ) :=
          μ*(z.2-z.1)+5*A*(z.1-x.1)^2+D*(z.2-x.2)^2+G0*directionErr d
        let errorBound (z d : ℝ × ℝ) := η*(depthErr z+directionErr d)
        0 ≤ μ ∧ μ*(x.1-x.2) = 0 ∧
        (∀ z ∈ Metric.ball (k,k) R, z.1 ≤ z.2 →
          ∀ d, euclideanSquare d = 1 →
          (depths (p.1,z),d) ∈ cappedUnitDirections ∧
          |(H p (depths (p.1,z),d)-Q p)/p.1^2 - model z d| ≤ errorBound z d) ∧
        (∀ sample ∈ cappedUnitDirections, H p sample < Q p + α*p.1^2 →
          let z := scaledDepth p.1 sample.1
          z ∈ Metric.ball (k,k) R ∧
          |(H p sample-Q p)/p.1^2 - model z sample.2| ≤ errorBound z sample.2) := by
  intro readH rho hRoot A D k G0 H Q η hη
  have hHalf : 0 < η/2 := by positivity
  obtain ⟨hρ,_,_,_,hk,_⟩ := moving_stationary_branch hRoot (k := k) rfl
  obtain ⟨S,hS,hTaylor⟩ := moving_cap_exact_depth_error hRoot (η/2) hHalf
  obtain ⟨T,hT,hDir⟩ := moving_direction_remainder hρ hk.ne' hHalf
  let o : (ℝ × ℝ) × (ℝ × ℝ) := ((0,k),(k,k))
  let lift (v : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ × ℝ × ℝ := (v.1.1,v.1.2,v.2)
  let sep (v : (ℝ × ℝ) × (ℝ × ℝ)) := jointSeparation (capAt rho v.1) (v.1.1,v.2)
  obtain ⟨_,hSepC,hSepPos,_⟩ := moving_joint_profile_extension (w := k) (q := k) hρ hk.ne'
  have hLift : ContinuousAt lift o := by unfold lift; fun_prop
  have hSep : ContinuousAt sep o :=
    (show ContinuousAt ((fun p : ℝ × ℝ × ℝ × ℝ => jointSeparation (movingCap rho p)
      (p.1,p.2.2)) ∘ lift) o from hSepC.continuousAt.comp_of_eq hLift rfl)
  have hGeom : ∀ᶠ v : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 o,
      0 < v.2.1 ∧ v.1.1*(v.2.1+v.2.2) < 1 := by
    have h : ContinuousAt (fun v : (ℝ × ℝ) × (ℝ × ℝ) => v.1.1*(v.2.1+v.2.2)) o :=
      by fun_prop
    exact ((continuous_fst.comp continuous_snd).continuousAt.eventually (Ioi_mem_nhds hk)).and
      (h.eventually (Iio_mem_nhds (show o.1.1*(o.2.1+o.2.2)<1 by simp [o])))
  obtain ⟨U,hU,hBox⟩ := Metric.eventually_nhds_iff_ball.mp
    (hGeom.and (hSep.eventually (Ioi_mem_nhds (show 0 < sep o from hSepPos))))
  let R := min S (min T U)
  have hR : 0 < R := lt_min hS (lt_min hT hU)
  have hRS : R ≤ S := min_le_left _ _
  have hRT : R ≤ T := (min_le_right _ _).trans (min_le_left _ _)
  have hRU : R ≤ U := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨α,hα,hLoc⟩ := moving_sublevels_localize_proportional hRoot R hR
  refine ⟨R,hR,α,hα,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0,k) hR,capAt_admissible (k := k) hρ,hTaylor,hLoc]
    with p hp hCap hTaylorP hLocP
  intro ht
  obtain ⟨y,hy,hyQ,hμ,hComp,hDepth⟩ := hTaylorP ht
  let x := scaledDepth p.1 y.1
  let dir (z : ℝ × ℝ) := movingJointDirection rho (capAt rho p) p.2 (p.1,z)
  have hx : x ∈ Metric.ball (k,k) R :=
    hLocP ht y hy (by rw [hyQ]; exact lt_add_of_pos_right _ (mul_pos hα (sq_pos_of_pos ht)))
  have hxFeas : x.1 ≤ x.2 := scaledDepth_feasible ht hy.1
  have hProd : capAt rho p*(1-p.1*p.2) = rho := div_mul_cancel₀ _ hCap.2.ne'
  have hGeometry (z : ℝ × ℝ) (hz : z ∈ Metric.ball (k,k) R) (hFeas : z.1 ≤ z.2) :
      0 < z.1 ∧ depths (p.1,z) ∈ depthTriangle 1 ∧
        0 < jointSeparation (capAt rho p) (p.1,z) := by
    have h := hBox (p,z) (by
      rw [Metric.mem_ball,Prod.dist_eq]
      exact max_lt ((Metric.mem_ball.mp hp).trans_le hRU) ((Metric.mem_ball.mp hz).trans_le hRU))
    exact ⟨h.1.1,depthTriangle_of_scaled ht h.1.1 hFeas h.1.2,h.2⟩
  obtain ⟨hxPos,hxTriangle,hxSep⟩ := hGeometry x hx hxFeas
  obtain ⟨hDirXUnit,hDirXVal,hDirXMin⟩ := reduced_moving_exact hCap.1 ht hCap.2 hρ.2
    hProd hRoot hxPos hxTriangle hxSep
  have hxInv : depths (p.1,x) = y.1 := scaledDepth_inverse ht.ne' _
  have hDirXQ : H p (depths (p.1,x),dir x) = Q p := by
    apply le_antisymm
    · have hCompare := (hDirXMin y.2 hy.2).1
      change H p (depths (p.1,x),dir x) = _ at hDirXVal
      rw [← hDirXVal] at hCompare
      change H p (depths (p.1,x),dir x) ≤ H p (depths (p.1,x),y.2) at hCompare
      rw [hxInv,Prod.mk.eta] at hCompare
      rw [hxInv]
      exact hCompare.trans_eq hyQ
    · exact csInf_le (hessian_bddBelow hRoot hCap.1 ht)
        ⟨_,⟨hxTriangle,hDirXUnit⟩,rfl⟩
  have hxSign : y.2 = dir x ∨ y.2 = -dir x := by
    apply (hDirXMin y.2 hy.2).2.mp
    change H p (depths (p.1,x),dir x) = _ at hDirXVal
    rw [← hDirXVal,hDirXQ]
    change H p (depths (p.1,x),y.2) = Q p
    simpa only [hxInv,Prod.mk.eta] using hyQ
  have hSign (d : ℝ × ℝ) : (directionDet y.2 d/p.1)^2 = (directionDet (dir x) d/p.1)^2 := by
    rcases hxSign with hxEq | hxEq
    · rw [hxEq]
    · rw [hxEq]
      have hDet : directionDet (-dir x) d = -directionDet (dir x) d := by
        unfold directionDet
        change -(dir x).1*d.2 - -(dir x).2*d.1 = -((dir x).1*d.2 - (dir x).2*d.1)
        ring
      rw [hDet,neg_div,neg_sq]
  let mu := (movingGradient rho (p,x)).2
  have hPointwise (z : ℝ × ℝ) (hz : z ∈ Metric.ball (k,k) R) (hzFeas : z.1 ≤ z.2)
      (d : ℝ × ℝ) (hd : euclideanSquare d = 1) :
      (depths (p.1,z),d) ∈ cappedUnitDirections ∧
      |(H p (depths (p.1,z),d)-Q p)/p.1^2 -
        (mu*(z.2-z.1)+5*A*(z.1-x.1)^2+D*(z.2-x.2)^2+G0*(directionDet y.2 d/p.1)^2)| ≤
        η*((z.1-x.1)^2+(z.2-x.2)^2+(directionDet y.2 d/p.1)^2) := by
    obtain ⟨hzPos,hzTriangle,hzSep⟩ := hGeometry z hz hzFeas
    refine ⟨⟨hzTriangle,hd⟩,?_⟩
    obtain ⟨hDirUnit,hDirVal,hDirMin⟩ := reduced_moving_exact hCap.1 ht hCap.2 hρ.2
      hProd hRoot hzPos hzTriangle hzSep
    obtain ⟨dBest,hdBest,hdMin,hDepthBound⟩ :=
      hDepth z (Metric.ball_subset_ball hRS hz) hzFeas
    have hIdent : H p (depths (p.1,z),dBest) = H p (depths (p.1,z),dir z) := by
      apply le_antisymm (hdMin _ ⟨hzTriangle,hDirUnit⟩)
      have hCompare := (hDirMin dBest hdBest.2).1
      change H p (depths (p.1,z),dir z) = _ at hDirVal
      rw [← hDirVal] at hCompare
      exact hCompare
    change |(H p (depths (p.1,z),dBest)-Q p)/p.1^2 - mu*(z.2-z.1) -
      (5*A*(z.1-x.1)^2+D*(z.2-x.2)^2)| ≤ (η/2)*((z.1-x.1)^2+(z.2-x.2)^2)
      at hDepthBound
    rw [hIdent] at hDepthBound
    have hTransport := hDir p (Metric.ball_subset_ball hRT hp) ht
      z (Metric.ball_subset_ball hRT hz) x (Metric.ball_subset_ball hRT hx) d hd
    let G := Real.sqrt ((jointSeparation (capAt rho p) (p.1,z))^2 +
      4*(p.1^2*movingJointMixed rho (capAt rho p) p.2 (p.1,z))^2)
    have hExact := moving_pointwise_direction_excess hCap.1 ht hCap.2 hρ.2
      hProd hRoot hzPos hzTriangle hzSep hd
    change H p (depths (p.1,z),d) - H p (depths (p.1,z),dir z) =
      G * (directionDet (dir z) d)^2 at hExact
    have hEnergy :
        (H p (depths (p.1,z),d)-Q p)/p.1^2 =
        (H p (depths (p.1,z),dir z)-Q p)/p.1^2 + G*(directionDet (dir z) d/p.1)^2 := by
      rw [div_pow,← mul_div_assoc,← add_div,← hExact]
      congr 1
      ring
    rw [hEnergy,hSign d]
    let E := (z.1-x.1)^2+(z.2-x.2)^2
    let L := mu*(z.2-z.1)+5*A*(z.1-x.1)^2+D*(z.2-x.2)^2
    let B := (directionDet (dir x) d/p.1)^2
    have hDepthBound' : |(H p (depths (p.1,z),dir z)-Q p)/p.1^2 - L| ≤ η/2*E := by
      convert hDepthBound using 2
      dsimp [E,L]
      ring
    have hTransport' : |G*(directionDet (dir z) d/p.1)^2-G0*B| ≤ η/2*(E+B) := hTransport
    change |(H p (depths (p.1,z),dir z)-Q p)/p.1^2 +
      G*(directionDet (dir z) d/p.1)^2 - (L+G0*B)| ≤ η*(E+B)
    rw [show (H p (depths (p.1,z),dir z)-Q p)/p.1^2 +
      G*(directionDet (dir z) d/p.1)^2 - (L+G0*B) =
      ((H p (depths (p.1,z),dir z)-Q p)/p.1^2-L)+(G*(directionDet (dir z) d/p.1)^2-G0*B) by ring]
    apply (abs_add_le _ _).trans
    have hSum := add_le_add hDepthBound' hTransport'
    have hB : 0 ≤ B := sq_nonneg _
    exact hSum.trans (by nlinarith only [mul_nonneg hHalf.le hB])
  refine ⟨y,hy,hyQ,hμ,hComp,hPointwise,?_⟩
  · intro sample hs hsNear
    let z := scaledDepth p.1 sample.1
    have hz := hLocP ht sample hs hsNear
    have hzFeas := scaledDepth_feasible ht hs.1
    have hInv : depths (p.1,z) = sample.1 := scaledDepth_inverse ht.ne' _
    refine ⟨hz,?_⟩
    have h := (hPointwise z hz hzFeas sample.2 hs.2).2
    rw [hInv] at h
    simpa only [Prod.mk.eta] using h

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactJointDirection
