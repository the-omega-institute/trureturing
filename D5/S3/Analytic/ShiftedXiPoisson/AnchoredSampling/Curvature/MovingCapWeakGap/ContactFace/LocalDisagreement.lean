/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/LocalDisagreement
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/LocalDisagreement
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Positive reflected disagreement in every depth neighborhood of the optimized upper-face minimum. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.AngularThreshold
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchVariableGeometry

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.LocalDisagreement

noncomputable section

open Set Filter Topology MeasureTheory
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction WeightedCappedLimit
open QuarticDepthInfima ContactProfile ContactCurve ContactSublevelVolume ContactSignedDensity
open ContactBranchDisagreementVolume ContactBranchVariableGeometry ReflectedQuadraticSlice

private theorem strict_reflection_bracket {a G M t b : ℝ} (ha : a < 0)
    (hG : 0 < G) (hb : |t*b| < 1)
    (hBelow : G*b^2+2*t*b*Real.sqrt (1-(t*b)^2)*M < a) :
    |t*b| < 1 ∧ G*b^2+2*t*b*Real.sqrt (1-(t*b)^2)*M < a ∧
      a < G*b^2-2*t*b*Real.sqrt (1-(t*b)^2)*M := by
  refine ⟨hb,hBelow,?_⟩
  linarith only [hBelow,ha,mul_nonneg hG.le (sq_nonneg b)]

private theorem moving_face_interior {t r η : ℝ}
    (ht : 0 < t) (hr : 0 < r)
    (hη : 0 < η) (hηsmall : t*η < 1-t*(r+r)) :
    depths (t,r,r+η) ∈ depthTriangle 1 ∧ (depths (t,r,r+η)).2 < 1 := by
  have hRepr : depths (t,r,r+η) = (1-t*(r+r+η),1-t*η) := by
    apply Prod.ext <;> dsimp [depths] <;> ring
  rw [hRepr]
  refine ⟨⟨by nlinarith only [hηsmall],?_,?_⟩,?_⟩
  · change 1-t*(r+r+η) < 1-t*η
    nlinarith only [mul_pos ht hr]
  · change 1-t*η ≤ 1
    linarith only [mul_pos ht hη]
  · change 1-t*η < 1
    linarith only [mul_pos ht hη]

private theorem local_volume_of_face_bracket
    {t r b : ℝ} {S : Set ((ℝ × ℝ) × ℝ)}
    (ht : 0 < t) (hr : 0 < r) (hFace : t*(r+r) < 1)
    (hBracket : ∀ᶠ p : (ℝ × ℝ) × ℝ in 𝓝 ((r,r),b),
      depths (t,p.1) ∈ depthTriangle 1 → p ∈ S)
    {ε : ℝ} (hε : 0 < ε) :
    0 < (volume : Measure ((ℝ × ℝ) × ℝ)) (S ∩ {p | ‖p.1-(r,r)‖ < ε}) := by
  let p₀ : (ℝ × ℝ) × ℝ := ((r,r),b)
  let move (η : ℝ) : (ℝ × ℝ) × ℝ := ((r,r+η),b)
  have hDepth : Continuous (fun p : (ℝ × ℝ) × ℝ => ‖p.1-((r,r) : ℝ × ℝ)‖) := by fun_prop
  have hNear : ∀ᶠ p : (ℝ × ℝ) × ℝ in 𝓝 p₀, ‖p.1-(r,r)‖ < ε := by
    apply hDepth.continuousAt.eventually_lt continuousAt_const
    simpa [p₀] using hε
  obtain ⟨R,hR,hBall⟩ := Metric.eventually_nhds_iff_ball.mp (hBracket.and hNear)
  have hMove : Tendsto move (𝓝[>] 0) (𝓝 p₀) := by
    have hc : Continuous move := by unfold move; fun_prop
    have hv : move 0 = p₀ := by simp [move,p₀]
    rw [← hv]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hSmall : ∀ᶠ η : ℝ in 𝓝[>] 0, t*η < 1-t*(r+r) := by
    exact nhdsWithin_le_nhds (continuousAt_const.mul continuousAt_id |>.eventually_lt
      continuousAt_const (show t*0 < 1-t*(r+r) by simpa using sub_pos.mpr hFace))
  have hPositive : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  obtain ⟨η,hη,hIn,hTiny⟩ := (hPositive.and
    ((hMove.eventually (Metric.ball_mem_nhds p₀ hR)).and hSmall)).exists
  obtain ⟨hz,hUpper⟩ := moving_face_interior ht hr hη hTiny
  let p₁ := move η
  let restore (p : (ℝ × ℝ) × ℝ) := depths (t,p.1)
  have hC : Continuous restore := by unfold restore depths; fun_prop
  have hLeft := hC.continuousAt.fst.eventually (Ioi_mem_nhds
    (show 0 < (restore p₁).1 from hz.1))
  have hOrder := hC.continuousAt.fst.eventually_lt hC.continuousAt.snd
    (show (restore p₁).1 < (restore p₁).2 from hz.2.1)
  have hRight := hC.continuousAt.snd.eventually (Iio_mem_nhds
    (show (restore p₁).2 < 1 from hUpper))
  have hIn₁ : ∀ᶠ p : (ℝ × ℝ) × ℝ in 𝓝 p₁, p ∈ Metric.ball p₀ R :=
    Metric.isOpen_ball.mem_nhds hIn
  apply Measure.measure_pos_of_mem_nhds volume (x := p₁)
  filter_upwards [hIn₁,hLeft,hOrder,hRight] with p hp hl ho hu
  have hh := hBall p hp
  exact ⟨hh.1 ⟨hl,ho,hu.le⟩,hh.2⟩


private theorem exists_strict_reflected_slice {G M t a u v : ℝ}
    (ht : 0 < t) (hG : 0 < G) (ha : a < 0)
    (hUnit : u^2+v^2 = 1)
    (hWitness : G*(v/t)^2+2*M*u*v < a) :
    ∃ b : ℝ, |t*b| < 1 ∧ G*b^2+2*t*b*Real.sqrt (1-(t*b)^2)*M < a ∧
      a < G*b^2-2*t*b*Real.sqrt (1-(t*b)^2)*M := by
  have hu₀ : u ≠ 0 := by
    intro h
    rw [h] at hWitness
    nlinarith only [hWitness,ha,mul_nonneg hG.le (sq_nonneg (v/t))]
  let s : ℝ := if 0 < u then 1 else -1
  have hs : s^2 = 1 := by dsimp [s]; split <;> norm_num
  have hu : 0 < s*u := by
    dsimp [s]
    split
    · simpa using ‹0 < u›
    · have h := lt_of_le_of_ne (le_of_not_gt ‹¬ 0 < u›) hu₀
      simpa using h
  let b := s*v/t
  have htb : t*b = s*v := by dsimp [b]; field_simp [ht.ne']
  have hv₂ : (t*b)^2 = v^2 := by rw [htb,mul_pow,hs,one_mul]
  have hb : |t*b| < 1 := by
    apply (sq_lt_sq₀ (abs_nonneg _) zero_le_one).1
    rw [sq_abs,hv₂]
    nlinarith only [hUnit,sq_pos_of_ne_zero hu₀]
  have hRoot : Real.sqrt (1-(t*b)^2) = s*u := by
    rw [hv₂, show 1-v^2 = (s*u)^2 by rw [mul_pow,hs,one_mul]; linarith only [hUnit],
      Real.sqrt_sq_eq_abs,abs_of_pos hu]
  have hb₂ : b^2 = (v/t)^2 := by dsimp [b]; rw [div_pow,mul_pow,hs,one_mul,div_pow]
  have hBelow : G*b^2+2*t*b*Real.sqrt (1-(t*b)^2)*M < a := by
    rw [hb₂,hRoot,show 2*t*b = 2*(t*b) by ring,htb]
    have hEq : 2*(s*v)*(s*u)*M = 2*M*u*v := by linear_combination 2*M*u*v*hs
    rwa [hEq]
  exact ⟨b,strict_reflection_bracket ha hG hb hBelow⟩


private theorem local_reflected_volume {rho t w r b ε : ℝ} {x : ℝ × ℝ}
    (hRho : rho ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0)
    (ht : 0 < t) (hCap : capAt rho (t,w) ∈ Ioo 0 1) (hDen : 0 < 1-t*w)
    (hxR : 0 < x.1) (hx : depths (t,x) ∈ depthTriangle 1) (hxSep : 0 < capSep rho (t,w,x))
    (hr : 0 < r) (hFace : t*(r+r) < 1)
    (hSep : ∀ᶠ z : ℝ × ℝ in 𝓝 (r,r), 0 < capSep rho (t,w,z))
    {α : ℝ} (hε : 0 < ε) :
    let E (z : ℝ × ℝ) := normalizedReferenceExcess rho w (t,x,z)
    let G (z : ℝ × ℝ) := rotatedSeparation rho w (t,x,z)
    let M (z : ℝ × ℝ) := scaledRotatedMixed rho w (t,x,z)
    let H := contactHessian rho (t,w)
    let d := movingJointDirection rho (capAt rho (t,w)) w (t,x)
    let gate := contactSamples H d (H (depths (t,x),d)+α*t^2)
    let plus := branchGate t (fun b => Real.arcsin (t*b)) gate
    let minus := branchGate t (fun b => Real.pi-Real.arcsin (t*b)) gate
    let p₀ : ℝ × ℝ := (r,r)
    ContinuousAt E p₀ → ContinuousAt G p₀ → ContinuousAt M p₀ →
    |t*b| < 1 →
    G p₀*b^2+2*t*b*Real.sqrt (1-(t*b)^2)*M p₀ < α-E p₀ →
    α-E p₀ < G p₀*b^2-2*t*b*Real.sqrt (1-(t*b)^2)*M p₀ →
    0 < (volume : Measure ((ℝ × ℝ) × ℝ))
      (((plus \ minus) ∪ (minus \ plus)) ∩ {p | ‖p.1-p₀‖ < ε}) := by
  intro E G M H d gate plus minus p₀ hEc hGc hMc hb hlo hhi
  let p : (ℝ × ℝ) × ℝ := (p₀,b)
  let odd (q : (ℝ × ℝ) × ℝ) := 2*t*q.2*Real.sqrt (1-(t*q.2)^2)*M q.1
  let a (q : (ℝ × ℝ) × ℝ) := α-E q.1
  let diag (q : (ℝ × ℝ) × ℝ) := G q.1*q.2^2
  have hFst : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => q.1) p := continuous_fst.continuousAt
  have hOdd : ContinuousAt odd p := by
    have hM : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => M q.1) p :=
      hMc.comp_of_eq hFst rfl
    unfold odd
    fun_prop
  have hA : ContinuousAt a p := continuousAt_const.sub (hEc.comp_of_eq hFst rfl)
  have hDiag : ContinuousAt diag p :=
    (hGc.comp_of_eq hFst rfl).mul (continuous_snd.continuousAt.pow 2)
  have hB : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => |t*q.2|) p := by fun_prop
  have hR : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => q.1.1) p := by fun_prop
  apply local_volume_of_face_bracket (b := b) ht hr hFace _ hε
  filter_upwards [hB.eventually (Iio_mem_nhds hb),
    (hDiag.add hOdd).eventually_lt hA (show (diag+odd) p < a p from hlo),
    hA.eventually_lt (hDiag.sub hOdd) (show a p < (diag-odd) p from hhi),
    continuous_fst.continuousAt (x := p) |>.eventually hSep,
    hR.eventually (Ioi_mem_nhds hr)] with y hyB hyLo hyHi hySep hyR hyDepth
  have hRaw := raw_slice_matches_quadratic (rho := rho) (k := w) (ε := α)
    (x := x) (z := y.1) hRho hRoot ht hCap hDen hxR hyR hx hyDepth hxSep hySep
  have hMem : y.2 ∈ quadraticSliceDisagreement (a y) (G y.1) (M y.1) t := by
    exact Or.inl ⟨⟨hyB,hyLo⟩,fun hm => (not_lt_of_ge hyHi.le) hm.2⟩
  have hBound : y.2 ∈ (fun b => (y.1,b)) ⁻¹' ((plus \ minus) ∪ (minus \ plus)) := by
    rw [hRaw]
    exact hMem
  exact hBound


open SignedDirectionGain GlobalDirectionGain

private theorem exact_sample_bracket {rho t w α : ℝ} {x z : ℝ × ℝ}
    (hRho : rho ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0) (ht : 0 < t)
    (hCap : capAt rho (t,w) ∈ Ioo 0 1) (hDen : 0 < 1-t*w)
    (hxR : 0 < x.1) (hzR : 0 < z.1)
    (hx : depths (t,x) ∈ depthTriangle 1) (hz : depths (t,z) ∈ depthTriangle 1)
    (hxSep : 0 < capSep rho (t,w,x)) (hzSep : 0 < capSep rho (t,w,z)) :
    let E := normalizedReferenceExcess rho w (t,x,z)
    let F := movingJointProfile rho (t,w,z)-movingJointProfile rho (t,w,x)
    let G := rotatedSeparation rho w (t,x,z)
    let M := scaledRotatedMixed rho w (t,x,z)
    0 < G → F < α → α < E →
    ∃ b : ℝ, |t*b| < 1 ∧ G*b^2+2*t*b*Real.sqrt (1-(t*b)^2)*M < α-E ∧
      α-E < G*b^2-2*t*b*Real.sqrt (1-(t*b)^2)*M := by
  intro E F G M hG hLo hHi
  let c := capAt rho (t,w)
  let H := contactHessian rho (t,w)
  let V (y : ℝ × ℝ) := diagonalCurvature c (1-t*w) + t^2*movingJointProfile rho (t,w,y)
  let d (y : ℝ × ℝ) := movingJointDirection rho c w (t,y)
  have hProduct : c*(1-t*w) = rho := div_mul_cancel₀ _ hDen.ne'
  obtain ⟨hXunit,hXval,_⟩ := reduced_moving_exact hCap ht hDen hRho.2 hProduct hRoot hxR hx hxSep
  obtain ⟨hZunit,hZval,_⟩ := reduced_moving_exact hCap ht hDen hRho.2 hProduct hRoot hzR hz hzSep
  change euclideanSquare (d x) = 1 at hXunit
  change euclideanSquare (d z) = 1 at hZunit
  change H (depths (t,x),d x) = V x at hXval
  change H (depths (t,z),d z) = V z at hZval
  let U (y : ℝ × ℝ) := t^2*axisScaledMean rho (t,w,y)
  let W (y : ℝ × ℝ) := axisGapCoord rho (t,w,y)
  let C := coordinateMixed (normalizeCost 1 0 (t^5) c) (depths (t,z))
  let g := H (depths (t,z),gapDirection)
  let m := H (depths (t,z),meanDirection)
  let normal := (-W x) • meanDirection+U x • gapDirection
  obtain ⟨hd,hSep,hMixed⟩ := actual_rotation_coefficients (x := x) ht hRoot hCap hDen.ne' hzR hz
  obtain ⟨hdZ,_,_⟩ := actual_rotation_coefficients (x := z) ht hRoot hCap hDen.ne' hzR hz
  change U x • meanDirection+W x • gapDirection = d x at hd
  change U z • meanDirection+W z • gapDirection = d z at hdZ
  change H (depths (t,z),normal)-H (depths (t,z),U x • meanDirection+W x • gapDirection) = G at hSep
  rw [hd] at hSep
  change (g-m)*U x*W x+C*((U x)^2-(W x)^2) = t^2*M at hMixed
  rw [← hd,GlobalDirectionGain.direction_norm] at hXunit
  rw [← hdZ,GlobalDirectionGain.direction_norm] at hZunit
  let a := U x*U z+W x*W z
  let b := -(W x)*U z+U x*W z
  have hUnit : a^2+b^2 = 1 := by
    dsimp [a,b]
    linear_combination ((U z)^2+(W z)^2)*hXunit+hZunit
  have hA : a*U x-b*W x = U z := by
    dsimp [a,b]
    linear_combination U z*hXunit
  have hB : a*W x+b*U x = W z := by
    dsimp [a,b]
    linear_combination W z*hXunit
  have hForm (u v : ℝ) : H (depths (t,z),u • meanDirection+v • gapDirection) =
      m*u^2+2*C*u*v+g*v^2 := recovery_basis_quadratic (w := t^5) ⟨hCap.1.le,hCap.2.le⟩ hz u v
  have hRotate : H (depths (t,z),d z) =
      H (depths (t,z),d x)+G*b^2+2*a*b*(t^2*M) := by
    rw [← hSep,← hMixed,← hd,← hdZ,show U z = a*U x-b*W x from hA.symm,
      show W z = a*W x+b*U x from hB.symm]
    dsimp [normal]
    rw [hForm,hForm,hForm]
    linear_combination (m*(U x)^2+2*C*U x*W x+g*(W x)^2)*hUnit
  have hRef := (div_eq_iff (pow_ne_zero 2 ht.ne')).mp
    (exact_normalized_reference_excess hRho hRoot ht hCap hDen hxR hzR hx hz hxSep hzSep)
  change H (depths (t,z),d x)-H (depths (t,x),d x) = E*t^2 at hRef
  have hV : V z-V x = F*t^2 := by dsimp [V,F]; ring
  have hNorm : G*(b/t)^2+2*M*a*b = F-E := by
    field_simp [ht.ne']
    rw [hZval] at hRotate
    rw [hXval] at hRef
    linear_combination -hRotate-hRef+hV
  exact exists_strict_reflected_slice ht hG (sub_neg.mpr hHi) hUnit
    (by rw [hNorm]; exact sub_lt_sub_right hLo E)


private theorem face_chart_geometry {rho k : ℝ} (hRho : rho ∈ Ioo 0 1) (hk : 0 < k) :
    let o : CapRotation := (0,k,(k,k),(k,k))
    let g (t w : ℝ) (z : ℝ × ℝ) :=
      0 < z.1 ∧ t*(z.1+z.2) < 1 ∧ 0 < capSep rho (t,w,z)
    ∃ R > 0, ∀ t w (x z : ℝ × ℝ), (t,w,x,z) ∈ Metric.ball o R →
      g t w x ∧ g t w z ∧ 0 < rotatedSeparation rho w (t,x,z) ∧
      ContinuousAt (fun a : ℝ × ℝ => normalizedReferenceExcess rho w (t,x,a)) z ∧
      ContinuousAt (fun a : ℝ × ℝ => rotatedSeparation rho w (t,x,a)) z ∧
      ContinuousAt (fun a : ℝ × ℝ => scaledRotatedMixed rho w (t,x,a)) z ∧
      ∀ᶠ a : ℝ × ℝ in 𝓝 z, 0 < capSep rho (t,w,a) := by
  intro o g
  let ref (p : CapRotation) : Param := (p.1,p.2.1,p.2.2.1)
  let sample (p : CapRotation) : Param := (p.1,p.2.1,p.2.2.2)
  let E (p : CapRotation) := normalizedReferenceExcess rho p.2.1 (p.1,p.2.2.1,p.2.2.2)
  let G (p : CapRotation) := capRotationSeparation rho p
  let M (p : CapRotation) := ContactBranchJointGeometry.capRotationMixed rho p
  have hRef : Continuous ref := by unfold ref; fun_prop
  have hSample : Continuous sample := by unfold sample; fun_prop
  obtain ⟨hG,hG₀⟩ := cap_rotation_separation_smooth hRho hk
  have hE : ContDiffAt ℝ 3 E o := referenceSmooth hRho hk.ne'
  have hM := ContactBranchJointGeometry.cap_rotation_smooth hRho hk.ne'
  obtain ⟨_,_,hSpos,_⟩ := moving_joint_profile_smooth (w := k) (q := k) hRho hk.ne'
  have hGpos : 0 < G o := by
    change 0 < capRotationSeparation rho (0,k,(k,k),(k,k))
    rw [hG₀]
    simpa only [movingCap,zero_mul,sub_zero,div_one] using hSpos
  have hGNear : ∀ᶠ p in 𝓝 o, 0 < G p :=
    hG.continuousAt.eventually (Ioi_mem_nhds hGpos)
  have hRefNear : ∀ᶠ p : CapRotation in 𝓝 o, g p.1 p.2.1 p.2.2.1 :=
    (hRef.continuousAt (x := o)).eventually (variable_depth_geometry hRho hk)
  have hSampleNear : ∀ᶠ p : CapRotation in 𝓝 o, g p.1 p.2.1 p.2.2.2 :=
    (hSample.continuousAt (x := o)).eventually (variable_depth_geometry hRho hk)
  have hEN : ∀ᶠ p : CapRotation in 𝓝 o, ContDiffAt ℝ 3 E p := hE.eventually (by norm_num)
  have hGN : ∀ᶠ p : CapRotation in 𝓝 o, ContDiffAt ℝ 1 G p := hG.eventually (by norm_num)
  have hMN : ∀ᶠ p : CapRotation in 𝓝 o, ContDiffAt ℝ 3 M p := hM.eventually (by norm_num)
  obtain ⟨R,hR,hBall⟩ := Metric.eventually_nhds_iff_ball.mp
    (hRefNear.and (hSampleNear.and (hGNear.and (hEN.and (hGN.and hMN)))))
  refine ⟨R,hR,?_⟩
  intro t w x z hp
  let point : CapRotation := (t,w,x,z)
  obtain ⟨hRef',hSample',hPos,hE',hG',hM'⟩ := hBall point hp
  let lift (a : ℝ × ℝ) : CapRotation := (t,w,x,a)
  have hl : ContinuousAt lift z := by unfold lift; fun_prop
  have hEAt : ContinuousAt (E ∘ lift) z := hE'.continuousAt.comp_of_eq hl rfl
  have hGAt : ContinuousAt (G ∘ lift) z := hG'.continuousAt.comp_of_eq hl rfl
  have hMAt : ContinuousAt (M ∘ lift) z := hM'.continuousAt.comp_of_eq hl rfl
  have hNear : ∀ᶠ a : ℝ × ℝ in 𝓝 z, lift a ∈ Metric.ball o R :=
    hl.eventually (Metric.isOpen_ball.mem_nhds hp)
  refine ⟨hRef',hSample',hPos,hEAt,hGAt,hMAt,?_⟩
  filter_upwards [hNear] with a ha
  exact (hBall (lift a) ha).2.1.2.2

open ContactDeficit ContactCapCurvature ContactOptimizerInvariantLaw ContactRegularity
open ContactFace.UpperFaceMinimum ContactFace.AngularThreshold

/-- Strictly between the two face thresholds, reflected gates disagree on a positive-volume
interior patch in every depth neighborhood of the direction-optimized face minimizer. -/
theorem moving_cap_positive_disagreement_near_face_minimum :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap, weight, depth, direction) := input
      lineHessian (normalizeCost 1 0 weight cap) depth direction
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,y.1,y.2)
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ (W : ℝ → ℝ) (R δ : ℝ), W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 < R ∧ 0 < δ ∧
      ∀ t w : ℝ, 0 < t → t < δ → |w-k| < δ →
      (∃ y ∈ cappedUnitDirections, H (t,w) y = Q (t,w) ∧
        ∀ z ∈ cappedUnitDirections, H (t,w) z = Q (t,w) →
          z.1 = y.1 ∧ (z.1.2 = 1 ↔ w ≤ W t)) ∧
      ∀ y ∈ cappedUnitDirections, H (t,w) y = Q (t,w) → W t < w →
        let x := scaledDepth t y.1
        let I := Icc (k-R) (k+R)
        let E (r : ℝ) := normalizedReferenceExcess rho w (t,x,(r,r))
        let F (r : ℝ) := movingJointProfile rho (t,w,r,r)-movingJointProfile rho (t,w,x)
        ∃ m ∈ Ioo (k-R) (k+R), ∃ a ∈ Ioo (k-R) (k+R),
          IsMinOn E I m ∧ IsMinOn F I a ∧ (∀ r ∈ I, F r = F a → r = a) ∧
          ∀ s ε : ℝ, 0 < s → 0 < ε → F a < s^2 → s^2 < E m →
            let gate := contactSamples (H (t,w)) y.2 (Q (t,w)+t^2*s^2)
            let plus := branchGate t (fun b => Real.arcsin (t*b)) gate
            let minus := branchGate t (fun b => Real.pi-Real.arcsin (t*b)) gate
            0 < (volume : Measure ((ℝ × ℝ) × ℝ))
              (((plus \ minus) ∪ (minus \ plus)) ∩ {p | ‖p.1-(a,a)‖ < ε}) := by
  intro readH rho hRoot k H Q
  obtain ⟨hρ,hA,_,hD,hk,_,hJac,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  let A := 5*anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  have hAP : 0 < A := by dsimp [A]; positivity
  have hJ : (fderiv ℝ (movingGradient rho) ((0,k),(k,k))).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) = diagonalMap (2*A) (2*D) := by
    rw [show 2*A = 10*anchorScaleCoefficient rho 1 by dsimp [A]; ring]
    exact hJac
  obtain ⟨W,Rₑ,C,T,hW₀,hW,hRₑ,hC,hT,hUpper⟩ := moving_cap_upper_face_minimum (rho := rho) hRoot
  obtain ⟨xₛ,a,V,hx₀,hx,ha₀,ha,_,_,hStat,hFace,_,_,hBranch⟩ :=
    contact_branch_values (k := k) hRoot rfl
  obtain ⟨S,_,hS,_,hReduced⟩ := reduced_face_minimum hρ hk hAP hD hJ
  obtain ⟨B,hB,hGeometry⟩ := face_chart_geometry hρ hk
  let R := min (min Rₑ S) (B/2)
  have hR : 0 < R := lt_min (lt_min hRₑ hS) (half_pos hB)
  have hRS : R ≤ S := (min_le_left _ _).trans (min_le_right _ _)
  have hRE : R ≤ Rₑ := (min_le_left _ _).trans (min_le_left _ _)
  have hRB : R < B := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hB)
  let Eps (p : ℝ × ℝ) := |p.1|+|p.2-k|
  let error (p : ℝ × ℝ) := C * Eps p * (p.2-W p.1)
  have hErrorCont : ContinuousAt error (0,k) :=
    (continuousAt_const.mul (by unfold Eps; fun_prop)).mul
      (continuous_snd.continuousAt.sub (hW.continuousAt.comp_of_eq continuous_fst.continuousAt rfl))
  have hError : ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), error p < R/2 := by
    apply hErrorCont.eventually_lt continuousAt_const
    simpa [error,Eps] using half_pos hR
  have hDepth : ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), ‖xₛ p-(k,k)‖ < R/2 := by
    have h := hx.continuousAt.tendsto.eventually (Metric.ball_mem_nhds (xₛ (0,k)) (half_pos hR))
    simpa only [hx₀,Metric.mem_ball,dist_eq_norm] using h
  have hAdepth : ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), |a p-k| < R := by
    have h := ha.continuousAt.tendsto.eventually (Metric.ball_mem_nhds (a (0,k)) hR)
    simpa only [ha₀,Metric.mem_ball,Real.dist_eq] using h
  let result (p : ℝ × ℝ) : Prop :=
    (∃ y ∈ cappedUnitDirections, H p y = Q p ∧
      ∀ z ∈ cappedUnitDirections, H p z = Q p → z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
    ∀ y ∈ cappedUnitDirections, H p y = Q p → W p.1 < p.2 →
      let x := scaledDepth p.1 y.1
      let I := Icc (k-R) (k+R)
      let E (r : ℝ) := normalizedReferenceExcess rho p.2 (p.1,x,(r,r))
      let F (r : ℝ) := movingJointProfile rho (p.1,p.2,r,r)-movingJointProfile rho (p.1,p.2,x)
      ∃ m ∈ Ioo (k-R) (k+R), ∃ a ∈ Ioo (k-R) (k+R),
        IsMinOn E I m ∧ IsMinOn F I a ∧ (∀ r ∈ I, F r = F a → r = a) ∧
        ∀ s ε : ℝ, 0 < s → 0 < ε → F a < s^2 → s^2 < E m →
          let gate := contactSamples (H p) y.2 (Q p+p.1^2*s^2)
          let plus := branchGate p.1 (fun b => Real.arcsin (p.1*b)) gate
          let minus := branchGate p.1 (fun b => Real.pi-Real.arcsin (p.1*b)) gate
          0 < (volume : Measure ((ℝ × ℝ) × ℝ))
            (((plus \ minus) ∪ (minus \ plus)) ∩ {q | ‖q.1-(a,a)‖ < ε})
  have hLocal : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,k), 0 < p.1 → result p := by
    filter_upwards [Metric.ball_mem_nhds ((0,k) : ℝ × ℝ) (lt_min hT hR),
      hError,hDepth,hAdepth,hStat,hFace,hBranch,capAt_admissible (k := k) hρ] with p hp
      hpErr hpDepth hpA hStat' hFace' hpBranch hpCap
    intro ht
    have hPN : ‖p-(0,k)‖ < min T R := by simpa only [Metric.mem_ball,dist_eq_norm] using hp
    have hP₁ : p.1 < T := by
      have htN : |p.1-0| ≤ ‖p-(0,k)‖ := le_max_left _ _
      rw [sub_zero,abs_of_pos ht] at htN
      exact htN.trans_lt (hPN.trans_le (min_le_left _ _))
    have hP₂ : |p.2-k| < T :=
      (show |p.2-k| ≤ ‖p-(0,k)‖ from le_max_right _ _).trans_lt
        (hPN.trans_le (min_le_left _ _))
    obtain ⟨hClass,hMinimum⟩ := hUpper p.1 p.2 ht hP₁ hP₂
    refine ⟨hClass,?_⟩
    intro y hy hyVal hw x I E F
    obtain ⟨y₀,hy₀,hyQ,hCl⟩ := hClass
    have hyNe : y.1.2 ≠ 1 := fun h => hw.not_ge ((hCl y hy hyVal).2.mp h)
    obtain ⟨_,_,_,hAt⟩ := hpBranch ht
    obtain ⟨hCut,hX,hQ'⟩ := hAt y hy hyVal
    rw [ite_eq_right (mt hCut.mpr hyNe)] at hX hQ'
    have hxE : x = xₛ p := hX
    have hxNear : ‖x-(k,k)‖ < R/2 := by rwa [hxE]
    have hOpt : movingGradient rho (p,x) = 0 := by rwa [hxE]
    have hOrd : x.1 < x.2 := by
      have hGap : x.2-x.1 = (1-y.1.2)/p.1 := by
        dsimp [x,scaledDepth]
        ring
      rw [← sub_pos,hGap]
      exact div_pos (sub_pos.mpr (lt_of_le_of_ne hy.1.2.2 hyNe)) ht
    obtain ⟨m,_,hE,_,hM,_⟩ := hMinimum y hy hyVal hw
    have hmR : m ∈ Ioo (k-R) (k+R) := by
      let v := (A*x.1+D*x.2)/(A+D)
      have hNearest : |v-k| ≤ ‖x-(k,k)‖ := by
        have hh : 0 < A+D := by positivity
        have hz : v-k = (A*(x.1-k)+D*(x.2-k))/(A+D) := by
          dsimp [v]
          field_simp [hh.ne']
          ring
        rw [hz,abs_div,abs_of_pos hh,div_le_iff₀ hh]
        calc
          _ ≤ |A*(x.1-k)|+|D*(x.2-k)| := abs_add_le _ _
          _ ≤ A*‖x-(k,k)‖+D*‖x-(k,k)‖ := by
            rw [abs_mul A (x.1-k),abs_mul D (x.2-k),abs_of_pos hAP,abs_of_pos hD]
            exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hAP.le)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hD.le)
          _ = _ := by ring
      have hMove : |m-v| < R/2 := by
        apply hM.trans_lt
        simpa [error,Eps,abs_of_pos ht] using hpErr
      have hAbs : |m-k| < R := by
        rw [show m-k = (m-v)+(v-k) by ring]
        exact (abs_add_le _ _).trans_lt (by linarith only [hMove,hNearest.trans_lt hxNear])
      exact ⟨by linarith only [(abs_lt.mp hAbs).1],by linarith only [(abs_lt.mp hAbs).2]⟩
    have haR : a p ∈ Ioo (k-R) (k+R) :=
      ⟨by linarith only [(abs_lt.mp hpA).1],by linarith only [(abs_lt.mp hpA).2]⟩
    obtain ⟨hF,hUnique,_⟩ := hReduced hR hRS p x (a p)
      (hPN.le.trans (min_le_right _ _)) (hxNear.le.trans (half_le_self hR.le)) hpA.le hOrd hOpt hFace'
    have hSub : I ⊆ Icc (k-Rₑ) (k+Rₑ) :=
      Icc_subset_Icc (sub_le_sub_left hRE _) (add_le_add_right hRE _)
    refine ⟨m,hmR,a p,haR,hE.of_subset hSub,hF,hUnique,?_⟩
    intro s ε hs hε hLow hHigh
    let z : ℝ × ℝ := (a p,a p)
    have hGeo : (p.1,p.2,x,z) ∈ Metric.ball ((0,k,(k,k),(k,k)) : CapRotation) B := by
      rw [Metric.mem_ball,dist_eq_norm]
      change ‖(p.1-0,p.2-k,x-(k,k),z-(k,k))‖ < B
      rw [Prod.norm_def,Prod.norm_def,Prod.norm_def]
      have hh : max ‖p.1-0‖ ‖p.2-k‖ < B :=
        (hPN.trans_le (min_le_right _ _)).trans hRB
      have hzR : ‖z-(k,k)‖ = |a p-k| := by simp [z,Prod.norm_def,Real.norm_eq_abs]
      exact max_lt ((max_lt_iff.mp hh).1) (max_lt ((max_lt_iff.mp hh).2)
        (max_lt ((hxNear.trans_le (half_le_self hR.le)).trans hRB)
          (hzR ▸ hpA.trans hRB)))
    obtain ⟨hxGeom,hzGeom,hDiag,hEc,hGc,hMc,hSep⟩ := hGeometry p.1 p.2 x z hGeo
    have hxRest : depths (p.1,x) = y.1 := scaledDepth_inverse ht.ne' y.1
    have hxDep : depths (p.1,x) ∈ depthTriangle 1 := hxRest ▸ hy.1
    have hzDep : depths (p.1,z) ∈ depthTriangle 1 :=
      depthTriangle_of_scaled ht hzGeom.1 le_rfl hzGeom.2.1
    have hLow' : F (a p) < s^2 := hLow
    have hHigh' : s^2 < E (a p) := hHigh.trans_le (hE (hSub (Ioo_subset_Icc_self haR)))
    obtain ⟨b,hb,hlo,hhi⟩ := exact_sample_bracket hρ hRoot ht hpCap.1 hpCap.2
      hxGeom.1 hzGeom.1 hxDep hzDep hxGeom.2.2 hzGeom.2.2 hDiag hLow' hHigh'
    have hsLocal := local_reflected_volume hρ hRoot ht hpCap.1 hpCap.2 hxGeom.1 hxDep
      hxGeom.2.2 hzGeom.1 hzGeom.2.1 hSep hε hEc hGc hMc hb hlo hhi
    let d := movingJointDirection rho (capAt rho p) p.2 (p.1,x)
    obtain ⟨_,hRefV,hRefMin⟩ := reduced_moving_exact hpCap.1 ht hpCap.2 hρ.2
      (div_mul_cancel₀ _ hpCap.2.ne') hRoot hxGeom.1 hxDep hxGeom.2.2
    let value (v : ℝ × ℝ) := diagonalCurvature (capAt rho p) (1-p.1*p.2) +
      p.1^2*movingJointProfile rho (p.1,p.2,v)
    have hRefV' : H p (depths (p.1,x),d) = value x := hRefV
    have hEval : H p (depths (p.1,x),d) = Q p :=
      hRefV'.trans ((congrArg value hxE).trans hQ'.symm)
    have hYV : y.2 = d ∨ y.2 = -d := by
      apply (hRefMin y.2 hy.2).2.mp
      change H p (depths (p.1,x),y.2) = value x
      rwa [← hRefV',hxRest,show H p (y.1,d) = Q p by simpa only [hxRest] using hEval]
    let level := H p (depths (p.1,x),d)+s^2*p.1^2
    let G (direction : ℝ × ℝ) (v : ℝ) := contactSamples (H p) direction v
    let slices (gate : Set ((ℝ × ℝ) × ℝ)) :=
      let plus := branchGate p.1 (fun b => Real.arcsin (p.1*b)) gate
      let minus := branchGate p.1 (fun b => Real.pi-Real.arcsin (p.1*b)) gate
      (((plus \ minus) ∪ (minus \ plus)) ∩ {q | ‖q.1-z‖ < ε})
    change 0 < (volume : Measure ((ℝ × ℝ) × ℝ)) (slices (G d level)) at hsLocal
    change 0 < (volume : Measure ((ℝ × ℝ) × ℝ)) (slices (G y.2 (Q p+p.1^2*s^2)))
    have hLevel : level = Q p+p.1^2*s^2 := by unfold level; rw [hEval,mul_comm (s^2)]
    rw [hLevel] at hsLocal
    rcases hYV with he | he
    · rw [he]
      exact hsLocal
    · rw [he]
      have hn := contactSamples_neg (normalizeCost 1 0 (p.1^5) (capAt rho p)) d
        (Q p+p.1^2*s^2)
      change contactSamples (H p) (-d) _ = contactSamples (H p) d _ at hn
      change G (-d) (Q p+p.1^2*s^2) = G d (Q p+p.1^2*s^2) at hn
      rw [hn]
      exact hsLocal
  obtain ⟨δ,hδ,hBall⟩ := Metric.eventually_nhds_iff_ball.mp hLocal
  refine ⟨W,R,δ,hW₀,hW,hR,hδ,?_⟩
  intro t w ht htδ hw
  apply hBall (t,w) _ ht
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_pos ht]
  exact ⟨htδ,hw⟩

#print axioms moving_cap_positive_disagreement_near_face_minimum


end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.LocalDisagreement

