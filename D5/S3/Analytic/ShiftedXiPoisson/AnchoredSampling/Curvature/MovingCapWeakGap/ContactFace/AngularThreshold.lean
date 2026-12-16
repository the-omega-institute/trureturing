/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/AngularThreshold
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/AngularThreshold
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: The uniform leading difference of optimized and fixed-reference upper-face thresholds. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.UpperFaceMinimum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.AngularThreshold

noncomputable section

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction WeightedCappedLimit QuarticDepthInfima
open ContactCurve ContactDeficit ContactCapCurvature ContactProfile ContactRegularity
open ContactBranchDisagreementVolume ContactBranchJointGeometry ContactBranchVariableGeometry
open ContactBranchActiveRateGeometry ContactBranchSmallExcess ContactFace.UpperFaceMinimum

private def faceSlope (rho : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (movingGradient rho p).1+(movingGradient rho p).2

private theorem face_hasDeriv {rho t w r : ℝ} (x : ℝ × ℝ)
    (hs : DifferentiableAt ℝ (movingJointProfile rho) (t,w,r,r)) :
    HasDerivAt (fun q => movingJointProfile rho (t,w,q,q)-movingJointProfile rho (t,w,x))
      (faceSlope rho ((t,w),(r,r))) r := by
  let z : ℝ × ℝ := (r,r)
  let f (q : ℝ × ℝ) := movingJointProfile rho (t,w,q)
  let emb (q : ℝ × ℝ) : Param := (t,w,q)
  have he : DifferentiableAt ℝ emb z := by unfold emb; fun_prop
  have hf : DifferentiableAt ℝ (movingJointProfile rho ∘ emb) z :=
    (show DifferentiableAt ℝ (movingJointProfile rho) (emb z) from hs).comp z he
  change DifferentiableAt ℝ f z at hf
  have hline : HasDerivAt (fun q : ℝ => (q,q)) (1,1) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_id r)
  have hd := (hf.hasFDerivAt.comp_hasDerivAt_of_eq r hline rfl).sub_const (f x)
  have heq : ((1,1) : ℝ × ℝ) = (1,0)+(0,1) := by norm_num
  rw [heq, map_add] at hd
  exact hd

private theorem faceSlope_rate {rho k H D : ℝ}
    (hrho : rho ∈ Ioo 0 1) (hk : k ≠ 0)
    (hJac : (fderiv ℝ (movingGradient rho) ((0,k),(k,k))).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) = diagonalMap (2*H) (2*D)) :
    let o : (ℝ × ℝ) × (ℝ × ℝ) := ((0,k),(k,k))
    ∃ B S : ℝ, 0 ≤ B ∧ 0 < S ∧
      ∀ p z z' : ℝ × ℝ, (p,z) ∈ Metric.ball o S → (p,z') ∈ Metric.ball o S →
        |faceSlope rho (p,z')-faceSlope rho (p,z)-
          (2*H*(z'.1-z.1)+2*D*(z'.2-z.2))| ≤
          B*max ‖(p,z)-o‖ ‖(p,z')-o‖*‖z'-z‖ := by
  intro o
  have hs := moving_gradient_smooth (w := k) (q := k) hrho hk
  let s : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  have hf : ContDiffAt ℝ 2 (faceSlope rho) o := hs.fst.add hs.snd
  obtain ⟨B,S,hB,hS,hR⟩ := two_point_rate hf
  have hF : fderiv ℝ (faceSlope rho) o = s.comp (fderiv ℝ (movingGradient rho) o) :=
    (s.hasFDerivAt.comp o (hs.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  refine ⟨B,S,hB,hS,?_⟩
  intro p z z' hz hz'
  have h := hR (p,z) hz (p,z') hz'
  have hDiff : (p,z')-(p,z) = ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ) (z'-z) := by
    simp
  rw [hDiff,hF,← ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_assoc,hJac] at h
  simpa [s,diagonalMap,Prod.norm_def,Real.norm_eq_abs] using h

private theorem face_min_of_slope {F g : ℝ → ℝ} {l r a : ℝ}
    (ha : a ∈ Icc l r) (hzero : g a = 0) (hmono : StrictMonoOn g (Icc l r))
    (hderiv : ∀ q ∈ Icc l r, HasDerivAt F (g q) q) :
    IsMinOn F (Icc l r) a ∧ ∀ b ∈ Icc l r, F b = F a → b = a := by
  have hcont : ContinuousOn F (Icc l r) :=
    fun q hq => (hderiv q hq).continuousAt.continuousWithinAt
  have hStrict (b : ℝ) (hb : b ∈ Icc l r) (hne : b ≠ a) : F a < F b := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hsub : Icc b a ⊆ Icc l r := Icc_subset_Icc hb.1 ha.2
      obtain ⟨q,hq,hs⟩ := exists_hasDerivAt_eq_slope F g h
        (hcont.mono hsub) (fun q hq => hderiv q (hsub (Ioo_subset_Icc_self hq)))
      have hlt := hmono (hsub (Ioo_subset_Icc_self hq)) ha hq.2
      rw [hzero,hs] at hlt
      exact sub_neg.mp (by simpa only [zero_mul] using (div_lt_iff₀ (sub_pos.mpr h)).mp hlt)
    · have hsub : Icc a b ⊆ Icc l r := Icc_subset_Icc ha.1 hb.2
      obtain ⟨q,hq,hs⟩ := exists_hasDerivAt_eq_slope F g h
        (hcont.mono hsub) (fun q hq => hderiv q (hsub (Ioo_subset_Icc_self hq)))
      have hlt := hmono ha (hsub (Ioo_subset_Icc_self hq)) hq.1
      rw [hzero,hs] at hlt
      exact sub_pos.mp (by simpa only [zero_mul] using (lt_div_iff₀ (sub_pos.mpr h)).mp hlt)
  constructor
  · intro b hb
    rcases eq_or_ne b a with rfl | hne
    · exact (le_rfl : F b ≤ F b)
    · exact (hStrict b hb hne).le
  · exact fun b hb hEq => by_contradiction fun hne => (hStrict b hb hne).ne hEq.symm

private def axisContrast (rho : ℝ) (p : CapRotation) : ℝ :=
  let ref : Param := (p.1,p.2.1,p.2.2.1)
  let sample : Param := (p.1,p.2.1,p.2.2.2)
  axisScaledMean rho sample*axisGapCoord rho ref -
    axisGapCoord rho sample*axisScaledMean rho ref

private theorem contrast_smooth {rho k : ℝ} (hrho : rho ∈ Ioo 0 1) (hk : 0 < k) :
    ContDiffAt ℝ 2 (axisContrast rho) (0,k,(k,k),(k,k)) := by
  let o : CapRotation := (0,k,(k,k),(k,k))
  let ref (p : CapRotation) : Param := (p.1,p.2.1,p.2.2.1)
  let sample (p : CapRotation) : Param := (p.1,p.2.1,p.2.2.2)
  have hr : ContDiffAt ℝ 3 ref o := by unfold ref; fun_prop
  have hs : ContDiffAt ℝ 3 sample o := by unfold sample; fun_prop
  obtain ⟨_,_,hu,hv⟩ := axis_coordinates_smooth hrho hk.ne'
  exact (((hu.comp o hs).mul (hv.comp o hr)).sub
    ((hv.comp o hs).mul (hu.comp o hr))).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)

private theorem axis_zero_scale {rho k : ℝ} {z : ℝ × ℝ}
    (hSep : 0 < capSep rho (0,k,z)) :
    axisScaledMean rho (0,k,z) = -capMix rho (0,k,z)/capSep rho (0,k,z) ∧
      axisGapCoord rho (0,k,z) = 1 := by
  have hGap : axisGap rho (0,k,z) = capSep rho (0,k,z) := by simp [axisGap]
  have hLen : axisLength rho (0,k,z) = capSep rho (0,k,z) := by
    simp [axisLength,hGap,Real.sqrt_sq_eq_abs,abs_of_pos hSep]
  simp [axisScaledMean,axisGapCoord,hGap,hLen,hSep.ne']

private theorem contrast_sample_jacobian {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hrho : rho ∈ Ioo 0 1) (hk : 0 < k) (u : ℝ × ℝ) :
    fderiv ℝ (axisContrast rho) (0,k,(k,k),(k,k)) (0,0,(0,0),u) =
      (2*radialCoefficient rho rho 1*k/jointSeparation rho (0,k,k))*u.2 := by
  let z₀ : ℝ × ℝ := (k,k)
  let o : CapRotation := (0,k,z₀,z₀)
  let emb (z : ℝ × ℝ) : CapRotation := (0,k,z₀,z)
  let inc : (ℝ × ℝ) →L[ℝ] CapRotation :=
    (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod
      ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)))
  let M (z : ℝ × ℝ) := scaledRotatedMixed rho k (0,z₀,z)
  let G (z : ℝ × ℝ) := capSep rho (0,k,z)
  let G₀ := jointSeparation rho (0,k,k)
  obtain ⟨_,hSep,hGpos,_⟩ := moving_joint_profile_smooth (w := k) (q := k) hrho hk.ne'
  have hG₀ : G z₀ = G₀ := by simp [G,G₀,z₀,capSep,movingCap]
  have hG₀pos : 0 < G₀ := hG₀ ▸ hGpos
  let lift (z : ℝ × ℝ) : Param := (0,k,z)
  have hLift : DifferentiableAt ℝ lift z₀ := by unfold lift; fun_prop
  have hGdiff : DifferentiableAt ℝ (capSep rho ∘ lift) z₀ :=
    (hSep.differentiableAt (by norm_num)).comp z₀ hLift
  change DifferentiableAt ℝ G z₀ at hGdiff
  have hM₀ : M z₀ = 0 := scaled_rotated_mixed_at_ref hGpos
  have hAdj (z : ℝ × ℝ) (hz : 0 < G z) : axisContrast rho (emb z) = M z/G z := by
    obtain ⟨hu,hv⟩ := axis_zero_scale hz
    obtain ⟨_,hv₀⟩ := axis_zero_scale hGpos
    change axisScaledMean rho (0,k,z)*axisGapCoord rho (0,k,z₀) -
      axisGapCoord rho (0,k,z)*axisScaledMean rho (0,k,z₀) =
      ((-G z)*axisScaledMean rho (0,k,z₀)*axisGapCoord rho (0,k,z₀) +
        capMix rho (0,k,z)*(((0:ℝ)^2*axisScaledMean rho (0,k,z₀))^2 -
          (axisGapCoord rho (0,k,z₀))^2))/G z
    change axisScaledMean rho (0,k,z) = -capMix rho (0,k,z)/G z at hu
    rw [hu,hv,hv₀]
    field_simp [hz.ne']
    ring
  have hEq : (axisContrast rho ∘ emb) =ᶠ[𝓝 z₀] (fun z => M z/G z) :=
    (hGdiff.continuousAt.eventually (Ioi_mem_nhds hGpos)).mono fun z hz => hAdj z hz
  have hEm : HasFDerivAt emb inc z₀ := by
    have hh := (inc.hasFDerivAt (x := z₀)).const_add ((0,k,z₀,(0,0)) : CapRotation)
    exact hh.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [emb,inc])
  have hLeft := ((contrast_smooth hrho hk).differentiableAt (by norm_num)).hasFDerivAt.comp z₀ hEm
  have hM := scaled_rotation_sample_derivative hrho hk
  have hInv := (hGdiff.inv hGpos.ne').hasFDerivAt
  have hM' : HasFDerivAt M _ z₀ := hM
  have hRaw := hM'.mul hInv
  have hRight := hRaw.congr_of_eventuallyEq (hEq.mono fun z hz => by
    simpa only [div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply] using hz)
  have hDeriv := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L u) (hLeft.unique hRight)
  change fderiv ℝ (axisContrast rho) o (inc u) = _ at hDeriv
  rw [show inc u = (0,0,(0,0),u) from rfl] at hDeriv
  have hC : -(rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2)) =
      2*radialCoefficient rho rho 1 := by
    rw [← neg_div]
    convert radial_mixed_identity hRoot hrho using 1
    ring
  rw [hM₀,show (G⁻¹) z₀ = G₀⁻¹ from congrArg Inv.inv hG₀,hC] at hDeriv
  rw [hDeriv]
  change ((0 : ℝ) • fderiv ℝ G⁻¹ z₀ +
    G₀⁻¹ • (k*(2*radialCoefficient rho rho 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) u = _
  simp only [zero_smul,zero_add,smul_apply,smul_eq_mul]
  change G₀⁻¹*(k*(2*radialCoefficient rho rho 1)*u.2) =
    2*radialCoefficient rho rho 1*k/G₀*u.2
  ring

private theorem contrast_rate {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hrho : rho ∈ Ioo 0 1) (hk : 0 < k) :
    let o : CapRotation := (0,k,(k,k),(k,k))
    let c := 2*radialCoefficient rho rho 1*k/jointSeparation rho (0,k,k)
    ∃ B S : ℝ, 0 ≤ B ∧ 0 < S ∧ ∀ t w (x z : ℝ × ℝ),
      (t,w,x,x) ∈ Metric.ball o S → (t,w,x,z) ∈ Metric.ball o S →
      |axisContrast rho (t,w,x,z)-c*(z.2-x.2)| ≤
        B*max ‖(t,w,x,x)-o‖ ‖(t,w,x,z)-o‖*‖z-x‖ := by
  intro o c
  obtain ⟨B,S,hB,hS,hRate⟩ := two_point_rate (contrast_smooth hrho hk)
  refine ⟨B,S,hB,hS,?_⟩
  intro t w x z hx hz
  have h := hRate (t,w,x,x) hx (t,w,x,z) hz
  have hSub : ((t,w,x,z) : CapRotation)-(t,w,x,x) = (0,0,(0,0),z-x) := by simp; rfl
  have hZero : axisContrast rho (t,w,x,x) = 0 := by unfold axisContrast; ring
  rw [hSub,contrast_sample_jacobian hRoot hrho hk,hZero,sub_zero] at h
  simpa [c,o,Prod.norm_def,Real.norm_eq_abs] using h

private theorem eigengap_rate {rho k : ℝ} (hrho : rho ∈ Ioo 0 1) (hk : 0 < k) :
    let p₀ : Param := (0,k,k,k)
    let G₀ := jointSeparation rho (0,k,k)
    0 < G₀ ∧ ∃ B S : ℝ, 0 ≤ B ∧ 0 < S ∧ ∀ p ∈ Metric.ball p₀ S,
      |eigenvalueGap rho p-G₀| ≤ B*‖p-p₀‖ := by
  intro p₀ G₀
  obtain ⟨_,_,hSepPos,_⟩ := moving_joint_profile_smooth (w := k) (q := k) hrho hk.ne'
  obtain ⟨hSep,hMix,_,_⟩ := axis_coordinates_smooth hrho hk.ne'
  have hG : capSep rho p₀ = G₀ := by simp [p₀,G₀,capSep,movingCap]
  have hGpos : 0 < G₀ := hG ▸ (show 0 < capSep rho p₀ from hSepPos)
  obtain ⟨N,hN,hRate⟩ := (hSep.differentiableAt (by norm_num)).isBigO_sub.exists_nonneg
  let M := |capMix rho p₀|+1
  have hM : 0 < M := by dsimp [M]; positivity
  have hNear : ∀ᶠ p in 𝓝 p₀, 0 < capSep rho p ∧ |capMix rho p| < M ∧ |p.1| < 1 := by
    have hTime : ContinuousAt (fun p : Param => |p.1|) p₀ := by fun_prop
    have ht : |p₀.1| < (1 : ℝ) := by norm_num [p₀]
    filter_upwards [hSep.continuousAt.eventually (Ioi_mem_nhds hSepPos),
      hMix.continuousAt.abs.eventually_lt continuousAt_const
        (show |capMix rho p₀| < M from lt_add_one _),
      hTime.eventually_lt continuousAt_const ht] with p hs hm ht
    exact ⟨hs,hm,ht⟩
  obtain ⟨S,hS,hBall⟩ := Metric.eventually_nhds_iff_ball.mp (hRate.bound.and hNear)
  refine ⟨hGpos,N+2*M,S,by positivity,hS,?_⟩
  intro p hp
  obtain ⟨hClose,hs,hm,ht⟩ := hBall p hp
  rw [hG,Real.norm_eq_abs] at hClose
  let s := capSep rho p
  let v := p.1^2*capMix rho p
  let a := eigenvalueGap rho p
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a^2 = s^2+4*v^2 := Real.sq_sqrt (by positivity)
  have hsa : s ≤ a := (sq_le_sq₀ hs.le ha).mp (by linarith only [ha2,sq_nonneg v])
  have has' : a ≤ s+2*|v| := by
    apply (sq_le_sq₀ ha (by positivity)).mp
    nlinarith only [ha2,sq_abs v,mul_nonneg hs.le (abs_nonneg v)]
  have hDepth : |p.1| ≤ ‖p-p₀‖ := by
    rw [Prod.norm_def]
    change |p.1| ≤ max |p.1-0| _
    rw [sub_zero]
    exact le_max_left _ _
  have hv : |v| ≤ M*‖p-p₀‖ := by
    calc
      _ = |p.1|^2 * |capMix rho p| := by simp only [v,abs_mul,abs_pow]
      _ ≤ |p.1| * M := mul_le_mul
        (by simpa only [pow_two] using mul_le_of_le_one_right (abs_nonneg p.1) ht.le)
        hm.le (abs_nonneg _) (by positivity)
      _ ≤ _ := by rw [mul_comm M]; exact mul_le_mul_of_nonneg_right hDepth hM.le
  change |a-G₀| ≤ _
  rw [show a-G₀ = (a-s)+(s-G₀) by ring]
  calc
    _ ≤ |a-s|+|s-G₀| := abs_add_le _ _
    _ ≤ 2*(M*‖p-p₀‖)+N*‖p-p₀‖ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hsa)]
      exact add_le_add ((show a-s ≤ 2*|v| by linarith only [has']).trans
        (mul_le_mul_of_nonneg_left hv (by norm_num))) hClose
    _ = _ := by ring


private theorem diagonal_depth_norm (r k : ℝ) : ‖((r,r) : ℝ × ℝ)-(k,k)‖ = |r-k| := by
  simp [Prod.norm_def,Real.norm_eq_abs]

private theorem reduced_face_minimum {rho k H D : ℝ}
    (hrho : rho ∈ Ioo 0 1) (hk : 0 < k) (hH : 0 < H) (hD : 0 < D)
    (hJac : (fderiv ℝ (movingGradient rho) ((0,k),(k,k))).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) = diagonalMap (2*H) (2*D)) :
    ∃ S B : ℝ, 0 < S ∧ 0 ≤ B ∧ ∀ {R : ℝ}, 0 < R → R ≤ S →
      ∀ (p x : ℝ × ℝ) (a : ℝ), ‖p-(0,k)‖ ≤ R → ‖x-(k,k)‖ ≤ R → |a-k| ≤ R →
        x.1 < x.2 → movingGradient rho (p,x) = 0 → faceSlope rho (p,(a,a)) = 0 →
        let F (r : ℝ) := movingJointProfile rho (p.1,p.2,(r,r))-movingJointProfile rho (p.1,p.2,x)
        IsMinOn F (Icc (k-R) (k+R)) a ∧
        (∀ r ∈ Icc (k-R) (k+R), F r = F a → r = a) ∧
        |a-(H*x.1+D*x.2)/(H+D)| ≤ B*max ‖p-(0,k)‖ ‖x-(k,k)‖*(x.2-x.1) := by
  obtain ⟨C,T,hC,hT,hRate⟩ := faceSlope_rate hrho hk.ne' hJac
  obtain ⟨U,hU,hSmooth⟩ := Metric.eventually_nhds_iff_ball.mp
    ((moving_joint_profile_smooth (w := k) (q := k) hrho hk.ne').1.eventually (by norm_num))
  let S := min (min (T/2) (U/2)) (min H D/(C+1))
  have hS : 0 < S := by dsimp [S]; positivity
  have hST : S < T := lt_of_le_of_lt
    ((min_le_left _ _).trans (min_le_left _ _)) (by linarith only [hT])
  have hSU : S < U := lt_of_le_of_lt
    ((min_le_left _ _).trans (min_le_right _ _)) (by linarith only [hU])
  have hCS : C*S ≤ min H D := by
    have h := (le_div_iff₀ (by positivity : 0 < C+1)).mp (min_le_right (min (T/2) (U/2)) (min H D/(C+1)))
    change S*(C+1) ≤ _ at h
    nlinarith only [h,hS]
  refine ⟨S,C/(2*(H+D)),hS,by positivity,?_⟩
  intro R hR hRS p x a hp hx ha hOrder hGrad hZero F
  let o : (ℝ × ℝ) × (ℝ × ℝ) := ((0,k),(k,k))
  let J := Icc (k-R) (k+R)
  let g (r : ℝ) := faceSlope rho (p,(r,r))
  have habs (r : ℝ) (hr : r ∈ J) : |r-k| ≤ R :=
    abs_le.mpr ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
  have hnorm (r : ℝ) (hr : r ∈ J) : ‖(p,(r,r))-o‖ ≤ R := by
    change ‖(p-(0,k),((r,r) : ℝ × ℝ)-(k,k))‖ ≤ R
    rw [Prod.norm_def,diagonal_depth_norm]
    exact max_le hp (habs r hr)
  have hball {z : (ℝ × ℝ) × (ℝ × ℝ)} (hz : ‖z-o‖ ≤ R) : z ∈ Metric.ball o T := by
    rw [Metric.mem_ball,dist_eq_norm]
    exact hz.trans_lt (hRS.trans_lt hST)
  have hxNorm : ‖(p,x)-o‖ = max ‖p-(0,k)‖ ‖x-(k,k)‖ := by
    change ‖(p-(0,k),x-(k,k))‖ = _
    exact Prod.norm_def _
  have hxb := hball (hxNorm.trans_le (max_le hp hx))
  have hmono : StrictMonoOn g J := by
    intro y hy z hz hyz
    have herr := (abs_le.mp (hRate p (y,y) (z,z) (hball (hnorm y hy))
      (hball (hnorm z hz)))).1
    rw [diagonal_depth_norm,abs_of_pos (sub_pos.mpr hyz)] at herr
    have hcoef := (mul_le_mul_of_nonneg_left (max_le (hnorm y hy) (hnorm z hz)) hC).trans
      ((mul_le_mul_of_nonneg_left hRS hC).trans hCS)
    have hs := mul_le_mul_of_nonneg_right (hcoef.trans (min_le_left H D)) (sub_nonneg.mpr hyz.le)
    have hDpos : 0 < D*(z-y) := mul_pos hD (sub_pos.mpr hyz)
    change g y < g z
    change -(C*max ‖(p,(y,y))-o‖ ‖(p,(z,z))-o‖*(z-y)) ≤ g z-g y- (2*H*(z-y)+2*D*(z-y)) at herr
    nlinarith only [herr,hs,hDpos,mul_pos hH (sub_pos.mpr hyz)]
  have hderiv (r : ℝ) (hr : r ∈ J) : HasDerivAt F (g r) r := by
    apply face_hasDeriv
    apply (hSmooth _ ?_).differentiableAt (by norm_num)
    rw [Metric.mem_ball,dist_eq_norm]
    change ‖(p.1-0,p.2-k,((r,r) : ℝ × ℝ)-(k,k))‖ < U
    rw [Prod.norm_def,Prod.norm_def,diagonal_depth_norm]
    have hq : max ‖p.1-0‖ ‖p.2-k‖ ≤ R := hp
    exact (max_le (max_le_iff.mp hq).1 (max_le (max_le_iff.mp hq).2 (habs r hr))).trans_lt
      (hRS.trans_lt hSU)
  have haI : a ∈ J := by
    have hh := abs_le.mp ha
    exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  have hx₁ : |x.1-k| ≤ ‖x-(k,k)‖ := le_max_left _ _
  have hx₂ : |x.2-k| ≤ ‖x-(k,k)‖ := le_max_right _ _
  have hx₁I : x.1 ∈ J := by
    have hh := abs_le.mp (hx₁.trans hx)
    exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  have hx₂I : x.2 ∈ J := by
    have hh := abs_le.mp (hx₂.trans hx)
    exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  let g₀ := x.2-x.1
  have hg₀ : 0 < g₀ := sub_pos.mpr hOrder
  have hDiff (r : ℝ) (hr : r ∈ J) :
      |g r-(2*H*(r-x.1)+2*D*(r-x.2))| ≤
        C*max ‖(p,x)-o‖ ‖(p,(r,r))-o‖ * ‖((r,r) : ℝ × ℝ)-x‖ := by
    have h := hRate p x (r,r) hxb (hball (hnorm r hr))
    have hVan : faceSlope rho (p,x) = 0 := by simp [faceSlope,hGrad]
    rw [hVan,sub_zero] at h
    exact h
  have hCoarse (r : ℝ) (hr : r ∈ J) :
      C*max ‖(p,x)-o‖ ‖(p,(r,r))-o‖ ≤ min H D :=
    (mul_le_mul_of_nonneg_left (max_le (hxNorm.trans_le (max_le hp hx)) (hnorm r hr)) hC).trans
      ((mul_le_mul_of_nonneg_left hRS hC).trans hCS)
  have hN (r : ℝ) (hr : r ∈ Icc x.1 x.2) : ‖((r,r) : ℝ × ℝ)-x‖ ≤ g₀ := by
    rw [Prod.norm_def,max_le_iff]
    change |r-x.1| ≤ g₀ ∧ |r-x.2| ≤ g₀
    exact ⟨by rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]; linarith only [hr.2],
      by rw [abs_of_nonpos (sub_nonpos.mpr hr.2)]; linarith only [hr.1]⟩
  have hneg : g x.1 < 0 := by
    have h := (hDiff x.1 hx₁I).trans
      (mul_le_mul ((hCoarse x.1 hx₁I).trans (min_le_right H D))
        (hN x.1 ⟨le_rfl,hOrder.le⟩) (norm_nonneg _) hD.le)
    have h' := (abs_le.mp h).2
    nlinarith only [h',mul_pos hD hg₀]
  have hpos : 0 < g x.2 := by
    have h := (hDiff x.2 hx₂I).trans
      (mul_le_mul ((hCoarse x.2 hx₂I).trans (min_le_left H D))
        (hN x.2 ⟨hOrder.le,le_rfl⟩) (norm_nonneg _) hH.le)
    have h' := (abs_le.mp h).1
    nlinarith only [h',mul_pos hH hg₀]
  have haX : a ∈ Icc x.1 x.2 := by
    constructor
    · exact le_of_not_gt fun h => hneg.not_ge (hZero ▸ (hmono.monotoneOn haI hx₁I h.le))
    · exact le_of_not_gt fun h => hpos.not_ge (hZero ▸ (hmono.monotoneOn hx₂I haI h.le))
  have haNear : |a-k| ≤ ‖x-(k,k)‖ := abs_le.mpr
    ⟨((abs_le.mp hx₁).1).trans (sub_le_sub_right haX.1 _),
      (sub_le_sub_right haX.2 _).trans (abs_le.mp hx₂).2⟩
  have haNorm : ‖(p,(a,a))-o‖ ≤ max ‖p-(0,k)‖ ‖x-(k,k)‖ := by
    change ‖(p-(0,k),((a,a) : ℝ × ℝ)-(k,k))‖ ≤ _
    rw [Prod.norm_def,diagonal_depth_norm]
    exact max_le_max le_rfl haNear
  obtain ⟨hMin,hUnique⟩ := face_min_of_slope haI hZero hmono hderiv
  refine ⟨hMin,hUnique,?_⟩
  have hR' := (hDiff a haI).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (max_le hxNorm.le haNorm) hC) (norm_nonneg _))
  rw [show g a = 0 from hZero,zero_sub,abs_neg] at hR'
  have hFinal := hR'.trans (mul_le_mul_of_nonneg_left (hN a haX) (by positivity))
  have hden : 0 < 2*(H+D) := by positivity
  have hEq : 2*H*(a-x.1)+2*D*(a-x.2) = 2*(H+D)*(a-(H*x.1+D*x.2)/(H+D)) := by
    field_simp [show H+D ≠ 0 by positivity]
    ring
  rw [hEq,abs_mul,abs_of_pos hden] at hFinal
  have hFinal' := (le_div_iff₀' hden).mpr hFinal
  convert hFinal' using 1
  ring


private theorem square_product_rate {e a b A B x y : ℝ}
    (he : 0 ≤ e) (he1 : e ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : |x-a| ≤ A*e) (hy : |y-b| ≤ B*e) :
    |y*x^2-b*a^2| ≤ (B*(|a|+A)^2 + |b| * A*(2*|a|+A))*e := by
  have hX : |x| ≤ |a|+A := by
    calc
      |x| = |x-a+a| := by ring_nf
      _ ≤ |x-a|+|a| := abs_add_le _ _
      _ ≤ |a|+A := by linarith only [hx,mul_le_of_le_one_right hA he1]
  have hSum : |x+a| ≤ 2*|a|+A := (abs_add_le _ _).trans (by linarith only [hX])
  calc
    _ = |(y-b)*x^2+b*(x-a)*(x+a)| := by ring_nf
    _ ≤ |(y-b)*x^2|+|b*(x-a)*(x+a)| := abs_add_le _ _
    _ = |y-b| * |x|^2+|b| * |x-a| * |x+a| := by rw [abs_mul,abs_pow,abs_mul,abs_mul]
    _ ≤ (B*e)*(|a|+A)^2 + (|b| * (A*e))*(2*|a|+A) := by
      exact add_le_add
        (mul_le_mul hy (pow_le_pow_left₀ (abs_nonneg _) hX 2) (sq_nonneg _) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) hSum (abs_nonneg _) (by positivity))
    _ = _ := by ring

private theorem near_weighted_center {x : ℝ × ℝ} {q k H D d e B C : ℝ}
    (hH : 0 < H) (hD : 0 < D) (hd : 0 < d) (he1 : e ≤ 1)
    (hC : 0 ≤ C) (hBe : B*e ≤ 1/2)
    (hg : |x.2-x.1-d| ≤ B*e*d)
    (hq : |q-(H*x.1+D*x.2)/(H+D)| ≤ C*e*d) :
    |q-k| ≤ (4*C+1)*‖x-(k,k)‖ ∧
    ‖((q,q) : ℝ × ℝ)-x‖ ≤ (C+2)*d ∧
    |(q-x.2)/d+H/(H+D)| ≤ (C+H/(H+D)*B)*e := by
  let g := x.2-x.1
  let m := (H*x.1+D*x.2)/(H+D)
  let u := H/(H+D)
  let v := D/(H+D)
  have hden : H+D ≠ 0 := by positivity
  have hm : m = u*x.1+v*x.2 := by dsimp [m,u,v]; ring
  have huv : u+v = 1 := by dsimp [u,v]; field_simp
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hhalf := mul_le_mul_of_nonneg_right hBe hd.le
  have hg₁ : d/2 ≤ g := by linarith only [(abs_le.mp hg).1,hhalf]
  have hg₂ : g ≤ 2*d := by linarith only [(abs_le.mp hg).2,hhalf,hd]
  have hg₀ : 0 ≤ g := by linarith only [hg₁,hd]
  let N := ‖x-((k,k) : ℝ × ℝ)‖
  have hx₁ : |x.1-k| ≤ N := le_max_left _ _
  have hx₂ : |x.2-k| ≤ N := le_max_right _ _
  have hgN : g ≤ 2*N := by linarith only [(abs_le.mp hx₁).1,(abs_le.mp hx₂).2]
  have hdN : d ≤ 4*N := by linarith only [hg₁,hgN]
  have hmLeft : m-x.1 = v*g := by rw [hm]; linear_combination x.1*huv
  have hmRight : m-x.2 = -u*g := by rw [hm]; linear_combination x.2*huv
  have hmNear : |m-k| ≤ N := by
    have heq : m-k = u*(x.1-k)+v*(x.2-k) := by rw [hm]; linear_combination k*huv
    rw [heq]
    calc
      _ ≤ |u*(x.1-k)|+|v*(x.2-k)| := abs_add_le _ _
      _ ≤ u*N+v*N := by
        rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hv]
        exact add_le_add (mul_le_mul_of_nonneg_left hx₁ hu) (mul_le_mul_of_nonneg_left hx₂ hv)
      _ = N := by linear_combination N*huv
  have hqm : |q-m| ≤ C*d := hq.trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC he1) hd.le)
  have htriangle (z : ℝ) : |q-z| ≤ |q-m|+|m-z| := by
    have heq : q-z = q-m+(m-z) := by ring
    rw [heq]
    exact abs_add_le _ _
  have hqmN := hqm.trans (mul_le_mul_of_nonneg_left hdN hC)
  refine ⟨(htriangle k).trans ?_,?_,?_⟩
  · linarith only [add_le_add hqmN hmNear]
  · rw [Prod.norm_def,max_le_iff]
    change |q-x.1| ≤ _ ∧ |q-x.2| ≤ _
    have hU : u ≤ 1 := by linarith only [huv,hv]
    have hV : v ≤ 1 := by linarith only [huv,hu]
    have ha := (htriangle x.1).trans (add_le_add hqm (show |m-x.1| ≤ 2*d by
      rw [hmLeft, abs_of_nonneg (mul_nonneg hv hg₀)]
      exact (mul_le_of_le_one_left hg₀ hV).trans hg₂))
    have hb := (htriangle x.2).trans (add_le_add hqm (show |m-x.2| ≤ 2*d by
      rw [hmRight,neg_mul,abs_neg,abs_of_nonneg (mul_nonneg hu hg₀)]
      exact (mul_le_of_le_one_left hg₀ hU).trans hg₂))
    exact ⟨by linarith only [ha],by linarith only [hb]⟩
  · change |(q-x.2)/d+u| ≤ (C+u*B)*e
    have heq : (q-x.2)/d+u = ((q-m)-u*(g-d))/d := by
      apply (eq_div_iff hd.ne').2
      calc
        _ = q-x.2+u*d := by field_simp [hd.ne']
        _ = _ := by linear_combination hmRight
    rw [heq,abs_div,abs_of_pos hd,div_le_iff₀ hd]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hu]
    have hbnd := add_le_add hq (mul_le_mul_of_nonneg_left hg hu)
    change |q-m|+u*|g-d| ≤ C*e*d+u*(B*e*d) at hbnd
    convert hbnd using 1
    ring

private theorem compare_attained_values {E F : ℝ → ℝ} {I : Set ℝ} {m a scale c err : ℝ}
    (hm : m ∈ I) (ha : a ∈ I) (hE : IsMinOn E I m) (hF : IsMinOn F I a)
    (hs : 0 < scale)
    (hM : |(E m-F m)/scale-c| ≤ err) (hA : |(E a-F a)/scale-c| ≤ err) :
    |(E m-F a)/scale-c| ≤ err := by
  have hFa : F a ≤ F m := hF hm
  have hEm : E m ≤ E a := hE ha
  have hl := div_le_div_of_nonneg_right (sub_le_sub_left hFa (E m)) hs.le
  have hu := div_le_div_of_nonneg_right (sub_le_sub_right hEm (F a)) hs.le
  exact abs_le.mpr ⟨((abs_le.mp hM).1).trans (sub_le_sub_right hl c),
    (sub_le_sub_right hu c).trans (abs_le.mp hA).2⟩


private theorem correction_rate {rho k H D : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hrho : rho ∈ Ioo 0 1) (hk : 0 < k) (hDdef : D = radialCoefficient rho rho 1)
    (L A B : ℝ) (hL : 0 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let G := jointSeparation rho (0,k,k)
    ∃ S C : ℝ, 0 < S ∧ 0 ≤ C ∧
      ∀ (t w e d r : ℝ) (x : ℝ × ℝ),
        0 < t → 0 < d → 0 ≤ e → e ≤ 1 → L*e < S →
        t ≤ L*e → |w-k| ≤ L*e → ‖x-(k,k)‖ ≤ L*e → |r-k| ≤ L*e →
        ‖((r,r) : ℝ × ℝ)-x‖ ≤ A*d → |(r-x.2)/d+H/(H+D)| ≤ B*e →
        let F := movingJointProfile rho (t,w,r,r)-movingJointProfile rho (t,w,x)
        |(normalizedReferenceExcess rho w (t,x,(r,r))-F)/(t^2*d^2) -
          4*D^2*k^2*H^2/(G*(H+D)^2)| ≤ C*e := by
  intro G
  obtain ⟨M,S₁,hM,hS₁,hRate⟩ := contrast_rate hRoot hrho hk
  obtain ⟨hG,N,S₂,hN,hS₂,hGap⟩ := eigengap_rate hrho hk
  let c := 2*D*k/G
  let b := -(c*(H/(H+D)))
  let P := M*L*A+|c| * B
  let Q := N*L
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨min S₁ S₂,Q*(|b|+P)^2+|G| * P*(2*|b|+P),lt_min hS₁ hS₂,
    by positivity,?_⟩
  intro t w e d r x ht hd he he1 hS htN hwN hxN hrN hShift hRel F
  let o : CapRotation := (0,k,(k,k),(k,k))
  have hNorm {z : ℝ × ℝ} (hz : ‖z-(k,k)‖ ≤ L*e) : ‖(t,w,x,z)-o‖ ≤ L*e := by
    change ‖(t-0,w-k,x-(k,k),z-(k,k))‖ ≤ L*e
    rw [Prod.norm_def,Prod.norm_def,Prod.norm_def,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos ht]
    exact max_le htN (max_le hwN (max_le hxN hz))
  have hDiag : ‖((r,r) : ℝ × ℝ)-(k,k)‖ ≤ L*e := by rwa [diagonal_depth_norm]
  have hx := hNorm hxN
  have hr := hNorm hDiag
  have hBall {z : CapRotation} (hz : ‖z-o‖ ≤ L*e) : z ∈ Metric.ball o S₁ :=
    Metric.mem_ball.mpr (dist_eq_norm z o ▸ hz.trans_lt (hS.trans_le (min_le_left _ _)))
  have hDiff := hRate t w x (r,r) (hBall hx) (hBall hr)
  rw [← hDdef] at hDiff
  change |axisContrast rho (t,w,x,(r,r))-c*(r-x.2)| ≤ _ at hDiff
  have hDiff' := hDiff.trans (mul_le_mul (mul_le_mul_of_nonneg_left (max_le hx hr) hM) hShift
    (norm_nonneg _) (by positivity))
  let m := axisContrast rho (t,w,x,(r,r))/d
  have hScaled : |m-c*((r-x.2)/d)| ≤ M*L*A*e := by
    have hEq : m-c*((r-x.2)/d) = (axisContrast rho (t,w,x,(r,r))-c*(r-x.2))/d := by
      dsimp [m]
      ring
    rw [hEq,abs_div,abs_of_pos hd,div_le_iff₀ hd]
    convert hDiff' using 1
    ring
  have hErr : |m-b| ≤ P*e := by
    have heq : m-b = (m-c*((r-x.2)/d))+c*((r-x.2)/d+H/(H+D)) := by dsimp [b]; ring
    rw [heq]
    calc
      _ ≤ |m-c*((r-x.2)/d)|+|c*((r-x.2)/d+H/(H+D))| := abs_add_le _ _
      _ ≤ M*L*A*e+|c| * (B*e) :=
        add_le_add hScaled (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hRel (abs_nonneg _))
      _ = _ := by dsimp [P]; ring
  let p : Param := (t,w,r,r)
  let p₀ : Param := (0,k,k,k)
  have hp : ‖p-p₀‖ ≤ L*e := by
    change ‖(t-0,w-k,((r,r) : ℝ × ℝ)-(k,k))‖ ≤ L*e
    rw [Prod.norm_def,Prod.norm_def,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ht]
    exact max_le htN (max_le hwN hDiag)
  have hEigen := hGap p (Metric.mem_ball.mpr
    (dist_eq_norm p p₀ ▸ hp.trans_lt (hS.trans_le (min_le_right _ _))))
  have hEigen' : |eigenvalueGap rho p-G| ≤ Q*e := by
    simpa only [Q,mul_assoc] using hEigen.trans (mul_le_mul_of_nonneg_left hp hN)
  have hVal := square_product_rate he he1 hP hQ hErr hEigen'
  have hEq : (normalizedReferenceExcess rho w (t,x,(r,r))-F)/(t^2*d^2) =
      eigenvalueGap rho p*m^2 := by
    change (F+t^2*eigenvalueGap rho p*(axisContrast rho (t,w,x,(r,r)))^2-F)/(t^2*d^2) = _
    dsimp [m]
    field_simp [ht.ne',hd.ne']
    ring
  have hCoeff : G*b^2 = 4*D^2*k^2*H^2/(G*(H+D)^2) := by
    dsimp only [b,c]
    rw [neg_sq]
    by_cases hz : H+D = 0
    · simp [hz]
    · field_simp [hG.ne',hz]
      ring
  rw [hEq,← hCoeff]
  exact hVal


/-- Above contact, the direction-optimized upper-face threshold lies below the
fixed-reference threshold by the stated uniform leading-order correction. -/
theorem moving_cap_angular_threshold_shift :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap, weight, depth, direction) := input
      lineHessian (normalizeCost 1 0 weight cap) depth direction
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let G := jointSeparation rho (0,k,k)
    let f (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,y.1,y.2)
    let q (p : ℝ × ℝ) := sInf (f p '' cappedUnitDirections)
    ∃ (W : ℝ → ℝ) (R C δ : ℝ), W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧
      0 < R ∧ 0 ≤ C ∧ 0 < δ ∧
      ∀ t w : ℝ, 0 < t → t < δ → |w-k| < δ →
      (∃ y ∈ cappedUnitDirections, f (t,w) y = q (t,w) ∧
        ∀ z ∈ cappedUnitDirections, f (t,w) z = q (t,w) →
          z.1 = y.1 ∧ (z.1.2 = 1 ↔ w ≤ W t)) ∧
      ∀ y ∈ cappedUnitDirections, f (t,w) y = q (t,w) → W t < w →
        let x := scaledDepth t y.1
        let d := w-W t
        let E (r : ℝ) := normalizedReferenceExcess rho w (t,x,(r,r))
        let F (r : ℝ) := movingJointProfile rho (t,w,r,r)-movingJointProfile rho (t,w,x)
        let I := Icc (k-R) (k+R)
        ∃ m ∈ Ioo (k-R) (k+R), ∃ a ∈ Ioo (k-R) (k+R),
          IsMinOn E I m ∧ IsMinOn F I a ∧
          (∀ r ∈ I, E r = E m → r = m) ∧ (∀ r ∈ I, F r = F a → r = a) ∧
          |(E m-F a)/(t^2*d^2)-4*D^2*k^2*H^2/(G*(H+D)^2)| ≤ C*(t+|w-k|) := by
  intro readH rho hRoot k H D G f q
  obtain ⟨hrho,hA,_,hD,hk,_,hJac,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  have hH : 0 < H := by dsimp [H]; positivity
  have hJac' : (fderiv ℝ (movingGradient rho) ((0,k),(k,k))).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) = diagonalMap (2*H) (2*D) := by
    rw [show 2*H = 10*anchorScaleCoefficient rho 1 by dsimp [H]; ring]
    exact hJac
  obtain ⟨W,B,hW₀,_,hW,hB,hOpt,hGap⟩ := moving_cap_contact_face_rate (rho := rho) hRoot
  obtain ⟨U,Rₑ,Cₑ,T,hU₀,hU,hRₑ,hCₑ,hT,hUpper⟩ := moving_cap_upper_face_minimum (rho := rho) hRoot
  obtain ⟨s,a,V,hs₀,hs,ha₀,ha,_,_,hStat,hFace,_,_,hBranch⟩ :=
    contact_branch_values (k := k) hRoot rfl
  obtain ⟨S,Cᵣ,hS,hCᵣ,hReduced⟩ := reduced_face_minimum hrho hk hH hD hJac'
  obtain ⟨Ls,J,hJ,hLip⟩ := (hs.of_le (by norm_num)).exists_lipschitzOnWith
  let L := 1+(Ls : ℝ)
  have hL : 1 ≤ L := le_add_of_nonneg_right Ls.coe_nonneg
  let R := min Rₑ S
  have hR : 0 < R := lt_min hRₑ hS
  let M := Cₑ+2*Cᵣ*L
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let K := (4*M+1)*L
  have hK : 1 ≤ K := by
    dsimp [K]
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hM]) hL
  obtain ⟨P,C,hP,hC,hCorrection⟩ :=
    correction_rate (k := k) (H := H) (D := D) hRoot hrho hk rfl K (M+2)
      (M+H/(H+D)*B) (by positivity) (by positivity) (by positivity)
  let ε (p : ℝ × ℝ) := |p.1|+|p.2-k|
  have hε : Continuous ε := by unfold ε; fun_prop
  let bound := min T (min 1 (min (1/(2*(B+1))) (min (R/K) (P/K))))
  have hbound : 0 < bound := by dsimp [bound]; positivity
  have hSmall : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,k), ε p < bound := by
    apply hε.continuousAt.eventually_lt continuousAt_const
    simpa [ε] using hbound
  have hAnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,k), |a p-k| < R := by
    have h := (ha.continuousAt.tendsto).eventually (Metric.ball_mem_nhds (a (0,k)) hR)
    simpa only [ha₀,Metric.mem_ball,Real.dist_eq] using h
  have hBoth : ∀ᶠ v : ℝ × ℝ in 𝓝 (0,k), 0 < v.1 → (v.2 ≤ U v.1 ↔ v.2 ≤ W v.1) := by
    filter_upwards [hOpt,Metric.ball_mem_nhds ((0,k) : ℝ × ℝ) hT] with v hvOpt hv hvt
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,
      abs_of_pos hvt] at hv
    obtain ⟨y,hy,hyQ,hWy⟩ := hvOpt hvt
    obtain ⟨_,_,_,hUy⟩ := (hUpper v.1 v.2 hvt hv.1 hv.2).1
    exact ((hUy y hy hyQ).2).symm.trans ((hWy y hy hyQ).2)
  have hUT : Tendsto U (𝓝[>] 0) (𝓝 k) := by
    rw [show k = U 0 from hU₀.symm]
    exact hU.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hWT : Tendsto W (𝓝[>] 0) (𝓝 k) := by
    rw [show k = W 0 from hW₀.symm]
    exact hW.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hSame := nearby_lower_cuts_eq hUT hWT hBoth
  have hSame₁ : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → U t = W t :=
    eventually_nhdsWithin_iff.mp hSame
  have hSame₂ := continuous_fst.continuousAt (x := ((0,k) : ℝ × ℝ)) |>.eventually hSame₁
  have hResult : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,k), 0 < p.1 →
      (∃ y ∈ cappedUnitDirections, f p y = q p ∧
        ∀ z ∈ cappedUnitDirections, f p z = q p →
          z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      ∀ y ∈ cappedUnitDirections, f p y = q p → W p.1 < p.2 →
        let x := scaledDepth p.1 y.1
        let d := p.2-W p.1
        let E (r : ℝ) := normalizedReferenceExcess rho p.2 (p.1,x,(r,r))
        let F (r : ℝ) := movingJointProfile rho (p.1,p.2,r,r)-movingJointProfile rho (p.1,p.2,x)
        let I := Icc (k-R) (k+R)
        ∃ m ∈ Ioo (k-R) (k+R), ∃ a ∈ Ioo (k-R) (k+R),
          IsMinOn E I m ∧ IsMinOn F I a ∧
          (∀ r ∈ I, E r = E m → r = m) ∧ (∀ r ∈ I, F r = F a → r = a) ∧
          |(E m-F a)/(p.1^2*d^2)-4*D^2*k^2*H^2/(G*(H+D)^2)| ≤ C*(p.1+|p.2-k|) := by
    filter_upwards [hOpt,hGap,hStat,hFace,hBranch,hJ,hSmall,hAnear,hSame₂] with p hpOpt hpGap
      hpStat hpFace hpBranch hpJ hpSmall hpA hpSame
    intro ht
    refine ⟨hpOpt ht,?_⟩
    intro y hy hyQ hRight x d E F I
    let e := p.1+|p.2-k|
    have hd : 0 < d := sub_pos.mpr hRight
    have he : 0 ≤ e := by dsimp [e]; positivity
    have htE : p.1 ≤ e := le_add_of_nonneg_right (abs_nonneg _)
    have hwE : |p.2-k| ≤ e := le_add_of_nonneg_left ht.le
    have hpe : ‖p-(0,k)‖ ≤ e := by
      rw [Prod.norm_def]
      change max |p.1-0| |p.2-k| ≤ e
      rw [sub_zero,abs_of_pos ht]
      exact max_le htE hwE
    have hSml : e < bound := by simpa [ε,e,abs_of_pos ht] using hpSmall
    have he₁ : e ≤ 1 := hSml.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hBe : B*e ≤ 1/2 := by
      have h := hSml.le.trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
      change e ≤ 1/(2*(B+1)) at h
      have h' := (le_div_iff₀ (show 0 < 2*(B+1) by positivity)).mp h
      nlinarith only [h',he]
    have hKe : K*e < R := by
      have h := hSml.trans_le ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      change e < R/K at h
      exact mul_comm e K ▸ (lt_div_iff₀ (by positivity : 0 < K)).mp h
    have hKP : K*e < P := by
      have h := hSml.trans_le ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      change e < P/K at h
      exact mul_comm e K ▸ (lt_div_iff₀ (by positivity : 0 < K)).mp h
    have heT : e < T := hSml.trans_le (min_le_left _ _)
    obtain ⟨y₀,hy₀,hy₀Q,hClass⟩ := hpOpt ht
    have hyFace : y.1.2 ≠ 1 := fun hh => hRight.not_ge ((hClass y hy hyQ).2.mp hh)
    obtain ⟨_,_,_,hBranches⟩ := hpBranch ht
    obtain ⟨hV,hxs,_⟩ := hBranches y hy hyQ
    rw [ite_eq_right (mt hV.mpr hyFace)] at hxs
    have hGrad : movingGradient rho (p,x) = 0 := by
      change movingGradient rho (p,scaledDepth p.1 y.1) = 0
      rwa [hxs]
    have hg : |x.2-x.1-d| ≤ B*e*d := by
      simpa only [x,d,e,max_eq_right hd.le] using hpGap ht y hy hyQ
    have hGPos : x.1 < x.2 := by
      have hh := mul_le_mul_of_nonneg_right hBe hd.le
      linarith only [(abs_le.mp hg).1,hh,hd]
    have hXe : ‖x-(k,k)‖ ≤ L*e := by
      have hDist := hLip.dist_le_mul p hpJ (0,k) (mem_of_mem_nhds hJ)
      rw [dist_eq_norm,dist_eq_norm,hs₀,← hxs] at hDist
      exact hDist.trans (mul_le_mul (le_add_of_nonneg_left zero_le_one) hpe (norm_nonneg _) (by positivity))
    have hLe : L*e ≤ K*e := by
      apply mul_le_mul_of_nonneg_right _ he
      dsimp [K]
      exact le_mul_of_one_le_left (by positivity) (by linarith only [hM])
    have hEe : e ≤ K*e := le_mul_of_one_le_left he hK
    have hIR : I ⊆ Icc (k-Rₑ) (k+Rₑ) := Icc_subset_Icc
      (sub_le_sub_left (min_le_left _ _) _) (add_le_add_right (min_le_left _ _) _)
    obtain ⟨hClassU,hUpper'⟩ := hUpper p.1 p.2 ht (htE.trans_lt heT) (hwE.trans_lt heT)
    obtain ⟨yU,hyU,hyUQ,hUseU⟩ := hClassU
    have hURight : U p.1 < p.2 := lt_of_not_ge (mt (hUseU y hy hyQ).2.mpr hyFace)
    obtain ⟨m,_,hMinE,hUniqueE,hPosE,_⟩ := hUpper' y hy hyQ hURight
    have hClose : ∀ r : ℝ, |r-(H*x.1+D*x.2)/(H+D)| ≤ M*e*d →
        |r-k| ≤ K*e ∧ ‖((r,r) : ℝ × ℝ)-x‖ ≤ (M+2)*d ∧
        |(r-x.2)/d+H/(H+D)| ≤ (M+H/(H+D)*B)*e := by
      intro r hr
      obtain ⟨h1,h2,h3⟩ := near_weighted_center hH hD hd he₁ hM hBe hg hr
      refine ⟨h1.trans ?_,h2,h3⟩
      dsimp [K]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hXe (by positivity)
    have hPosE' : |m-(H*x.1+D*x.2)/(H+D)| ≤ M*e*d := by
      rw [hpSame ht] at hPosE
      exact hPosE.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith only [mul_nonneg hCᵣ (by positivity : 0 ≤ L)]) he)
        hd.le)
    have hUSlope : faceSlope rho (p,(a p,a p)) = 0 := hpFace
    obtain ⟨hMinF,hUniqueF,hPosF⟩ := hReduced hR (min_le_right _ _) p x (a p)
      (hpe.trans (hEe.trans hKe.le)) (hXe.trans (hLe.trans hKe.le)) hpA.le hGPos hGrad hUSlope
    have hPosF' : |a p-(H*x.1+D*x.2)/(H+D)| ≤ M*e*d := by
      have hg' : x.2-x.1 ≤ 2*d := by
        have hh := mul_le_mul_of_nonneg_right hBe hd.le
        linarith only [(abs_le.mp hg).2,hh,hd]
      have hmax : max ‖p-(0,k)‖ ‖x-(k,k)‖ ≤ L*e :=
        max_le (hpe.trans (le_mul_of_one_le_left he hL)) hXe
      calc
        _ ≤ _ := hPosF
        _ ≤ Cᵣ*(L*e)*(2*d) := mul_le_mul (mul_le_mul_of_nonneg_left hmax hCᵣ)
          hg' (sub_nonneg.mpr hGPos.le) (by positivity)
        _ ≤ _ := by dsimp [M]; nlinarith only [mul_nonneg (mul_nonneg hCₑ he) hd.le]
    obtain ⟨hmK,hmShift,hmRel⟩ := hClose m hPosE'
    obtain ⟨haK,haShift,haRel⟩ := hClose (a p) hPosF'
    have hMem (r : ℝ) (hr : |r-k| ≤ K*e) : r ∈ Ioo (k-R) (k+R) := by
      have h := abs_lt.mp (hr.trans_lt hKe)
      exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
    have hAt (r : ℝ) (hr : |r-k| ≤ K*e) (hSh : ‖((r,r) : ℝ × ℝ)-x‖ ≤ (M+2)*d)
        (hRel : |(r-x.2)/d+H/(H+D)| ≤ (M+H/(H+D)*B)*e) :
        |(E r-F r)/(p.1^2*d^2)-4*D^2*k^2*H^2/(G*(H+D)^2)| ≤ C*e :=
      hCorrection p.1 p.2 e d r x ht hd he he₁ hKP (htE.trans hEe) (hwE.trans hEe)
        (hXe.trans hLe) hr hSh hRel
    exact ⟨m,hMem m hmK,a p,hMem (a p) haK,hMinE.of_subset hIR,hMinF,
      (fun r hr => hUniqueE r (hIR hr)),hUniqueF,
      compare_attained_values (Ioo_subset_Icc_self (hMem m hmK))
        (Ioo_subset_Icc_self (hMem (a p) haK)) (hMinE.of_subset hIR) hMinF
        (by positivity) (hAt m hmK hmShift hmRel) (hAt (a p) haK haShift haRel)⟩
  obtain ⟨δ,hδ,hFin⟩ := Metric.eventually_nhds_iff_ball.mp hResult
  refine ⟨W,R,C,δ,hW₀,hW,hR,hC,hδ,?_⟩
  intro t w ht htδ hw
  apply hFin (t,w) _ ht
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_pos ht]
  exact ⟨htδ,hw⟩


end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.AngularThreshold

