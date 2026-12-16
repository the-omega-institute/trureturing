/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ReflectedEnergyLimit
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ReflectedEnergyLimit
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Uniform reflected Hessian limits at the centered upper-face threshold scale. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.AngularThreshold

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedEnergyLimit

noncomputable section

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open MovingCapWeakGap.ContactRegularity MovingCapWeakGap.ContactBranchDisagreementVolume
open MovingCapWeakGap.ContactBranchJointGeometry
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRateGeometry
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchVariableGeometry
  (CapRotation)
open MovingCapWeakGap.ContactProfile


open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.UpperFaceMinimum (referenceSmooth)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.UpperFaceMinimum (referenceEnergy eigenvalueGap_smooth differentiateSample sampleInclusion zeroScaleSample faceDerivative reference_face_difference reference_face_slice)
open MovingCapWeakGap.ContactCurve

private theorem reference_sample_derivative_zero {rho k : ℝ} (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) :
    ∀ᶠ b : Param in 𝓝 (0,k,k,k),
      movingGradient rho ((b.1,b.2.1),b.2.2) = 0 →
        (fderiv ℝ (referenceEnergy rho) (b.1,b.2.1,b.2.2,b.2.2)).comp sampleInclusion = 0 := by
  let o : Param := (0,k,k,k)
  let embed (b : Param) : CapRotation := (b.1,b.2.1,b.2.2,b.2.2)
  have hEmbed : Continuous embed := by unfold embed; fun_prop
  have hE : ContDiffAt ℝ 3 (referenceEnergy rho) (embed o) := referenceSmooth hRho hk
  obtain ⟨_,_,hU,hV⟩ := axis_coordinates_smooth hRho hk
  obtain ⟨hP,_,_,_⟩ := moving_joint_profile_smooth (w := k) (q := k) hRho hk
  have hGap := eigenvalueGap_smooth hRho hk
  filter_upwards [hEmbed.continuousAt.eventually (hE.eventually (by norm_num)),
    hP.eventually (by norm_num),hU.eventually (by norm_num),hV.eventually (by norm_num),
    hGap.eventually (by norm_num)] with b hEb hPb hUb hVb hGb
  intro hStationary
  let insert (z : ℝ × ℝ) : Param := (b.1,b.2.1,z)
  have hInsert : DifferentiableAt ℝ insert b.2.2 := by unfold insert; fun_prop
  have hU' := (hUb.differentiableAt (by norm_num : (3 : WithTop ℕ∞) ≠ 0)).comp b.2.2 hInsert
  have hV' := (hVb.differentiableAt (by norm_num : (3 : WithTop ℕ∞) ≠ 0)).comp b.2.2 hInsert
  have hG' := (hGb.differentiableAt (by norm_num : (3 : WithTop ℕ∞) ≠ 0)).comp b.2.2 hInsert
  let contrast (z : ℝ × ℝ) :=
    axisScaledMean rho (insert z)*axisGapCoord rho b-axisGapCoord rho (insert z)*axisScaledMean rho b
  have hC : DifferentiableAt ℝ contrast b.2.2 :=
    (hU'.mul_const _).sub (hV'.mul_const _)
  have hC0 : contrast b.2.2 = 0 := by dsimp [contrast,insert]; ring
  have hSqu : HasFDerivAt (𝕜 := ℝ) (fun z => (contrast z)^2) 0 b.2.2 := by
    simpa [hC0] using hC.hasFDerivAt.pow 2
  have hA : HasFDerivAt (𝕜 := ℝ) (fun z => (b.1^2*eigenvalueGap rho (insert z))*contrast z^2)
      0 b.2.2 := by
    simpa [hC0, Pi.mul_def] using (hG'.const_mul (b.1^2)).hasFDerivAt.mul hSqu
  have hPf := (hPb.differentiableAt (by norm_num : (3 : WithTop ℕ∞) ≠ 0)).comp b.2.2 hInsert
  have hP0 : fderiv ℝ (fun z => movingJointProfile rho (insert z)) b.2.2 = 0 :=
    depthGradient_eq_zero_iff.mp hStationary
  have hP' : HasFDerivAt (𝕜 := ℝ) (fun z => movingJointProfile rho (insert z)-movingJointProfile rho b)
      0 b.2.2 := by
    have h := hPf.hasFDerivAt
    change HasFDerivAt (fun z => movingJointProfile rho (insert z))
      (fderiv ℝ (fun z => movingJointProfile rho (insert z)) b.2.2) b.2.2 at h
    rw [hP0] at h
    exact h.sub_const _
  have hDeriv : HasFDerivAt (𝕜 := ℝ) (fun z => normalizedReferenceExcess rho b.2.1 (b.1,b.2.2,z))
      0 b.2.2 := by
    have hSum := hP'.add hA
    rw [add_zero] at hSum
    exact hSum
  have hEq := differentiateSample b.1 b.2.1 b.2.2 b.2.2
    (hEb.differentiableAt (by norm_num : (3 : WithTop ℕ∞) ≠ 0))
  change fderiv ℝ (fun z => normalizedReferenceExcess rho b.2.1 (b.1,b.2.2,z)) b.2.2 = _ at hEq
  rw [hDeriv.fderiv] at hEq
  exact hEq.symm


open MovingCapWeakGap.ContactBranchActiveRateGeometry
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchVariableGeometry (cap_rotation_sample_difference)
private def secondCoordinate : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem secondCoordinateDerivative {rho k A D : ℝ}
    (hDiff : DifferentiableAt ℝ (movingGradient rho) ((0,k),(k,k)))
    (hJac : (fderiv ℝ (movingGradient rho) ((0,k),(k,k))).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) = diagonalMap (10*A) (2*D)) :
    fderiv ℝ (fun z => secondCoordinate (movingGradient rho ((0,k),z))) (k,k) =
      secondCoordinate.comp (diagonalMap (10*A) (2*D)) := by
  let includeZ := ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)
  have hIncl : HasFDerivAt (fun z : ℝ × ℝ => ((0,k),z)) includeZ (k,k) := by
    convert includeZ.hasFDerivAt.const_add (((0,k),(0,0)) : (ℝ × ℝ) × (ℝ × ℝ)) using 1
    ext <;> simp [includeZ]
  have hComp := secondCoordinate.hasFDerivAt.comp (k,k) (hDiff.hasFDerivAt.comp (k,k) hIncl)
  change fderiv ℝ (secondCoordinate ∘ movingGradient rho ∘ Prod.mk (0,k)) (k,k) = _
  rw [hComp.fderiv]
  rw [show (fderiv ℝ (movingGradient rho) ((0,k),(k,k))).comp includeZ =
    diagonalMap (10*A) (2*D) from hJac]

private noncomputable def referenceEnergy (rho : ℝ) (p : CapRotation) : ℝ :=
  normalizedReferenceExcess rho p.2.1 (p.1,p.2.2.1,p.2.2.2)

private noncomputable def normalDerivative (rho : ℝ) (p : CapRotation) : ℝ :=
  fderiv ℝ (referenceEnergy rho) p (sampleInclusion (0,1))

private theorem zeroScaleNormal {rho k : ℝ} (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) :
    (fun z => normalDerivative rho (0,k,(k,k),z)) =ᶠ[𝓝 ((k,k) : ℝ × ℝ)]
      (fun z => secondCoordinate (movingGradient rho ((0,k),z))) := by
  let embed (z : ℝ × ℝ) : CapRotation := (0,k,(k,k),z)
  let profile (z : ℝ × ℝ) := movingJointProfile rho (0,k,z)
  have hEmbed : Continuous embed := by unfold embed; fun_prop
  have hReference : ContDiffAt ℝ 3 (referenceEnergy rho) (embed (k,k)) :=
    referenceSmooth hRho hk
  have hProfile : ContDiffAt ℝ 3 profile (k,k) := by
    have hRaw := (moving_joint_profile_smooth (w := k) (q := k) hRho hk).1
    let insert (z : ℝ × ℝ) : Param := (0,k,z)
    have hInsert : ContDiffAt ℝ 3 insert (k,k) := by unfold insert; fun_prop
    exact hRaw.comp (k,k) hInsert
  filter_upwards [hEmbed.continuousAt.eventually (hReference.eventually (by norm_num)),
    hProfile.eventually (by norm_num)] with z he hp
  have hEdiff := he.differentiableAt (by norm_num : (3 : WithTop ℕ∞) ≠ 0)
  have hPdiff := hp.differentiableAt (by norm_num : (3 : WithTop ℕ∞) ≠ 0)
  have hSample := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1))
    (differentiateSample 0 k (k,k) z hEdiff)
  change (fderiv ℝ (fun q => normalizedReferenceExcess rho k (0,(k,k),q)) z) (0,1) =
    normalDerivative rho (embed z) at hSample
  change normalDerivative rho (embed z) = _
  rw [← hSample, zeroScaleSample rho k (k,k) z hPdiff]
  rfl

private theorem normalDerivativeSmooth {rho k : ℝ} (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) :
    ContDiffAt ℝ 2 (normalDerivative rho) (0,k,(k,k),(k,k)) := by
  exact ((referenceSmooth hRho hk).fderiv_right
    (by norm_num : (2 : WithTop ℕ∞)+1 ≤ 3)).clm_apply contDiffAt_const

private theorem normalDerivativeJacobian {rho k A D : ℝ} (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0)
    (hJac : (fderiv ℝ (movingGradient rho) ((0,k),(k,k))).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) = diagonalMap (10*A) (2*D)) :
    (fderiv ℝ (normalDerivative rho) (0,k,(k,k),(k,k))).comp sampleInclusion =
      secondCoordinate.comp (diagonalMap (10*A) (2*D)) := by
  have hSmooth := normalDerivativeSmooth hRho hk
  have hDiff := hSmooth.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  rw [← differentiateSample 0 k (k,k) (k,k) hDiff, (zeroScaleNormal hRho hk).fderiv_eq]
  exact secondCoordinateDerivative
    ((moving_gradient_smooth (w := k) (q := k) hRho hk).differentiableAt (by norm_num)) hJac


private theorem reference_normal_difference {rho k A D : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0)
    (hJac : (fderiv ℝ (movingGradient rho) ((0,k),(k,k))).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) = diagonalMap (10*A) (2*D)) :
    let o : CapRotation := (0,k,(k,k),(k,k))
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ t w x y z,
      (t,w,x,y) ∈ Metric.ball o R → (t,w,x,z) ∈ Metric.ball o R →
      |normalDerivative rho (t,w,x,z) - normalDerivative rho (t,w,x,y)
        - (2*D*(z.2-y.2))| ≤
        C * max ‖(t,w,x,y)-o‖ ‖(t,w,x,z)-o‖ * ‖z-y‖ := by
  intro o
  obtain ⟨C,R,hC,hR,hRate⟩ := two_point_rate (normalDerivativeSmooth hRho hk)
  refine ⟨C,R,hC,hR,?_⟩
  intro t w x y z hy hz
  have hDiff : (t,w,x,z)-(t,w,x,y) = sampleInclusion (z-y) := by
    ext <;> simp [sampleInclusion]
  have hNorm : ‖(t,w,x,z)-(t,w,x,y)‖ = ‖z-y‖ := by
    rw [hDiff]
    simp [sampleInclusion, Prod.norm_def]
  have hModel : fderiv ℝ (normalDerivative rho) o ((t,w,x,z)-(t,w,x,y)) =
        2*D*(z.2-y.2) := by
    rw [hDiff]
    change ((fderiv ℝ (normalDerivative rho) o).comp sampleInclusion) (z-y) = _
    rw [normalDerivativeJacobian hRho hk hJac]
    simp [secondCoordinate, diagonalMap]
  simpa only [o, Real.norm_eq_abs, hModel, hNorm] using hRate (t,w,x,y) hy (t,w,x,z) hz


private theorem scaled_normal_rate {rho k H D : ℝ}
    (hρ : rho ∈ Ioo 0 1) (hk : k ≠ 0) (hD : 0 < D)
    (hJac : (fderiv ℝ (movingGradient rho) ((0,k),(k,k))).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) = diagonalMap (10*(H/5)) (2*D)) :
    let o : CapRotation := (0,k,(k,k),(k,k))
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ (t w : ℝ) (x : ℝ × ℝ) (m d ε M L : ℝ),
      0 < d → 0 ≤ M → (t,w,x,x) ∈ Metric.ball o R →
      (t,w,x,(m,m)) ∈ Metric.ball o R →
      movingGradient rho ((t,w),x) = 0 →
      max ‖(t,w,x,x)-o‖ ‖(t,w,x,(m,m))-o‖ ≤ ε →
      ‖(m,m)-x‖ ≤ M*d →
      |(m-x.2)/d+H/(H+D)| ≤ L*ε →
      |normalDerivative rho (t,w,x,(m,m))/d+2*D*(H/(H+D))| ≤
        (C*M+2*D*L)*ε := by
  intro o
  obtain ⟨C,R,hC,hR,hRate⟩ := reference_normal_difference hρ hk hJac
  obtain ⟨S,hS,hZero⟩ := Metric.eventually_nhds_iff_ball.mp (reference_sample_derivative_zero hρ hk)
  refine ⟨C,min R S,hC,lt_min hR hS,?_⟩
  intro t w x m d ε M L hd hM hX hM' hStation hε hDepth hProj
  have hX₀ : ((t,w,x) : Param) ∈ Metric.ball (0,k,k,k) S := by
    have hh := (Metric.ball_subset_ball (min_le_right R S) hX)
    rw [Metric.mem_ball,dist_eq_norm] at hh ⊢
    exact lt_of_le_of_lt
      (show ‖((t,w,x) : Param)-(0,k,k,k)‖ ≤ ‖((t,w,x,x) : CapRotation)-o‖ by
        simp only [o,Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
        exact max_le_max_left _ (max_le_max_left _ (le_max_left _ _))) hh
  have hBase : normalDerivative rho (t,w,x,x) = 0 := by
    have hz := congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ => T (0,1)) (hZero (t,w,x) hX₀ hStation)
    exact hz
  have hRaw := hRate t w x x (m,m)
    ((Metric.ball_subset_ball (min_le_left R S)) hX)
    ((Metric.ball_subset_ball (min_le_left R S)) hM')
  rw [hBase,sub_zero] at hRaw
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans ((le_max_left _ _).trans hε)
  have hRaw' : |normalDerivative rho (t,w,x,(m,m))-2*D*(m-x.2)| ≤ C*ε*(M*d) :=
    hRaw.trans (mul_le_mul (mul_le_mul_of_nonneg_left hε hC) hDepth (norm_nonneg _) (by positivity))
  have hDiv : |normalDerivative rho (t,w,x,(m,m))/d-2*D*((m-x.2)/d)| ≤ C*ε*M := by
    rw [show normalDerivative rho (t,w,x,(m,m))/d-2*D*((m-x.2)/d) =
      (normalDerivative rho (t,w,x,(m,m))-2*D*(m-x.2))/d by ring]
    rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
    convert hRaw' using 1 <;> ring
  rw [show normalDerivative rho (t,w,x,(m,m))/d+2*D*(H/(H+D)) =
    (normalDerivative rho (t,w,x,(m,m))/d-2*D*((m-x.2)/d))+
    (2*D)*((m-x.2)/d+H/(H+D)) by ring]
  calc
    _ ≤ |normalDerivative rho (t,w,x,(m,m))/d-2*D*((m-x.2)/d)| +
      |(2*D)*((m-x.2)/d+H/(H+D))| := abs_add_le _ _
    _ ≤ C*ε*M+(2*D)*(L*ε) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2*D)]
      exact add_le_add hDiv (mul_le_mul_of_nonneg_left hProj (by positivity))
    _ = _ := by ring


private theorem segment_quadratic_error (f slope : ℝ → ℝ) (m step a err : ℝ)
    (hSlope : ∀ q ∈ Icc (min m (m+step)) (max m (m+step)), HasDerivAt f (slope q) q)
    (hErr : ∀ q ∈ Icc (min m (m+step)) (max m (m+step)),
      |slope q - 2*a*(q-m)| ≤ err*|q-m|) :
    |f (m+step)-f m-a*step^2| ≤ err*step^2 := by
  let path (v : ℝ) := m+v*step
  let g (v : ℝ) := f (path v)-a*(v*step)^2
  let remainder (v : ℝ) := (slope (path v)-2*a*(v*step))*step
  have hPathMem (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
      path v ∈ Icc (min m (m+step)) (max m (m+step)) := by
    have hA : m ∈ Icc (min m (m+step)) (max m (m+step)) := ⟨min_le_left _ _, le_max_left _ _⟩
    have hB : m+step ∈ Icc (min m (m+step)) (max m (m+step)) := ⟨min_le_right _ _, le_max_right _ _⟩
    have hb := (convex_Icc _ _) hA hB (sub_nonneg.mpr hv.2) hv.1 (sub_add_cancel 1 v)
    convert hb using 1 <;> dsimp [path] <;> ring
  have hG (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : HasDerivAt g (remainder v) v := by
    have hP : HasDerivAt path step v := by
      simpa only [path,id_eq,one_mul] using ((hasDerivAt_id v).mul_const step).const_add m
    have hf := (hSlope (path v) (hPathMem v hv)).comp v hP
    have hSq := (((hasDerivAt_id v).mul_const step).pow 2).const_mul a
    convert hf.sub hSq using 1
    · funext q
      rfl
    · simp only [remainder,id_eq,one_mul,Nat.cast_ofNat]
      ring
  have hCont : ContinuousOn g (Icc 0 1) := fun v hv => (hG v hv).continuousAt.continuousWithinAt
  have hDiff : DifferentiableOn ℝ g (Ioo 0 1) := fun v hv =>
    (hG v (Ioo_subset_Icc_self hv)).differentiableAt.differentiableWithinAt
  obtain ⟨c,hc,hC⟩ := exists_deriv_eq_slope g zero_lt_one hCont hDiff
  rw [(hG c (Ioo_subset_Icc_self hc)).deriv,sub_zero,div_one] at hC
  have hIdentity : f (m+step)-f m-a*step^2 = remainder c := by
    rw [hC]
    simp [g,path]
    ring
  rw [hIdentity]
  have hE := hErr (path c) (hPathMem c (Ioo_subset_Icc_self hc))
  have hSub : path c-m = c*step := by dsimp [path]; ring
  rw [hSub,abs_mul,abs_of_pos hc.1] at hE
  have hNonneg : 0 ≤ err*(c*|step|) := (abs_nonneg _).trans hE
  have hUnit : err*(c*|step|) ≤ err*|step| := by
    by_cases hs : step = 0
    · simp [hs]
    have hPos := mul_pos hc.1 (abs_pos.mpr hs)
    have he : 0 ≤ err := nonneg_of_mul_nonneg_left hNonneg hPos
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hc.2.le) he
  dsimp only [remainder]
  rw [abs_mul]
  calc
    _ ≤ (err*|step|)*|step| := mul_le_mul_of_nonneg_right (hE.trans hUnit) (abs_nonneg _)
    _ = _ := by rw [mul_assoc, ← sq, sq_abs]


private theorem face_quadratic_rate {rho k H D : ℝ}
    (hρ : rho ∈ Ioo 0 1) (hk : k ≠ 0)
    (hJac : (fderiv ℝ (movingGradient rho) ((0,k),(k,k))).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) = diagonalMap (10*(H/5)) (2*D)) :
    let o : CapRotation := (0,k,(k,k),(k,k))
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧
      ∀ (t w : ℝ) (x : ℝ × ℝ) (m step ε : ℝ),
        let E (q : ℝ) := normalizedReferenceExcess rho w (t,x,(q,q))
        IsLocalMin E m →
        (∀ q ∈ Icc (min m (m+step)) (max m (m+step)),
          (t,w,x,(q,q)) ∈ Metric.ball o R ∧ ‖(t,w,x,(q,q))-o‖ ≤ ε) →
        |E (m+step)-E m-(H+D)*step^2| ≤ C*ε*step^2 := by
  intro o
  obtain ⟨C,R,hC,hR,hRate⟩ := reference_face_difference hρ hk hJac
  have hSmooth := (referenceSmooth hρ hk).eventually (by norm_num)
  obtain ⟨S,hS,hDiff⟩ := Metric.eventually_nhds_iff_ball.mp hSmooth
  refine ⟨C,min R S,hC,lt_min hR hS,?_⟩
  intro t w x m step ε E hMin hAll
  let I := Icc (min m (m+step)) (max m (m+step))
  let slope (q : ℝ) := faceDerivative rho (t,w,x,(q,q))
  have hm : m ∈ I := ⟨min_le_left _ _,le_max_left _ _⟩
  have hd (q : ℝ) (hq : q ∈ I) : HasDerivAt E (slope q) q := by
    have hqS := Metric.ball_subset_ball (min_le_right R S) (hAll q hq).1
    exact reference_face_slice ((hDiff (t,w,x,(q,q)) hqS).differentiableAt (by norm_num))
  have h0 : slope m = 0 := hMin.hasDerivAt_eq_zero (hd m hm)
  refine segment_quadratic_error E slope m step (H+D) (C*ε) hd ?_
  intro q hq
  have hmR := Metric.ball_subset_ball (min_le_left R S) (hAll m hm).1
  have hqR := Metric.ball_subset_ball (min_le_left R S) (hAll q hq).1
  have h := hRate t w x (m,m) (q,q) hmR hqR
  change |slope q-slope m-(10*(H/5)*(q-m)+2*D*(q-m))| ≤
    C*max ‖(t,w,x,(m,m))-o‖ ‖(t,w,x,(q,q))-o‖*‖((q,q) : ℝ × ℝ)-(m,m)‖ at h
  rw [h0,sub_zero,show 10*(H/5)*(q-m)+2*D*(q-m) = 2*(H+D)*(q-m) by ring] at h
  rw [show ‖((q,q) : ℝ × ℝ)-(m,m)‖ = |q-m| by
    simp [Prod.norm_def,Real.norm_eq_abs]] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (max_le (hAll m hm).2 (hAll q hq).2) hC) (abs_nonneg _))


private theorem inward_linear_error (f slope : ℝ → ℝ) (m step base err : ℝ)
    (hSlope : ∀ q ∈ Icc (min m (m+step)) (max m (m+step)), HasDerivAt f (slope q) q)
    (hErr : ∀ q ∈ Icc (min m (m+step)) (max m (m+step)), |slope q-base| ≤ err) :
    |f (m+step)-f m-base*step| ≤ err*|step| := by
  let path (v : ℝ) := m+v*step
  let g (v : ℝ) := f (path v)-v*(base*step)
  let remainder (v : ℝ) := (slope (path v)-base)*step
  have hPathMem (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
      path v ∈ Icc (min m (m+step)) (max m (m+step)) := by
    have hA : m ∈ Icc (min m (m+step)) (max m (m+step)) := ⟨min_le_left _ _, le_max_left _ _⟩
    have hB : m+step ∈ Icc (min m (m+step)) (max m (m+step)) := ⟨min_le_right _ _, le_max_right _ _⟩
    have hb := (convex_Icc _ _) hA hB (sub_nonneg.mpr hv.2) hv.1 (sub_add_cancel 1 v)
    convert hb using 1
    dsimp [path]
    ring
  have hG (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : HasDerivAt g (remainder v) v := by
    have hP : HasDerivAt path step v := by
      simpa only [path,id_eq,one_mul] using ((hasDerivAt_id v).mul_const step).const_add m
    have hf := (hSlope (path v) (hPathMem v hv)).comp v hP
    have hL := (hasDerivAt_id v).mul_const (base*step)
    convert hf.sub hL using 1
    · funext q
      rfl
    · simp only [remainder,id_eq,one_mul]
      ring
  have hCont : ContinuousOn g (Icc 0 1) := fun v hv => (hG v hv).continuousAt.continuousWithinAt
  have hDiff : DifferentiableOn ℝ g (Ioo 0 1) := fun v hv =>
    (hG v (Ioo_subset_Icc_self hv)).differentiableAt.differentiableWithinAt
  obtain ⟨c,hc,hC⟩ := exists_deriv_eq_slope g zero_lt_one hCont hDiff
  rw [(hG c (Ioo_subset_Icc_self hc)).deriv,sub_zero,div_one] at hC
  have hIdentity : f (m+step)-f m-base*step = remainder c := by
    rw [hC]
    simp [g,path]
    ring
  rw [hIdentity]
  dsimp only [remainder]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hErr (path c) (hPathMem c (Ioo_subset_Icc_self hc))) (abs_nonneg _)

private theorem inward_reference_slice {rho t w r q : ℝ} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (referenceEnergy rho) (t,w,x,(r,q))) :
    HasDerivAt (fun y => normalizedReferenceExcess rho w (t,x,(r,y)))
      (normalDerivative rho (t,w,x,(r,q))) q := by
  let line (y : ℝ) : ℝ × ℝ := (r,y)
  let embed (z : ℝ × ℝ) : CapRotation := (t,w,x,z)
  have hP : HasDerivAt line ((0,1) : ℝ × ℝ) q :=
    (hasDerivAt_const q r).prodMk (hasDerivAt_id q)
  have hMap : HasFDerivAt embed sampleInclusion (r,q) := by
    have hEq : (fun z : ℝ × ℝ => (t,w,x,(0,0)) + sampleInclusion z) = embed := by
      funext z
      ext <;> simp [embed,sampleInclusion]
    have h := (sampleInclusion.hasFDerivAt (x := (r,q))).const_add ((t,w,x,(0,0)) : CapRotation)
    rw [hEq] at h
    exact h
  have hEmbed : HasDerivAt (embed ∘ line) (sampleInclusion (0,1)) q :=
    hMap.comp_hasDerivAt_of_eq q hP rfl
  change HasDerivAt (referenceEnergy rho ∘ embed ∘ line)
    (fderiv ℝ (referenceEnergy rho) (embed (line q)) (sampleInclusion (0,1))) q
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq q hEmbed rfl


private theorem inward_reference_rate {rho k H D : ℝ}
    (hρ : rho ∈ Ioo 0 1) (hk : k ≠ 0) (hD : 0 ≤ D)
    (hJac : (fderiv ℝ (movingGradient rho) ((0,k),(k,k))).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) = diagonalMap (10*(H/5)) (2*D)) :
    let o : CapRotation := (0,k,(k,k),(k,k))
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ (t w : ℝ) (x : ℝ × ℝ) (m r η : ℝ),
      (t,w,x,(m,m)) ∈ Metric.ball o R →
      (∀ q ∈ Icc (min r (r+η)) (max r (r+η)), (t,w,x,(r,q)) ∈ Metric.ball o R) →
      let E (q : ℝ) := normalizedReferenceExcess rho w (t,x,(r,q))
      |E (r+η)-E r-normalDerivative rho (t,w,x,(m,m))*η| ≤
        C*(|r-m|+|η|)*|η| := by
  intro o
  obtain ⟨C,R,hC,hR,hRate⟩ := reference_normal_difference hρ hk hJac
  obtain ⟨S,hS,hDiff⟩ := Metric.eventually_nhds_iff_ball.mp
    ((referenceSmooth hρ hk).eventually (by norm_num))
  let T := min 1 (min R S)
  have hT : 0 < T := lt_min zero_lt_one (lt_min hR hS)
  have hTR : T ≤ R := (min_le_right _ _).trans (min_le_left _ _)
  have hTS : T ≤ S := (min_le_right _ _).trans (min_le_right _ _)
  have hT1 : T ≤ 1 := min_le_left _ _
  refine ⟨C+2*D,T,by positivity,hT,?_⟩
  intro t w x m r η hm hn E
  suffices hDlt : ∀ q ∈ Icc (min r (r+η)) (max r (r+η)),
      |normalDerivative rho (t,w,x,(r,q))-normalDerivative rho (t,w,x,(m,m))| ≤
        (C+2*D)*(|r-m|+|η|) by
    apply inward_linear_error E (fun q => normalDerivative rho (t,w,x,(r,q)))
      r η (normalDerivative rho (t,w,x,(m,m))) ((C+2*D)*(|r-m|+|η|))
        _ hDlt
    intro q hq
    exact inward_reference_slice
      ((hDiff (t,w,x,(r,q)) (Metric.ball_subset_ball hTS (hn q hq))).differentiableAt (by norm_num))
  intro q hq
  have hStep : |q-r| ≤ |η| := by
    rcases le_total (0:ℝ) η with hη|hη
    · have h : r ≤ r+η := by linarith
      rw [min_eq_left h,max_eq_right h] at hq
      rw [abs_of_nonneg hη]
      exact abs_le.mpr ⟨by linarith only [hq.1,hη],by linarith only [hq.2]⟩
    · have h : r+η ≤ r := by linarith
      rw [min_eq_right h,max_eq_left h] at hq
      rw [abs_of_nonpos hη]
      exact abs_le.mpr ⟨by linarith only [hq.1],by linarith only [hq.2,hη]⟩
  have hQ : |q-m| ≤ |r-m|+|η| := by
    calc
      _ = |(q-r)+(r-m)| := by congr 1; ring
      _ ≤ |q-r|+|r-m| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hNorm : ‖((r,q) : ℝ × ℝ)-(m,m)‖ ≤ |r-m|+|η| := by
    change max |r-m| |q-m| ≤ _
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) hQ
  have hClose (z : CapRotation) (hz : z ∈ Metric.ball o T) : ‖z-o‖ ≤ 1 := by
    rw [Metric.mem_ball,dist_eq_norm] at hz
    exact hz.le.trans hT1
  have hRaw := hRate t w x (m,m) (r,q)
    (Metric.ball_subset_ball hTR hm) (Metric.ball_subset_ball hTR (hn q hq))
  have hRaw' := hRaw.trans (mul_le_mul
    (mul_le_of_le_one_right hC (max_le (hClose _ hm) (hClose _ (hn q hq)))) hNorm
    (norm_nonneg _) hC)
  let u := normalDerivative rho (t,w,x,(r,q))-normalDerivative rho (t,w,x,(m,m))
  calc
    |u| = |(u-2*D*(q-m))+2*D*(q-m)| := by rw [sub_add_cancel]
    _ ≤ |u-2*D*(q-m)|+|2*D*(q-m)| := abs_add_le _ _
    _ ≤ C*(|r-m|+|η|)+2*D*(|r-m|+|η|) := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*D)]
      exact add_le_add hRaw' (mul_le_mul_of_nonneg_left hQ (by positivity))
    _ = _ := by ring


private theorem combine_scaled_even_estimates
    {E : (ℝ × ℝ) → ℝ} {J H D t d m u v A B C ε : ℝ}
    (ht : 0 < t) (hd : 0 < d) :
    let h := t*d*u
    let n := t^2*d*v
    let r := m+h
    let a := 2*D*(H/(H+D))
    |E (r,r)-E (m,m)-(H+D)*h^2| ≤ A*ε*h^2 →
    |E (r,r+n)-E (r,r)-J*n| ≤ B*(|h|+|n|)*|n| →
    |J/d+a| ≤ C*ε →
    |(E (r,r+n)-E (m,m))/(t^2*d^2)-((H+D)*u^2-a*v)| ≤
      A*ε*u^2+B*(t*|u|+t^2*|v|)*|v|+C*ε*|v| := by
  intro h n r a hTan hIn hSlope
  let s := t^2*d^2
  have hs : 0 < s := by dsimp [s]; positivity
  let T := E (r,r)-E (m,m)-(H+D)*h^2
  let V := E (r,r+n)-E (r,r)-J*n
  have hsTan : h^2 = s*u^2 := by dsimp [h,s]; ring
  have hsIn : (|h|+|n|)*|n| = s*(t*|u|+t^2*|v|)*|v| := by
    dsimp [h,n,s]
    simp only [abs_mul,abs_of_pos ht,abs_of_pos hd,abs_of_nonneg (sq_nonneg t)]
    ring
  have hEq : (E (r,r+n)-E (m,m))/s-((H+D)*u^2-a*v) =
      (T+V)/s+(J/d+a)*v := by
    dsimp [T,V,h,n,s]
    field_simp [ht.ne',hd.ne']
    ring
  change |(E (r,r+n)-E (m,m))/s-((H+D)*u^2-a*v)| ≤ _
  rw [hEq]
  have h1 : |T|/s ≤ A*ε*u^2 := by
    apply (div_le_iff₀ hs).mpr
    change |E (r,r)-E (m,m)-(H+D)*h^2| ≤ A*ε*u^2*s
    calc
      _ ≤ A*ε*h^2 := hTan
      _ = _ := by rw [hsTan]; ring
  have h2 : |V|/s ≤ B*(t*|u|+t^2*|v|)*|v| := by
    apply (div_le_iff₀ hs).mpr
    calc
      _ ≤ B*(|h|+|n|)*|n| := hIn
      _ = _ := by rw [mul_assoc,hsIn]; ring
  calc
    _ ≤ |(T+V)/s|+|(J/d+a)*v| := abs_add_le _ _
    _ ≤ (|T|/s+|V|/s)+C*ε*|v| := by
      rw [abs_div,abs_of_pos hs,abs_mul,← add_div]
      exact add_le_add
        ((div_le_div_iff_of_pos_right hs).mpr (abs_add_le _ _))
        (mul_le_mul_of_nonneg_right hSlope (abs_nonneg _))
    _ ≤ _ := add_le_add (add_le_add h1 h2) le_rfl


open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction WeightedCappedLimit MovingCapWeakGap.ContactBranchSmallExcess

private theorem sampled_mix_near_reference {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hρ : rho ∈ Ioo 0 1) (hk : 0 < k) :
    let o : CapRotation := (0,k,(k,k),(k,k))
    let D := radialCoefficient rho rho 1
    ∀ ε > 0, ∃ R > 0, ∀ (t w : ℝ) (x z : ℝ × ℝ) (d : ℝ),
      (t,w,x,x) ∈ Metric.ball o R → (t,w,x,z) ∈ Metric.ball o R →
      0 < capSep rho (t,w,x) → 0 < d →
      |scaledRotatedMixed rho w (t,x,z)/d - 2*D*k*((z.2-x.2)/d)| ≤
        ε*(‖z-x‖/d) := by
  intro o D ε hε
  obtain ⟨R,hR,hMix⟩ := cap_rotation_sample_difference hρ hk ε hε
  refine ⟨R,hR,?_⟩
  intro t w x z d hRef hZ hSep hd
  let u := d⁻¹ • (z-x)
  have hz : z-x = d • u := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  have hh := hMix t w x z hRef hZ hd u hz
  have hZero := scaled_rotated_mixed_at_ref hSep
  change scaledRotatedMixed rho w (t,x,x) = 0 at hZero
  have hid := radial_mixed_identity hRoot hρ
  have hCoeff : -(rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2)) = 2*D := by
    dsimp [D]
    rw [← neg_div]
    convert hid using 1
    ring
  change |(scaledRotatedMixed rho w (t,x,z)-scaledRotatedMixed rho w (t,x,x))/d -
      k*(-(rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2)))*u.2| ≤ ε*‖u‖ at hh
  rw [hZero, sub_zero, hCoeff] at hh
  have hu₂ : u.2 = (z.2-x.2)/d := by dsimp [u]; rw [div_eq_mul_inv]; ring
  have hNo : ‖u‖ = ‖z-x‖/d := by dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), div_eq_mul_inv, mul_comm]
  rw [hu₂,hNo,mul_comm k (2*D)] at hh
  exact hh



open MovingCapWeakGap.ContactSignedDensity MovingCapWeakGap.ContactSublevelVolume
open QuarticDepthInfima WeightedCappedLimit SignedDirectionGain
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementVolume (exact_reflected_slice)

private theorem reflected_normalized_values
    {rho w t b : ℝ} {x z : ℝ × ℝ}
    (hρ : rho ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0) (ht : 0 < t)
    (hCap : capAt rho (t,w) ∈ Ioo 0 1) (hDen : 0 < 1-t*w)
    (hxR : 0 < x.1) (hzR : 0 < z.1)
    (hx : depths (t,x) ∈ depthTriangle 1) (hz : depths (t,z) ∈ depthTriangle 1)
    (hxSep : 0 < capSep rho (t,w,x)) (hzSep : 0 < capSep rho (t,w,z))
    (hb : |t*b| < 1) :
    let H := contactHessian rho (t,w)
    let dir := movingJointDirection rho (capAt rho (t,w)) w (t,x)
    let Q := H (depths (t,x),dir)
    let E := normalizedReferenceExcess rho w (t,x,z)
    let G := rotatedSeparation rho w (t,x,z)
    let M := scaledRotatedMixed rho w (t,x,z)
    let odd := 2*t*b*Real.sqrt (1-(t*b)^2)*M
    (H (depths (t,z),angleDirection dir (Real.arcsin (t*b)))-Q)/t^2 =
      E+G*b^2+odd ∧
    (H (depths (t,z),angleDirection dir (Real.pi-Real.arcsin (t*b)))-Q)/t^2 =
      E+G*b^2-odd := by
  intro H dir Q E G M odd
  let c := capAt rho (t,w)
  let u := t^2*axisScaledMean rho (t,w,x)
  let v := axisGapCoord rho (t,w,x)
  let e := (-v) • meanDirection + u • gapDirection
  obtain ⟨hd,hSep,hMixed⟩ := actual_rotation_coefficients (x := x) ht hRoot hCap hDen.ne' hzR hz
  change u • meanDirection + v • gapDirection = dir at hd
  rw [hd] at hSep
  change H (depths (t,z),e)-H (depths (t,z),dir) = G at hSep
  have hNorm : H (depths (t,z),dir) = Q+t^2*E := by
    have hEq := exact_normalized_reference_excess hρ hRoot ht hCap hDen hxR hzR hx hz hxSep hzSep
    change (H (depths (t,z),dir)-Q)/t^2 = E at hEq
    have h := (div_eq_iff (pow_ne_zero 2 ht.ne')).mp hEq
    linarith only [h,mul_comm E (t^2)]
  have h := exact_reflected_slice (u := u) (v := v)
    (show c ∈ Icc 0 1 from ⟨hCap.1.le,hCap.2.le⟩) hz hb
  dsimp only at h
  rw [hd] at h
  change
    H (depths (t,z),angleDirection dir (Real.arcsin (t*b))) =
      H (depths (t,z),dir)+(H (depths (t,z),e)-H (depths (t,z),dir))*(t*b)^2 +
        2*t*b*Real.sqrt (1-(t*b)^2)*_ ∧
    H (depths (t,z),angleDirection dir (Real.pi-Real.arcsin (t*b))) =
      H (depths (t,z),dir)+(H (depths (t,z),e)-H (depths (t,z),dir))*(t*b)^2 -
        2*t*b*Real.sqrt (1-(t*b)^2)*_ at h
  rw [hSep,hMixed,hNorm] at h
  constructor
  · rw [h.1]
    dsimp [odd,M]
    field_simp [ht.ne']
    ring
  · rw [h.2]
    dsimp [odd,M]
    field_simp [ht.ne']
    ring


private theorem combine_reflected_estimates
    {H D k G₀ t d u v b E E₀ G M P N A C ε : ℝ}
    (ht : 0 < t) (hd : 0 < d)
    (hArg : |t*(t*d*b)| < 1)
    (hEven : |(E-E₀)/(t^2*d^2)-((H+D)*u^2-2*D*(H/(H+D))*v)| ≤ A)
    (hSep : |G-G₀| ≤ ε)
    (hMix : |M/d+2*D*k*(H/(H+D))| ≤ C)
    (hPlus : P = E+G*(t*d*b)^2+2*t*(t*d*b)*Real.sqrt (1-(t*(t*d*b))^2)*M)
    (hMinus : N = E+G*(t*d*b)^2-2*t*(t*d*b)*Real.sqrt (1-(t*(t*d*b))^2)*M) :
    let even := (H+D)*u^2-2*D*(H/(H+D))*v+G₀*b^2
    let odd := 4*D*k*(H/(H+D))*b
    let error := A+ε*b^2 + 2 * |b| * (C + |2*D*k*(H/(H+D))| * (t*(t*d*b))^2)
    |(P-E₀)/(t^2*d^2)-(even-odd)| ≤ error ∧
      |(N-E₀)/(t^2*d^2)-(even+odd)| ≤ error := by
  intro even odd error
  let q := (t*(t*d*b))^2
  let s := Real.sqrt (1-q)
  let c := 2*D*k*(H/(H+D))
  have hq : 0 ≤ q := sq_nonneg _
  have hq1 : q ≤ 1 := by
    have h := (sq_lt_sq).mpr (show |t*(t*d*b)| < |(1:ℝ)| by simpa using hArg)
    dsimp [q]
    linarith only [h]
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = 1-q := Real.sq_sqrt (sub_nonneg.mpr hq1)
  have hs1 : s ≤ 1 := by nlinarith only [hs2,hq,sq_nonneg (s-1)]
  have h1s : 1-s ≤ q := by nlinarith only [mul_nonneg hs (sub_nonneg.mpr hs1),hs2]
  have hMix' : |s*(M/d)+c| ≤ C + |c| * q := by
    rw [show s*(M/d)+c = s*(M/d+c)+(1-s)*c by ring]
    calc
      _ ≤ |s*(M/d+c)|+|(1-s)*c| := abs_add_le _ _
      _ ≤ C + |c| * q := by
        rw [abs_mul, abs_of_nonneg hs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs1), mul_comm |c|]
        exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hs1).trans hMix)
          (mul_le_mul_of_nonneg_right h1s (abs_nonneg c))
  let e := (E-E₀)/(t^2*d^2)-((H+D)*u^2-2*D*(H/(H+D))*v)
  let g := (G-G₀)*b^2
  let j := (2*b)*(s*(M/d)+c)
  have hg : |g| ≤ ε*b^2 := by
    rw [show g = (G-G₀)*b^2 by rfl,abs_mul,abs_of_nonneg (sq_nonneg b)]
    exact mul_le_mul_of_nonneg_right hSep (sq_nonneg b)
  have hj : |j| ≤ 2 * |b| * (C + |c| * q) := by
    rw [show j = (2*b)*(s*(M/d)+c) by rfl,abs_mul,abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
    exact mul_le_mul_of_nonneg_left hMix' (by positivity)
  have hp : (P-E₀)/(t^2*d^2)-(even-odd) = e+g+j := by
    rw [hPlus]
    dsimp [even,odd,e,g,j,c,s,q]
    field_simp [ht.ne',hd.ne']
    ring
  have hn : (N-E₀)/(t^2*d^2)-(even+odd) = e+g-j := by
    rw [hMinus]
    dsimp [even,odd,e,g,j,c,s,q]
    field_simp [ht.ne',hd.ne']
    ring
  constructor
  · rw [hp]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hEven hg)) hj)
  · rw [hn,sub_eq_add_neg]
    exact (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hEven hg)) (by simpa only [abs_neg] using hj))


private theorem abs_sub_le_max_endpoints {q m a b : ℝ}
    (hq : q ∈ Icc (min a b) (max a b)) :
    |q-m| ≤ max |a-m| |b-m| := by
  have ha := abs_le.mp (le_max_left |a-m| |b-m|)
  have hb := abs_le.mp (le_max_right |a-m| |b-m|)
  have hLo := (le_min (show m - max |a-m| |b-m| ≤ a by linarith only [ha.1])
    (show m - max |a-m| |b-m| ≤ b by linarith only [hb.1])).trans hq.1
  have hHi := hq.2.trans (max_le (show a ≤ m + max |a-m| |b-m| by linarith only [ha.2])
    (show b ≤ m + max |a-m| |b-m| by linarith only [hb.2]))
  exact abs_le.mpr ⟨by linarith only [hLo], by linarith only [hHi]⟩

private theorem bounded_rescaled_depths
    {x : ℝ × ℝ} {t d m u v B A U e : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hd : 0 < d) (hB : 0 ≤ B)
    (hu : |u| ≤ B) (hv : |v| ≤ B)
    (hm : ‖((m,m) : ℝ × ℝ)-x‖ ≤ A*d)
    (hAxis : |(m-x.2)/d+U| ≤ e) :
    let r := m+t*d*u
    let n := t^2*d*v
    let z : ℝ × ℝ := (r,r+n)
    ‖z-(m,m)‖ ≤ 2*t*d*B ∧
    ‖z-x‖/d ≤ A+2*B ∧
    |(z.2-x.2)/d+U| ≤ e+2*t*B := by
  intro r n z
  have hP : 0 ≤ t*d := by positivity
  have hnP : t^2*d ≤ t*d := mul_le_mul_of_nonneg_right
    (by nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht1)]) hd.le
  have hR : |r-m| ≤ t*d*B := by
    rw [show r-m = t*d*u by dsimp [r]; ring, abs_mul,abs_of_nonneg hP]
    exact mul_le_mul_of_nonneg_left hu hP
  have hn : |n| ≤ t*d*B := by
    rw [show n = t^2*d*v by rfl,abs_mul,abs_of_nonneg (by positivity : 0 ≤ t^2*d)]
    exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans
      (mul_le_mul_of_nonneg_right hnP hB)
  have hZ : |z.2-m| ≤ 2*t*d*B := by
    change |r+n-m| ≤ _
    rw [show r+n-m = (r-m)+n by ring]
    exact (abs_add_le _ _).trans (by linarith only [hR,hn])
  have hz : ‖z-(m,m)‖ ≤ 2*t*d*B := by
    change max |r-m| |z.2-m| ≤ _
    exact max_le (hR.trans (by linarith only [mul_nonneg hP hB])) hZ
  refine ⟨hz, (div_le_iff₀ hd).mpr ?_, ?_⟩
  · rw [show z-x = (z-(m,m))+((m,m)-x) by abel]
    calc
      _ ≤ ‖z-(m,m)‖+‖((m,m) : ℝ × ℝ)-x‖ := norm_add_le _ _
      _ ≤ 2*t*d*B+A*d := add_le_add hz hm
      _ ≤ (A+2*B)*d := by nlinarith only [mul_nonneg (sub_nonneg.mpr ht1) (mul_nonneg hd.le hB)]
  · rw [show (z.2-x.2)/d+U = (m-x.2)/d+U+(z.2-m)/d by ring]
    refine (abs_add_le _ _).trans (add_le_add hAxis ?_)
    rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
    linarith only [hZ,show 2*t*B*d = 2*t*d*B by ring]


private theorem reflected_box_error
    {H D k G₀ t d u v b E E₀ G M P N η B A C L J : ℝ}
    (ht : 0 < t) (hd : 0 < d) (hd1 : d ≤ 1) (htη : t ≤ η) (hη1 : η ≤ 1)
    (hB : 0 ≤ B) (hu : |u| ≤ B) (hv : |v| ≤ B) (hb : |b| ≤ B)
    (hArg : |t*(t*d*b)| < 1)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hL : 0 ≤ L) (hJ : 0 ≤ J)
    (hEven : |(E-E₀)/(t^2*d^2)-((H+D)*u^2-2*D*(H/(H+D))*v)| ≤
      A*η*u^2+C*(t*|u|+t^2*|v|)*|v|+L*η*|v|)
    (hSep : |G-G₀| ≤ η)
    (hMix : |M/d+2*D*k*(H/(H+D))| ≤ J*η)
    (hPlus : P = E+G*(t*d*b)^2+2*t*(t*d*b)*Real.sqrt (1-(t*(t*d*b))^2)*M)
    (hMinus : N = E+G*(t*d*b)^2-2*t*(t*d*b)*Real.sqrt (1-(t*(t*d*b))^2)*M) :
    let even := (H+D)*u^2-2*D*(H/(H+D))*v+G₀*b^2
    let odd := 4*D*k*(H/(H+D))*b
    let K := (A+2*C+1)*B^2+L*B+2*B*(J+|2*D*k*(H/(H+D))| * B^2)
    |(P-E₀)/(t^2*d^2)-(even-odd)| ≤ K*η ∧
      |(N-E₀)/(t^2*d^2)-(even+odd)| ≤ K*η := by
  intro even odd K
  have hη : 0 ≤ η := ht.le.trans htη
  have hu2 : u^2 ≤ B^2 := (sq_le_sq).mpr (by rwa [abs_of_nonneg hB])
  have hb2 : b^2 ≤ B^2 := (sq_le_sq).mpr (by rwa [abs_of_nonneg hB])
  have hts : t^2 ≤ η := by
    rw [pow_two]
    exact (mul_le_of_le_one_right ht.le (htη.trans hη1)).trans htη
  have hEven' : |(E-E₀)/(t^2*d^2)-((H+D)*u^2-2*D*(H/(H+D))*v)| ≤
      ((A+2*C)*B^2+L*B)*η := by
    have htu : t*|u| ≤ η*B := mul_le_mul htη hu (abs_nonneg _) hη
    have htv : t^2*|v| ≤ η*B := mul_le_mul hts hv (abs_nonneg _) hη
    have h1 := mul_le_mul_of_nonneg_left hu2 (mul_nonneg hA hη)
    have h2 := mul_le_mul
      (mul_le_mul_of_nonneg_left (add_le_add htu htv) hC) hv
        (abs_nonneg _) (by positivity : 0 ≤ C*(η*B+η*B))
    have h3 := mul_le_mul_of_nonneg_left hv (mul_nonneg hL hη)
    exact hEven.trans (by linarith only [h1,h2,h3])
  have hArgAbs : |t*(t*d*b)| ≤ t*B := by
    simp only [abs_mul,abs_of_pos ht,abs_of_pos hd]
    apply mul_le_mul_of_nonneg_left _ ht.le
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans
      (by simpa using mul_le_mul_of_nonneg_right (mul_le_one₀ (htη.trans hη1) hd.le hd1) hB)
  have hArgSq : (t*(t*d*b))^2 ≤ η*B^2 := by
    calc
      _ ≤ (t*B)^2 := (sq_le_sq).mpr (by simpa only [abs_of_nonneg (mul_nonneg ht.le hB)] using hArgAbs)
      _ = t^2*B^2 := by ring
      _ ≤ η*B^2 := mul_le_mul_of_nonneg_right hts (sq_nonneg B)
  obtain ⟨hp,hn⟩ := combine_reflected_estimates ht hd hArg hEven' hSep hMix hPlus hMinus
  have hBound : ((A+2*C)*B^2+L*B)*η+η*b^2 +
      2*|b| *(J*η+|2*D*k*(H/(H+D))| * (t*(t*d*b))^2) ≤ K*η := by
    have hG := mul_le_mul_of_nonneg_left hb2 hη
    have hM := mul_le_mul_of_nonneg_left hArgSq (abs_nonneg (2*D*k*(H/(H+D))))
    have hJ' := mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num : 0 ≤ (2:ℝ)))
      (add_le_add le_rfl hM : J*η + _ ≤ J*η + _)
      (by positivity : 0 ≤ J*η+|2*D*k*(H/(H+D))| * (t*(t*d*b))^2)
      (by positivity : 0 ≤ 2*B)
    dsimp [K]
    linarith only [hG,hJ']
  exact ⟨hp.trans hBound, hn.trans hBound⟩


open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchVariableGeometry
  (cap_rotation_separation_limit capRotationSeparation variable_depth_geometry)

private theorem rescaled_reflected_limit_local
    {rho k H D L A J B : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hρ : rho ∈ Ioo 0 1) (hk : 0 < k) (hD : 0 < D)
    (hDdef : D = radialCoefficient rho rho 1)
    (hJac : (fderiv ℝ (movingGradient rho) ((0,k),(k,k))).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) = diagonalMap (10*(H/5)) (2*D))
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hJ : 0 ≤ J) (hB : 0 < B) :
    ∀ ε > 0, ∃ δ > 0, ∀ (t w : ℝ) (x : ℝ × ℝ) (m d : ℝ),
      let e := t+|w-k|
      0 < t → e < δ → 0 < d → d ≤ 1 →
      capAt rho (t,w) ∈ Ioo 0 1 → 0 < 1-t*w →
      depths (t,x) ∈ depthTriangle 1 →
      movingGradient rho ((t,w),x) = 0 →
      IsLocalMin (fun r => normalizedReferenceExcess rho w (t,x,(r,r))) m →
      ‖x-(k,k)‖ ≤ L*e → |m-k| ≤ L*e → ‖((m,m) : ℝ × ℝ)-x‖ ≤ A*d →
      |(m-x.2)/d+H/(H+D)| ≤ J*e →
      ∀ u v b : ℝ, |u| ≤ B → |v| ≤ B → |b| ≤ B → 0 ≤ v →
      let r := m+t*d*u
      let z : ℝ × ℝ := (r,r+t^2*d*v)
      let c := t*d*b
      let Q := contactHessian rho (t,w) (depths (t,x),movingJointDirection rho (capAt rho (t,w)) w (t,x))
      let dir := movingJointDirection rho (capAt rho (t,w)) w (t,x)
      let E₀ := normalizedReferenceExcess rho w (t,x,(m,m))
      let even := (H+D)*u^2-2*D*(H/(H+D))*v+jointSeparation rho (0,k,k)*b^2
      let odd := 4*D*k*(H/(H+D))*b
      depths (t,z) ∈ depthTriangle 1 ∧ |t*c| < 1 ∧
      |((contactHessian rho (t,w) (depths (t,z),angleDirection dir (Real.arcsin (t*c)))-Q)/t^2-E₀)
        /(t^2*d^2)-(even-odd)| < ε ∧
      |((contactHessian rho (t,w) (depths (t,z),angleDirection dir (Real.pi-Real.arcsin (t*c)))-Q)/t^2-E₀)
        /(t^2*d^2)-(even+odd)| < ε := by
  intro ε hε
  obtain ⟨F,Rf,hF,hRf,hFace⟩ := face_quadratic_rate hρ hk.ne' hJac
  obtain ⟨T,Rt,hT,hRt,hIn⟩ := inward_reference_rate hρ hk.ne' hD.le hJac
  obtain ⟨S,Rs,hS,hRs,hSlope⟩ := scaled_normal_rate hρ hk.ne' hD hJac
  let Z := S*A+2*D*J
  let V := A+2*B+2*D*k*(J+2*B)
  let K := (F+2*T+1)*B^2+Z*B+2*B*(V+|2*D*k*(H/(H+D))| * B^2)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let η := min (1/(B+1)) (ε/(K+1))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η ≤ 1 := (min_le_left _ _).trans ((div_le_one (by positivity)).mpr (by linarith))
  have hηB : η*B < 1 := by
    have h := (le_div_iff₀ (show 0 < B+1 by positivity)).mp (min_le_left (1/(B+1)) (ε/(K+1)))
    change η*(B+1) ≤ 1 at h
    linarith only [h,hη]
  have hηK : K*η < ε := by
    have h := (le_div_iff₀ (show 0 < K+1 by positivity)).mp (min_le_right (1/(B+1)) (ε/(K+1)))
    change η*(K+1) ≤ ε at h
    linarith only [h,hη]
  let o : CapRotation := (0,k,(k,k),(k,k))
  obtain ⟨Rm,hRm,hMix⟩ := sampled_mix_near_reference hRoot hρ hk η hη
  obtain ⟨hG,hG₀⟩ := cap_rotation_separation_limit hρ hk
  have hGnear : ∀ᶠ p : CapRotation in 𝓝 o, |capRotationSeparation rho p-jointSeparation rho (0,k,k)| < η := by
    have h := hG.tendsto.eventually (Metric.ball_mem_nhds _ hη)
    simpa only [Metric.mem_ball,Real.dist_eq,hG₀] using h
  let geom (p : CapRotation) := (p.1,p.2.1,p.2.2.2)
  have hGeom : Continuous geom := by unfold geom; fun_prop
  obtain ⟨Rg,hRg,hGeom'⟩ := Metric.eventually_nhds_iff_ball.mp
    (hGnear.and ((hGeom.continuousAt (x := o)).eventually (variable_depth_geometry hρ hk)))
  let R := min η (min Rg (min Rm (min Rf (min Rt Rs))))
  have hR : 0 < R := lt_min hη (lt_min hRg (lt_min hRm (lt_min hRf (lt_min hRt hRs))))
  have hRf' : R ≤ Rf := by dsimp [R]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hRt' : R ≤ Rt := by dsimp [R]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hRs' : R ≤ Rs := by dsimp [R]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hRm' : R ≤ Rm := by dsimp [R]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRg' : R ≤ Rg := (min_le_right _ _).trans (min_le_left _ _)
  let L' := 1+L+2*B
  have hL' : 1 ≤ L' := by dsimp [L']; linarith
  refine ⟨R/L',by positivity,?_⟩
  intro t w x m d e ht he hd hd1 hCap hDen hx hStat hMin hxL hmL hmA hmJ u v b hu hv hb hv₀
  dsimp only
  have hte : t ≤ e := le_add_of_nonneg_right (abs_nonneg _)
  have he₀ : 0 ≤ e := ht.le.trans hte
  have heL : L'*e < R := by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp he
  have heη : e ≤ η := ((le_mul_of_one_le_left he₀ hL').trans heL.le).trans (min_le_left _ _)
  have htη := hte.trans heη
  have ht1 := htη.trans hη1
  let r := m+t*d*u
  let n := t^2*d*v
  let z : ℝ × ℝ := (r,r+n)
  obtain ⟨hz,hzA,hzJ⟩ := bounded_rescaled_depths ht ht1 hd hB.le hu hv hmA hmJ
  change ‖z-(m,m)‖ ≤ 2*t*d*B at hz
  have hz1 : |z.1-m| ≤ 2*t*d*B := (le_max_left _ _).trans hz
  have hz2 : |z.2-m| ≤ 2*t*d*B := (le_max_right _ _).trans hz
  have hPoint (q : ℝ × ℝ) (hq : ‖q-(k,k)‖ ≤ L'*e) :
      (t,w,x,q) ∈ Metric.ball o R ∧ ‖(t,w,x,q)-o‖ ≤ η := by
    have hh : ‖((t,w,x,q) : CapRotation)-o‖ ≤ L'*e := by
      change max |t-0| (max |w-k| (max ‖x-(k,k)‖ ‖q-(k,k)‖)) ≤ _
      have hl : e ≤ L'*e := le_mul_of_one_le_left he₀ hL'
      rw [sub_zero, abs_of_pos ht]
      refine max_le (hte.trans hl) (max_le ((le_add_of_nonneg_left ht.le).trans hl)
        (max_le (hxL.trans (mul_le_mul_of_nonneg_right ?_ he₀)) hq))
      dsimp [L']
      linarith
    exact ⟨by rw [Metric.mem_ball,dist_eq_norm]; exact hh.trans_lt heL,
      (hh.trans heL.le).trans (min_le_left _ _)⟩
  have hNear (a c : ℝ) (ha : |a-m| ≤ 2*t*d*B) (hc : |c-m| ≤ 2*t*d*B) :
      ‖((a,c) : ℝ × ℝ)-(k,k)‖ ≤ L'*e := by
    have he2 : 2*t*d*B ≤ 2*e*B := by
      have htd := (mul_le_of_le_one_right ht.le hd1).trans hte
      calc
        _ = (2*B)*(t*d) := by ring
        _ ≤ (2*B)*e := mul_le_mul_of_nonneg_left htd (by positivity)
        _ = _ := by ring
    have bound (a : ℝ) (ha : |a-m| ≤ 2*t*d*B) : |a-k| ≤ L'*e := by
      rw [show a-k = (a-m)+(m-k) by ring]
      exact (abs_add_le _ _).trans ((add_le_add (ha.trans he2) hmL).trans
        (by dsimp [L']; linarith only [he₀]))
    exact max_le (bound a ha) (bound c hc)
  have hm0 : |m-m| ≤ 2*t*d*B := by rw [sub_self,abs_zero]; positivity
  have hpM := hPoint (m,m) (hNear _ _ hm0 hm0)
  have hpZ := hPoint z (hNear _ _ hz1 hz2)
  have hpX := hPoint x (hxL.trans (mul_le_mul_of_nonneg_right (by dsimp [L']; linarith) he₀))
  have hGeomX := (hGeom' (t,w,x,x) (Metric.ball_subset_ball hRg' hpX.1)).2
  have ⟨hGZ,hGeomZ⟩ := hGeom' (t,w,x,z) (Metric.ball_subset_ball hRg' hpZ.1)
  have hzDep : depths (t,z) ∈ depthTriangle 1 :=
    depthTriangle_of_scaled ht hGeomZ.1
      (le_add_of_nonneg_right (by dsimp [n]; positivity)) hGeomZ.2.1
  have channel (q : ℝ) (hq : q ∈ Icc (min m r) (max m r)) : |q-m| ≤ 2*t*d*B :=
    (abs_sub_le_max_endpoints hq).trans (max_le hm0 hz1)
  have hF' := hFace t w x m (t*d*u) η hMin (fun q hq =>
    by
    obtain ⟨h1,h2⟩ := hPoint (q,q) (hNear _ _ (channel q hq) (channel q hq))
    exact ⟨Metric.ball_subset_ball hRf' h1,h2⟩)
  have hT' := hIn t w x m r n (Metric.ball_subset_ball hRt' hpM.1)
    (fun q hq => Metric.ball_subset_ball hRt' (hPoint (r,q) (hNear _ _ hz1
      ((abs_sub_le_max_endpoints hq).trans (max_le hz1 hz2)))).1)
  have hS' := hSlope t w x m d η A J hd hA
    (Metric.ball_subset_ball hRs' hpX.1) (Metric.ball_subset_ball hRs' hpM.1) hStat
      (max_le hpX.2 hpM.2) hmA (hmJ.trans (mul_le_mul_of_nonneg_left heη hJ))
  have hrm : r-m = t*d*u := by dsimp [r]; ring
  have hEven := combine_scaled_even_estimates
    (E := fun z => normalizedReferenceExcess rho w (t,x,z))
    (m := m) (u := u) (v := v) ht hd hF' (by simpa only [hrm] using hT') hS'
  have hMixed := hMix t w x z d (Metric.ball_subset_ball hRm' hpX.1)
    (Metric.ball_subset_ball hRm' hpZ.1) hGeomX.2.2 hd
  rw [← hDdef] at hMixed
  let M := scaledRotatedMixed rho w (t,x,z)
  let U := H/(H+D)
  have hMixB : |M/d+2*D*k*U| ≤ V*η := by
    rw [show M/d+2*D*k*U = (M/d-2*D*k*((z.2-x.2)/d))+
      (2*D*k)*((z.2-x.2)/d+U) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (2*D*k),abs_of_pos (by positivity : 0 < 2*D*k)]
    calc
      _ ≤ η*(A+2*B)+(2*D*k)*(J*e+2*t*B) := add_le_add
        (hMixed.trans (mul_le_mul_of_nonneg_left hzA hη.le))
        (mul_le_mul_of_nonneg_left hzJ (by positivity))
      _ ≤ V*η := by
        dsimp [V]
        have h1 := mul_le_mul_of_nonneg_left heη hJ
        have h2 := mul_le_mul_of_nonneg_right htη (by positivity : 0 ≤ 2*B)
        have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ 2*D*k)
        linarith only [h3]
  have hArg : |t*(t*d*b)| < 1 := by
    simp only [abs_mul,abs_of_pos ht,abs_of_pos hd]
    have h1 := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ t*d)
    have h2 : t*d*B ≤ B := by
      simpa using mul_le_mul_of_nonneg_right (mul_le_one₀ ht1 hd.le hd1) hB.le
    have h3 := mul_le_mul_of_nonneg_right htη hB.le
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) ht.le).trans_lt (h3.trans_lt hηB)
  obtain ⟨hp,hn⟩ := reflected_normalized_values hρ hRoot ht hCap hDen
    hGeomX.1 hGeomZ.1 hx hzDep hGeomX.2.2 hGeomZ.2.2 hArg
  obtain ⟨hplus,hminus⟩ := reflected_box_error ht hd hd1 htη hη1 hB.le hu hv hb hArg
    hF hT hZ hV hEven hGZ.le hMixB hp hn
  exact ⟨hzDep,hArg,hplus.trans_lt hηK,hminus.trans_lt hηK⟩


open MovingCapWeakGap.ContactDeficit MovingCapWeakGap.ContactCapCurvature
open MovingCapWeakGap.ContactFace.UpperFaceMinimum MovingCapWeakGap.ContactJointDirection
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.AngularThreshold (near_weighted_center)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactOptimizerInvariantLaw (lineHessian_neg angleDirection_neg)

/-- The two reflected capped-Hessian energies converge uniformly on every bounded
rescaled box about the actual fixed-reference face minimizer. -/
theorem actual_reflected_face_limit :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap, weight, depth, direction) := input
      lineHessian (normalizeCost 1 0 weight cap) depth direction
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    let G := jointSeparation rho (0,k,k)
    let Energy (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,y.1,y.2)
    let Q (p : ℝ × ℝ) := sInf (Energy p '' cappedUnitDirections)
    ∃ (W : ℝ → ℝ) (R T : ℝ), W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 < R ∧ 0 < T ∧
      (∀ t w : ℝ, 0 < t → t < T → |w-k| < T →
        ∃ y ∈ cappedUnitDirections, Energy (t,w) y = Q (t,w) ∧
          ∀ z ∈ cappedUnitDirections, Energy (t,w) z = Q (t,w) →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ w ≤ W t)) ∧
      ∀ B > 0, ∀ ε > 0, ∃ δ > 0, δ ≤ T ∧
        ∀ t w : ℝ, 0 < t → t < δ → |w-k| < δ → W t < w →
          ∀ y ∈ cappedUnitDirections, Energy (t,w) y = Q (t,w) →
          let x := scaledDepth t y.1
          let d := w-W t
          let E (r : ℝ) := normalizedReferenceExcess rho w (t,x,(r,r))
          let I := Icc (k-R) (k+R)
          ∃ m ∈ Ioo (k-R) (k+R), IsMinOn E I m ∧
            (∀ r ∈ I, E r = E m → r = m) ∧
            ∀ u v b : ℝ, |u| ≤ B → |v| ≤ B → |b| ≤ B → 0 ≤ v →
              let r := m+t*d*u
              let z : ℝ × ℝ := (r,r+t^2*d*v)
              let α := Real.arcsin (t*(t*d*b))
              let qp := Energy (t,w) (depths (t,z),angleDirection y.2 α)
              let qn := Energy (t,w) (depths (t,z),angleDirection y.2 (Real.pi-α))
              let E₀ := Q (t,w)+t^2*E m
              let even := (H+D)*u^2-2*a*v+G*b^2
              let odd := 4*k*a*b
              depths (t,z) ∈ depthTriangle 1 ∧ |t*(t*d*b)| < 1 ∧
              |(qp-E₀)/(t^4*d^2)-(even-odd)| < ε ∧
                |(qn-E₀)/(t^4*d^2)-(even+odd)| < ε := by
  intro readH rho hRoot k H D a G Energy Q
  obtain ⟨hρ,_,_,hD,hk,_,hJac,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  have hH : 0 < H := by dsimp [H]; positivity
  have hJac' : (fderiv ℝ (movingGradient rho) ((0,k),(k,k))).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) = diagonalMap (10*(H/5)) (2*D) := by
    convert hJac using 2
    dsimp [H]
    ring
  obtain ⟨W,C,hW₀,_,hW,hC,hOpt,hGap⟩ := moving_cap_contact_face_rate (rho := rho) hRoot
  obtain ⟨U,R,M,T,hU₀,hU,hR,hM,hT,hUpper⟩ := moving_cap_upper_face_minimum (rho := rho) hRoot
  obtain ⟨s,_,_,hs₀,hs,_,_,_,_,hStat,_,_,_,hBranch⟩ := contact_branch_values (k := k) hRoot rfl
  obtain ⟨Ls,J,hJ,hLip⟩ := (hs.of_le (by norm_num)).exists_lipschitzOnWith
  let L := (4*M+1)*(1+(Ls : ℝ))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hLL : (Ls : ℝ) ≤ L := by
    have h1 : 1 ≤ 4*M+1 := by linarith
    have h2 : 0 ≤ 1+(Ls : ℝ) := by positivity
    exact (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_left h2 h1)
  have hBoth : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,k), 0 < p.1 → (p.2 ≤ U p.1 ↔ p.2 ≤ W p.1) := by
    filter_upwards [hOpt,Metric.ball_mem_nhds ((0,k) : ℝ × ℝ) hT] with p hO hp ht
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_pos ht] at hp
    obtain ⟨y,hy,hyQ,hWy⟩ := hO ht
    obtain ⟨_,_,_,hUy⟩ := (hUpper p.1 p.2 ht hp.1 hp.2).1
    exact ((hUy y hy hyQ).2).symm.trans ((hWy y hy hyQ).2)
  have hUT : Tendsto U (𝓝[>] 0) (𝓝 k) := by
    rw [show k = U 0 from hU₀.symm]
    exact hU.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hWT : Tendsto W (𝓝[>] 0) (𝓝 k) := by
    rw [show k = W 0 from hW₀.symm]
    exact hW.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hSame := nearby_lower_cuts_eq hUT hWT hBoth
  have hSame₁ : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → U t = W t := eventually_nhdsWithin_iff.mp hSame
  have hSame₂ := continuous_fst.continuousAt (x := ((0,k) : ℝ × ℝ)) |>.eventually hSame₁
  obtain ⟨T₁,hT₁,hClass⟩ := Metric.eventually_nhds_iff_ball.mp hOpt
  refine ⟨W,R,min T T₁,hW₀,hW,hR,lt_min hT hT₁,?_,?_⟩
  · intro t w ht ht' hw
    apply hClass (t,w) _ ht
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact ⟨ht'.trans_le (min_le_right _ _), hw.trans_le (min_le_right _ _)⟩
  intro B hB ε hε
  obtain ⟨δ,hδ,hLocal⟩ := rescaled_reflected_limit_local (H := H) (D := D) (A := M+2)
    (L := L) (J := M+H/(H+D)*C) hRoot hρ hk hD rfl hJac'
    hL (by positivity) (by positivity) hB ε hε
  let e (p : ℝ × ℝ) := |p.1|+|p.2-k|
  have heC : Continuous e := by unfold e; fun_prop
  let bound := min δ (min (min T T₁) (min 1 (1/(2*(C+1)))))
  have hbound : 0 < bound := by dsimp [bound]; positivity
  have heSmall : ∀ᶠ p in 𝓝 (0,k), e p < bound := by
    apply heC.continuousAt.eventually_lt continuousAt_const
    simpa [e] using hbound
  let gap (p : ℝ × ℝ) := p.2-W p.1
  have hgC : ContinuousAt gap (0,k) :=
    continuous_snd.continuousAt.sub (hW.continuousAt.comp_of_eq continuous_fst.continuousAt rfl)
  have hgSmall : ∀ᶠ p in 𝓝 (0,k), gap p < 1 := by
    apply hgC.eventually_lt continuousAt_const
    change k-W 0 < 1
    rw [show W 0 = k from hW₀,sub_self]
    norm_num
  have hCapping := capAt_admissible (k := k) hρ
  let ref (p : ℝ × ℝ) : Param := (p.1,p.2,s p)
  have hRefGeom : ContinuousAt ref (0,k) :=
    continuous_fst.continuousAt.prodMk (continuous_snd.continuousAt.prodMk hs.continuousAt)
  have hRefAt : ref (0,k) = (0,k,(k,k)) := by simp [ref,hs₀]
  have hTend : Tendsto ref (𝓝 (0,k)) (𝓝 (0,k,(k,k))) := hRefAt ▸ hRefGeom.tendsto
  have hGeo : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,k), 0 < (s p).1 ∧ 0 < capSep rho (p.1,p.2,s p) := by
    exact (hTend.eventually (variable_depth_geometry (k := k) hρ hk)).mono
      (fun p hp => ⟨hp.1,hp.2.2⟩)
  have hJ' : ∀ᶠ p in 𝓝 (0,k), p ∈ J := hJ
  have hInputs := hGap.and (hOpt.and (hSame₂.and (heSmall.and (hgSmall.and
    (hStat.and (hBranch.and (hJ'.and (hCapping.and hGeo))))))))
  obtain ⟨δ',hδ',hIn⟩ := Metric.eventually_nhds_iff_ball.mp hInputs
  refine ⟨min δ' (min T T₁),lt_min hδ' (lt_min hT hT₁),min_le_right _ _,?_⟩
  intro t w ht ht' hw hwW y hy hyQ x d E I
  let p : ℝ × ℝ := (t,w)
  have hp : p ∈ Metric.ball (0,k) δ' := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact ⟨ht'.trans_le (min_le_left _ _), hw.trans_le (min_le_left _ _)⟩
  obtain ⟨hpGap,hpOpt,hpSame,hpSmall,hpDS,hpStat,hpBranch,hpJ,hpCap,hpGeo⟩ := hIn p hp
  have hd : 0 < d := sub_pos.mpr hwW
  have eEq : e p = t+|w-k| := by dsimp [e,p]; rw [abs_of_pos ht]
  have htT : t < T := ht'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hwT : |w-k| < T := hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hUR : U t < w := by rw [hpSame ht]; exact hwW
  obtain ⟨m,hm,hMin,hUnique,hMpos,_⟩ := (hUpper t w ht htT hwT).2 y hy hyQ hUR
  rw [hpSame ht] at hMpos
  refine ⟨m,hm,hMin,hUnique,?_⟩
  obtain ⟨_,_,_,hCut⟩ := hpOpt ht
  have hNF : y.1.2 ≠ 1 := fun h => hwW.not_ge ((hCut y hy hyQ).2.mp h)
  obtain ⟨_,_,_,hAt⟩ := hpBranch ht
  obtain ⟨hc,hxE,hQeval⟩ := hAt y hy hyQ
  rw [ite_eq_right (mt hc.mpr hNF)] at hxE hQeval
  have hGrad : movingGradient rho (p,x) = 0 := by rwa [show x = s p from hxE]
  have hd1 : d ≤ 1 := hpDS.le
  have hGap' : |x.2-x.1-d| ≤ C*(t+|w-k|)*d := by
    simpa only [x,d,p,max_eq_right hd.le] using hpGap ht y hy hyQ
  have he1 : t+|w-k| ≤ 1 := by
    rw [← eEq]
    exact hpSmall.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hCe : C*(t+|w-k|) ≤ 1/2 := by
    rw [← eEq]
    have hc := hpSmall.le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    change e p ≤ 1/(2*(C+1)) at hc
    have h := (le_div_iff₀ (show 0 < 2*(C+1) by positivity)).mp hc
    nlinarith only [h,show 0 ≤ e p by dsimp [e]; positivity]
  have hPnorm : ‖p-(0,k)‖ ≤ t+|w-k| := by
    change max |t-0| |w-k| ≤ _
    rw [sub_zero,abs_of_pos ht]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left ht.le)
  have hxRate : ‖x-(k,k)‖ ≤ (Ls : ℝ)*(t+|w-k|) := by
    have h := hLip.dist_le_mul p hpJ (0,k) (mem_of_mem_nhds hJ)
    rw [dist_eq_norm,dist_eq_norm,hs₀,← hxE] at h
    exact h.trans (mul_le_mul_of_nonneg_left hPnorm Ls.coe_nonneg)
  obtain ⟨hmNear,hmA,hmJ⟩ := near_weighted_center hH hD hd he1 hM hCe hGap' hMpos
  have hmRate : |m-k| ≤ L*(t+|w-k|) := by
    refine hmNear.trans ((mul_le_mul_of_nonneg_left hxRate (by positivity)).trans ?_)
    dsimp [L]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left
      (show (Ls : ℝ) ≤ 1+(Ls : ℝ) from le_add_of_nonneg_left zero_le_one)
      (show 0 ≤ 4*M+1 by positivity)
  have hxRate' := hxRate.trans (mul_le_mul_of_nonneg_right hLL (by positivity : 0 ≤ t+|w-k|))
  have hDepth : depths (t,x) = y.1 := scaledDepth_inverse ht.ne' y.1
  have hxDep : depths (t,x) ∈ depthTriangle 1 := hDepth ▸ hy.1
  have hMinLoc : IsLocalMin E m := hMin.isLocalMin (Icc_mem_nhds hm.1 hm.2)
  have heS : t+|w-k| < δ := eEq ▸ hpSmall.trans_le (min_le_left _ _)
  intro u v b hu hv hb hv₀ r z α qp qn Base even odd
  let dir := movingJointDirection rho (capAt rho p) w (t,x)
  have hxS : x = s p := hxE
  have hxRight : 0 < x.1 := by rw [hxS]; exact hpGeo.1
  have hxSep : 0 < capSep rho (t,w,x) := by rw [hxS]; exact hpGeo.2
  obtain ⟨_,hRefV,hRefMin⟩ := reduced_moving_exact hpCap.1 ht hpCap.2 hρ.2
    (div_mul_cancel₀ _ hpCap.2.ne') hRoot hxRight hxDep hxSep
  let value (v : ℝ × ℝ) := diagonalCurvature (capAt rho p) (1-t*w) +
    t^2*movingJointProfile rho (t,w,v)
  have hRefV' : Energy p (depths (t,x),dir) = value x := hRefV
  have hDirV : Energy p (depths (t,x),dir) = Q p :=
    hRefV'.trans ((congrArg value (show x = s p from hxE)).trans hQeval.symm)
  have hY : y.2 = dir ∨ y.2 = -dir := by
    apply (hRefMin y.2 hy.2).2.mp
    change Energy p (depths (t,x),y.2) = _
    rw [hDepth,hyQ,← hDirV]
    exact hRefV
  obtain ⟨hzDep,hArg,hPlus,hMinus⟩ := hLocal t w x m d ht heS hd hd1 hpCap.1 hpCap.2 hxDep
    hGrad hMinLoc hxRate' hmRate hmA hmJ u v b hu hv hb hv₀
  have hRead (θ : ℝ) : Energy p (depths (t,z),angleDirection y.2 θ) =
      Energy p (depths (t,z),angleDirection dir θ) := by
    rcases hY with hY|hY
    · rw [hY]
    · rw [hY,angleDirection_neg]
      exact lineHessian_neg _ _ _
  have scale (e₁ : ℝ) :
      ((e₁-Q p)/t^2-E m)/(t^2*d^2) = (e₁-Base)/(t^4*d^2) := by
    dsimp [Base,p]
    field_simp [ht.ne',hd.ne']
    ring
  change |((Energy p (depths (t,z),angleDirection dir α)-
    Energy p (depths (t,x),dir))/t^2-E m)/(t^2*d^2)-
      ((H+D)*u^2-2*D*(H/(H+D))*v+G*b^2-4*D*k*(H/(H+D))*b)| < ε at hPlus
  change |((Energy p (depths (t,z),angleDirection dir (Real.pi-α))-
    Energy p (depths (t,x),dir))/t^2-E m)/(t^2*d^2)-
      ((H+D)*u^2-2*D*(H/(H+D))*v+G*b^2+4*D*k*(H/(H+D))*b)| < ε at hMinus
  rw [hDirV,scale,← hRead] at hPlus hMinus
  have hEven : (H+D)*u^2-2*D*(H/(H+D))*v+G*b^2 = even := by dsimp [even,a]; ring
  have hOdd : 4*D*k*(H/(H+D))*b = odd := by dsimp [odd,a]; ring
  rw [hEven,hOdd] at hPlus hMinus
  exact ⟨hzDep,hArg,hPlus,hMinus⟩



end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedEnergyLimit
