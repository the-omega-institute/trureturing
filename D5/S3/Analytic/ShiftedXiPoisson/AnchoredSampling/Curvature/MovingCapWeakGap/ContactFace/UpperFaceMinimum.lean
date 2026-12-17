/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/UpperFaceMinimum
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/UpperFaceMinimum
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: A unique upper-cap-face minimum of the actual even energy with sharp relative rate. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRateGeometry

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.UpperFaceMinimum

noncomputable section

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open MovingCapWeakGap.ContactRegularity MovingCapWeakGap.ContactBranchDisagreementVolume
open MovingCapWeakGap.ContactBranchJointGeometry
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRateGeometry
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchVariableGeometry
  (CapRotation)
open MovingCapWeakGap.ContactProfile

theorem eigenvalueGap_smooth_four {rho k : ℝ} (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) :
    ContDiffAt ℝ 4 (eigenvalueGap rho) (0,k,k,k) := by
  let o : Param := (0,k,k,k)
  obtain ⟨hSep,hM,_,_⟩ := axis_coordinates_smooth_four hRho hk
  obtain ⟨_,_,hSepPos,_⟩ := moving_joint_profile_smooth_four (w := k) (q := k) hRho hk
  have hTime : ContDiffAt ℝ 4 (fun p : Param => p.1) o := by fun_prop
  have hArg : 0 < (capSep rho o)^2 + 4*(o.1^2*capMix rho o)^2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hSepPos) (by positivity)
  unfold eigenvalueGap
  exact ((hSep.pow 2).add (contDiffAt_const.mul (((hTime.pow 2).mul hM).pow 2))).sqrt hArg.ne'

theorem eigenvalueGap_smooth {rho k : ℝ} (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) :
    ContDiffAt ℝ 3 (eigenvalueGap rho) (0,k,k,k) := by
  exact (eigenvalueGap_smooth_four hRho hk).of_le (by norm_num)

theorem referenceSmooth_four {rho k : ℝ} (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) :
    ContDiffAt ℝ 4 (fun p : CapRotation =>
      normalizedReferenceExcess rho p.2.1 (p.1,p.2.2.1,p.2.2.2))
      (0,k,(k,k),(k,k)) := by
  let p₀ : CapRotation := (0,k,(k,k),(k,k))
  let ref (p : CapRotation) : Param := (p.1,p.2.1,p.2.2.1)
  let sample (p : CapRotation) : Param := (p.1,p.2.1,p.2.2.2)
  have hRef : ContDiffAt ℝ 4 ref p₀ := by unfold ref; fun_prop
  have hSample : ContDiffAt ℝ 4 sample p₀ := by unfold sample; fun_prop
  obtain ⟨_,_,hU,hV⟩ := axis_coordinates_smooth_four hRho hk
  obtain ⟨hProfile,_,_,_⟩ := moving_joint_profile_smooth_four (w := k) (q := k) hRho hk
  have hGap := eigenvalueGap_smooth_four hRho hk
  have hScale : ContDiffAt ℝ 4 (fun p : CapRotation => p.1^2) p₀ := by fun_prop
  have hContrast :=
    (((hU.comp p₀ hSample).mul (hV.comp p₀ hRef)).sub
      ((hV.comp p₀ hSample).mul (hU.comp p₀ hRef))).pow 2
  exact ((hProfile.comp p₀ hSample).sub (hProfile.comp p₀ hRef)).add
    ((hScale.mul (hGap.comp p₀ hSample)).mul hContrast)

theorem referenceSmooth {rho k : ℝ} (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) :
    ContDiffAt ℝ 3 (fun p : CapRotation =>
      normalizedReferenceExcess rho p.2.1 (p.1,p.2.2.1,p.2.2.2))
      (0,k,(k,k),(k,k)) := by
  exact (referenceSmooth_four hRho hk).of_le (by norm_num)

def sampleInclusion :
    (ℝ × ℝ) →L[ℝ] CapRotation :=
  (ContinuousLinearMap.inr ℝ ℝ (ℝ × (ℝ × ℝ) × (ℝ × ℝ))).comp
    ((ContinuousLinearMap.inr ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ))).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)))

theorem differentiateSample {f : CapRotation → ℝ} (t w : ℝ) (x z : ℝ × ℝ)
    (hf : DifferentiableAt ℝ f (t,w,x,z)) :
    fderiv ℝ (fun q => f (t,w,x,q)) z = (fderiv ℝ f (t,w,x,z)).comp sampleInclusion := by
  have hEmbed : HasFDerivAt (fun q : ℝ × ℝ => (t,w,x,q)) sampleInclusion z := by
    convert sampleInclusion.hasFDerivAt.const_add ((t,w,x,(0,0)) : CapRotation) using 1
    ext <;> simp [sampleInclusion]
  exact (hf.hasFDerivAt.comp z hEmbed).fderiv

theorem zeroScaleSample (rho w : ℝ) (x z : ℝ × ℝ)
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ => movingJointProfile rho (0,w,q)) z) :
    fderiv ℝ (fun q : ℝ × ℝ => normalizedReferenceExcess rho w (0,x,q)) z =
      fderiv ℝ (fun q : ℝ × ℝ => movingJointProfile rho (0,w,q)) z := by
  have heq : (fun q : ℝ × ℝ => normalizedReferenceExcess rho w (0,x,q)) =
      fun q => movingJointProfile rho (0,w,q)-movingJointProfile rho (0,w,x) := by
    funext q
    simp [normalizedReferenceExcess]
  rw [heq]
  exact (hf.hasFDerivAt.sub_const _).fderiv

open MovingCapWeakGap.ContactCurve

private def coordinateSum : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem coordinateSumDerivative {rho k A D : ℝ}
    (hDiff : DifferentiableAt ℝ (movingGradient rho) ((0,k),(k,k)))
    (hJac : (fderiv ℝ (movingGradient rho) ((0,k),(k,k))).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) = diagonalMap (10*A) (2*D)) :
    fderiv ℝ (fun z => coordinateSum (movingGradient rho ((0,k),z))) (k,k) =
      coordinateSum.comp (diagonalMap (10*A) (2*D)) := by
  let includeZ := ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)
  have hIncl : HasFDerivAt (fun z : ℝ × ℝ => ((0,k),z)) includeZ (k,k) := by
    convert includeZ.hasFDerivAt.const_add (((0,k),(0,0)) : (ℝ × ℝ) × (ℝ × ℝ)) using 1
    ext <;> simp [includeZ]
  have hComp := coordinateSum.hasFDerivAt.comp (k,k) (hDiff.hasFDerivAt.comp (k,k) hIncl)
  change fderiv ℝ (coordinateSum ∘ movingGradient rho ∘ Prod.mk (0,k)) (k,k) = _
  rw [hComp.fderiv]
  rw [show (fderiv ℝ (movingGradient rho) ((0,k),(k,k))).comp includeZ =
    diagonalMap (10*A) (2*D) from hJac]

noncomputable def referenceEnergy (rho : ℝ) (p : CapRotation) : ℝ :=
  normalizedReferenceExcess rho p.2.1 (p.1,p.2.2.1,p.2.2.2)

noncomputable def faceDerivative (rho : ℝ) (p : CapRotation) : ℝ :=
  fderiv ℝ (referenceEnergy rho) p (sampleInclusion (1,1))

private theorem zeroScaleFace {rho k : ℝ} (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) :
    (fun z => faceDerivative rho (0,k,(k,k),z)) =ᶠ[𝓝 ((k,k) : ℝ × ℝ)]
      (fun z => coordinateSum (movingGradient rho ((0,k),z))) := by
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
  have hSample := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,1))
    (differentiateSample 0 k (k,k) z hEdiff)
  change (fderiv ℝ (fun q => normalizedReferenceExcess rho k (0,(k,k),q)) z) (1,1) =
    faceDerivative rho (embed z) at hSample
  change faceDerivative rho (embed z) = _
  rw [← hSample, zeroScaleSample rho k (k,k) z hPdiff]
  change fderiv ℝ profile z (1,1) =
    fderiv ℝ profile z (1,0) + fderiv ℝ profile z (0,1)
  rw [← map_add]
  congr 1
  norm_num

private theorem faceDerivativeSmooth {rho k : ℝ} (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) :
    ContDiffAt ℝ 2 (faceDerivative rho) (0,k,(k,k),(k,k)) := by
  exact ((referenceSmooth hRho hk).fderiv_right
    (by norm_num : (2 : WithTop ℕ∞)+1 ≤ 3)).clm_apply contDiffAt_const

private theorem faceDerivativeJacobian {rho k A D : ℝ} (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0)
    (hJac : (fderiv ℝ (movingGradient rho) ((0,k),(k,k))).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) = diagonalMap (10*A) (2*D)) :
    (fderiv ℝ (faceDerivative rho) (0,k,(k,k),(k,k))).comp sampleInclusion =
      coordinateSum.comp (diagonalMap (10*A) (2*D)) := by
  have hSmooth := faceDerivativeSmooth hRho hk
  have hDiff := hSmooth.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  rw [← differentiateSample 0 k (k,k) (k,k) hDiff, (zeroScaleFace hRho hk).fderiv_eq]
  exact coordinateSumDerivative
    ((moving_gradient_smooth (w := k) (q := k) hRho hk).differentiableAt (by norm_num)) hJac

private theorem face_minimum_of_comparison
    {E F : ℝ → ℝ} {l u a b H D η : ℝ}
    (hla : l < a) (hab : a < b) (hbu : b < u)
    (hH : 0 < H) (hD : 0 < D)
    (hηH : η < 2*H) (hηD : η < 2*D)
    (hDeriv : ∀ r ∈ Icc l u, HasDerivAt E (F r) r)
    (hCont : ContinuousOn F (Icc l u))
    (hMono : StrictMonoOn F (Icc l u))
    (hFirst : ∀ r ∈ Icc a b,
      |F r - (2*H*(r-a)+2*D*(r-b))| ≤ η*(b-a))
    (hEnergy : ∀ r ∈ Icc a b,
      |E r-(H*(r-a)^2+D*(r-b)^2)| ≤ η*(b-a)^2) :
    ∃ m ∈ Ioo a b, ∃ _hm : IsMinOn E (Icc l u) m,
      (∀ r ∈ Icc l u, E r = E m → r = m) ∧
      |m-(H*a+D*b)/(H+D)| ≤ η/(2*(H+D))*(b-a) ∧
      |E m-H*D/(H+D)*(b-a)^2| ≤ η*(b-a)^2 := by
  have hsub : Icc a b ⊆ Icc l u := Icc_subset_Icc hla.le hbu.le
  have hgap : 0 < b-a := sub_pos.mpr hab
  have hSignA : F a < 0 := by
    have ha := (abs_le.mp (hFirst a (left_mem_Icc.mpr hab.le))).2
    have hstrict := mul_lt_mul_of_pos_right hηD hgap
    linarith only [ha, hstrict]
  have hSignB : 0 < F b := by
    have hb := (abs_le.mp (hFirst b (right_mem_Icc.mpr hab.le))).1
    have hstrict := mul_lt_mul_of_pos_right hηH hgap
    linarith only [hb, hstrict]
  obtain ⟨m, hm, hFm⟩ := intermediate_value_Icc hab.le (hCont.mono hsub)
    (show (0 : ℝ) ∈ Icc (F a) (F b) from ⟨hSignA.le,hSignB.le⟩)
  have hm' : m ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hm.1 ?_,lt_of_le_of_ne hm.2 ?_⟩
    · intro he
      rw [he] at hSignA
      exact hSignA.ne hFm
    · intro he
      rw [← he] at hSignB
      exact hSignB.ne' hFm
  have hmI := hsub hm
  have hEcont : ContinuousOn E (Icc l u) :=
    fun r hr => (hDeriv r hr).continuousAt.continuousWithinAt
  have hstrict (r : ℝ) (hr : r ∈ Icc l u) (hne : r ≠ m) : E m < E r := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hI : Icc r m ⊆ Icc l u := Icc_subset_Icc hr.1 hmI.2
      obtain ⟨c,hc,hSlope⟩ := exists_hasDerivAt_eq_slope E F hlt
        (hEcont.mono hI) (fun c hc => hDeriv c (hI (Ioo_subset_Icc_self hc)))
      have hNeg : F c < 0 := hFm ▸ hMono (hI (Ioo_subset_Icc_self hc)) hmI hc.2
      rw [hSlope] at hNeg
      have hSub := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hNeg
      exact sub_neg.mp (by simpa only [zero_mul] using hSub)
    · have hI : Icc m r ⊆ Icc l u := Icc_subset_Icc hmI.1 hr.2
      obtain ⟨c,hc,hSlope⟩ := exists_hasDerivAt_eq_slope E F hgt
        (hEcont.mono hI) (fun c hc => hDeriv c (hI (Ioo_subset_Icc_self hc)))
      have hPos : 0 < F c := hFm ▸ hMono hmI (hI (Ioo_subset_Icc_self hc)) hc.1
      rw [hSlope] at hPos
      have hSub := (lt_div_iff₀ (sub_pos.mpr hgt)).mp hPos
      exact sub_pos.mp (by simpa only [zero_mul] using hSub)
  have hMin : IsMinOn E (Icc l u) m := by
    intro r hr
    by_cases he : r = m
    · simp [he]
    · exact (hstrict r hr he).le
  refine ⟨m,hm',hMin,fun r hr he => by_contradiction fun hne => (hstrict r hr hne).ne he.symm,?_,?_⟩
  · have h := hFirst m hm
    have hsum : 0 < H+D := add_pos hH hD
    have hEq : F m - (2*H*(m-a)+2*D*(m-b)) =
        -(2*(H+D)*(m-(H*a+D*b)/(H+D))) := by
      rw [hFm]
      field_simp [hsum.ne']
      ring
    rw [hEq,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 2*(H+D))] at h
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 2*(H+D))]
    simpa only [mul_comm (2*(H+D))] using h
  · let p := (H*a+D*b)/(H+D)
    have hsum : 0 < H+D := add_pos hH hD
    have hp : p ∈ Icc a b := by
      dsimp [p]
      constructor
      · rw [le_div_iff₀ hsum]
        nlinarith only [mul_nonneg hD.le hgap.le]
      · rw [div_le_iff₀ hsum]
        nlinarith only [mul_nonneg hH.le hgap.le]
    have hSquare (r : ℝ) : H*(r-a)^2+D*(r-b)^2 =
        H*D/(H+D)*(b-a)^2 + (H+D)*(r-p)^2 := by
      dsimp [p]
      field_simp [hsum.ne']
      ring
    have hLow := (abs_le.mp (hEnergy m hm)).1
    have hHigh := (abs_le.mp (hEnergy p hp)).2
    rw [hSquare] at hLow hHigh
    have hMinP : E m ≤ E p := hMin (hsub hp)
    simp only [sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,add_zero] at hHigh
    exact abs_le.mpr ⟨by linarith only [hLow, mul_nonneg hsum.le (sq_nonneg (m-p))],
      by linarith only [hHigh,hMinP]⟩

theorem reference_face_difference {rho k A D : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0)
    (hJac : (fderiv ℝ (movingGradient rho) ((0,k),(k,k))).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) = diagonalMap (10*A) (2*D)) :
    let o : CapRotation := (0,k,(k,k),(k,k))
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ t w x y z,
      (t,w,x,y) ∈ Metric.ball o R → (t,w,x,z) ∈ Metric.ball o R →
      |faceDerivative rho (t,w,x,z) - faceDerivative rho (t,w,x,y)
        - (10*A*(z.1-y.1)+2*D*(z.2-y.2))| ≤
        C * max ‖(t,w,x,y)-o‖ ‖(t,w,x,z)-o‖ * ‖z-y‖ := by
  intro o
  obtain ⟨C,R,hC,hR,hRate⟩ := two_point_rate (faceDerivativeSmooth hRho hk)
  refine ⟨C,R,hC,hR,?_⟩
  intro t w x y z hy hz
  have hDiff : (t,w,x,z)-(t,w,x,y) = sampleInclusion (z-y) := by
    ext <;> simp [sampleInclusion]
  have hNorm : ‖(t,w,x,z)-(t,w,x,y)‖ = ‖z-y‖ := by
    rw [hDiff]
    simp [sampleInclusion, Prod.norm_def]
  have hModel : fderiv ℝ (faceDerivative rho) o ((t,w,x,z)-(t,w,x,y)) =
        10*A*(z.1-y.1)+2*D*(z.2-y.2) := by
    rw [hDiff]
    change ((fderiv ℝ (faceDerivative rho) o).comp sampleInclusion) (z-y) = _
    rw [faceDerivativeJacobian hRho hk hJac]
    simp [coordinateSum, diagonalMap]
  simpa only [o, Real.norm_eq_abs, hModel, hNorm] using hRate (t,w,x,y) hy (t,w,x,z) hz

theorem reference_face_slice {rho t w r : ℝ} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (referenceEnergy rho) (t,w,x,(r,r))) :
    HasDerivAt (fun q => normalizedReferenceExcess rho w (t,x,(q,q)))
      (faceDerivative rho (t,w,x,(r,r))) r := by
  let e (u : ℝ) : CapRotation := (t,w,x,(u,u))
  have hLine : HasDerivAt e (sampleInclusion (1,1)) r := by
    have hDiag : HasDerivAt (fun u : ℝ => (u,u)) ((1,1) : ℝ × ℝ) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_id r)
    have hL := (sampleInclusion.hasFDerivAt (x := (r,r))).comp_hasDerivAt_of_eq r hDiag rfl
    have hLift := hL.const_add ((t,w,x,(0,0)) : CapRotation)
    have hE : (fun u : ℝ => (t,w,x,(0,0)) + sampleInclusion (u,u)) = e := by
      funext u
      ext <;> simp [e,sampleInclusion]
    change HasDerivAt (fun u : ℝ => (t,w,x,(0,0)) + sampleInclusion (u,u))
      (sampleInclusion (1,1)) r at hLift
    rw [hE] at hLift
    exact hLift
  change HasDerivAt (referenceEnergy rho ∘ e) (faceDerivative rho (e r)) r
  change DifferentiableAt ℝ (referenceEnergy rho) (e r) at hf
  have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq r hLine rfl
  exact h

private theorem reference_face_zero {rho k : ℝ} (hRho : rho ∈ Ioo 0 1) (hk : k ≠ 0) :
    ∀ᶠ b : Param in 𝓝 (0,k,k,k),
      movingGradient rho ((b.1,b.2.1),b.2.2) = 0 →
        faceDerivative rho (b.1,b.2.1,b.2.2,b.2.2) = 0 := by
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
  exact (congrArg (fun f : (ℝ × ℝ) →L[ℝ] ℝ => f (1,1)) hEq).symm

open MovingCapWeakGap.ContactDeficit MovingCapWeakGap.ContactCapCurvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction WeightedCappedLimit QuarticDepthInfima

private theorem reference_face_local {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hkDef : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ t w (x : ℝ × ℝ),
      let n := t+|w-k|+‖x-(k,k)‖
      let E (r : ℝ) := normalizedReferenceExcess rho w (t,x,(r,r))
      0 < t → n < R → x.1 < x.2 → movingGradient rho ((t,w),x) = 0 →
      ∃ m ∈ Ioo x.1 x.2, IsMinOn E (Icc (k-R) (k+R)) m ∧
        (∀ r ∈ Icc (k-R) (k+R), E r = E m → r = m) ∧
        |m-(H*x.1+D*x.2)/(H+D)| ≤ C*n*(x.2-x.1) ∧
        |E m-H*D/(H+D)*(x.2-x.1)^2| ≤ C*n*(x.2-x.1)^2 := by
  intro H D
  obtain ⟨hRho,hA,_,hD,hk,_,hJac,_⟩ := moving_stationary_branch hRoot hkDef
  have hH : 0 < H := by dsimp [H]; positivity
  let o : CapRotation := (0,k,(k,k),(k,k))
  let o' : (ℝ × ℝ) × (ℝ × ℝ) := ((0,k),(k,k))
  obtain ⟨B,S,hB,hS,hDiff⟩ := reference_face_difference hRho hk.ne' hJac
  obtain ⟨J,U,hJ,hU,hEnergy⟩ := reference_energy_rate hRoot hkDef
  obtain ⟨V,hV,hSmooth⟩ := Metric.eventually_nhds_iff_ball.mp
    ((referenceSmooth hRho hk.ne').eventually (by norm_num))
  obtain ⟨W,hW,hStationary⟩ := Metric.eventually_nhds_iff_ball.mp (reference_face_zero hRho hk.ne')
  let K := B+2*J+1
  have hK : 0 < K := by dsimp [K]; positivity
  let R := min (min S U) (min (min V W) (min 1 (min H D / K))) / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hHalf : R < min (min S U) (min (min V W) (min 1 (min H D / K))) := by
    dsimp [R] at hR ⊢
    linarith only [hR]
  have hRS : R < S := hHalf.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hRU : R < U := hHalf.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hRV : R < V := hHalf.trans_le
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hRW : R < W := hHalf.trans_le
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hR1 : R < 1 := hHalf.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hKR : K*R < min H D := by
    rw [mul_comm]
    apply (lt_div_iff₀ hK).mp
    exact hHalf.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨R,K+K/(2*(H+D)),hR,by positivity,?_⟩
  intro t w x n E ht hn hOrder hGrad
  let M := ‖x-((k,k) : ℝ × ℝ)‖
  let F (r : ℝ) := faceDerivative rho (t,w,x,(r,r))
  have htN : t ≤ n := by dsimp [n]; linarith only [abs_nonneg (w-k), norm_nonneg (x-(k,k))]
  have hwN : |w-k| ≤ n := by dsimp [n]; linarith only [ht, norm_nonneg (x-(k,k))]
  have hmN : M ≤ n := by dsimp [n,M]; linarith only [ht, abs_nonneg (w-k)]
  have hN : 0 ≤ n := ht.le.trans htN
  have hxNorm : M = max |x.1-k| |x.2-k| := by simp [M,Prod.norm_def,Real.norm_eq_abs]
  have hx₁ : |x.1-k| ≤ M := hxNorm ▸ (le_max_left _ _)
  have hx₂ : |x.2-k| ≤ M := hxNorm ▸ (le_max_right _ _)
  have hLeft : k-R < x.1 := by
    have := (abs_le.mp hx₁).1
    linarith only [this,hmN,hn]
  have hRight : x.2 < k+R := by
    have := (abs_le.mp hx₂).2
    linarith only [this,hmN,hn]
  have hAbs (r : ℝ) (hr : r ∈ Icc x.1 x.2) : |r-k| ≤ M := by
    exact abs_le.mpr ⟨((abs_le.mp hx₁).1).trans (sub_le_sub_right hr.1 _),
      (sub_le_sub_right hr.2 _).trans (abs_le.mp hx₂).2⟩
  have hNear {z : ℝ × ℝ} {L : ℝ} (htL : t ≤ L) (hwL : |w-k| ≤ L)
      (hxL : M ≤ L) (hzL : ‖z-((k,k) : ℝ × ℝ)‖ ≤ L) :
      ‖(t,w,x,z)-o‖ ≤ L := by
    change ‖(t-0,w-k,x-(k,k),z-(k,k))‖ ≤ L
    rw [Prod.norm_def, Prod.norm_def, Prod.norm_def, sub_zero, Real.norm_eq_abs,
      abs_of_pos ht, Real.norm_eq_abs]
    exact max_le htL (max_le hwL (max_le hxL hzL))
  have hNear' {z : ℝ × ℝ} (hz : ‖z-((k,k) : ℝ × ℝ)‖ ≤ n) :
      ‖((t,w),z)-o'‖ ≤ n := by
    change ‖((t-0,w-k),z-(k,k))‖ ≤ n
    rw [Prod.norm_def, Prod.norm_def, sub_zero, Real.norm_eq_abs, abs_of_pos ht,
      Real.norm_eq_abs]
    exact max_le (max_le htN hwN) hz
  have hDiagNorm (r : ℝ) : ‖((r,r) : ℝ × ℝ)-(k,k)‖ = |r-k| := by
    simp [Prod.norm_def,Real.norm_eq_abs]
  have hIn (r : ℝ) (hr : r ∈ Icc (k-R) (k+R)) : ‖(t,w,x,(r,r))-o‖ ≤ R := by
    apply hNear (htN.trans hn.le) (hwN.trans hn.le) (hmN.trans hn.le)
    rw [hDiagNorm]
    exact abs_le.mpr ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
  have hInSmall (r : ℝ) (hr : r ∈ Icc x.1 x.2) : ‖(t,w,x,(r,r))-o‖ ≤ n :=
    hNear htN hwN hmN ((hDiagNorm r).symm ▸ (hAbs r hr |>.trans hmN))
  have hBase := hNear (z := x) htN hwN hmN hmN
  have hBall {T : ℝ} {p : CapRotation} (hp : ‖p-o‖ < T) :
      p ∈ Metric.ball o T := by simpa only [Metric.mem_ball,dist_eq_norm] using hp
  have hBZ : (t,w,x) ∈ Metric.ball ((0,k,k,k) : Param) W := by
    rw [Metric.mem_ball,dist_eq_norm]
    change ‖(t-0,w-k,x-(k,k))‖ < W
    rw [Prod.norm_def, Prod.norm_def, sub_zero, Real.norm_eq_abs, abs_of_pos ht,
      Real.norm_eq_abs]
    exact (max_le htN (max_le hwN hmN)).trans_lt (hn.trans hRW)
  have hZero := hStationary (t,w,x) hBZ hGrad
  have hDeriv (r : ℝ) (hr : r ∈ Icc (k-R) (k+R)) : HasDerivAt E (F r) r :=
    reference_face_slice ((hSmooth _ (hBall ((hIn r hr).trans_lt hRV))).differentiableAt (by norm_num))
  have hCont : ContinuousOn F (Icc (k-R) (k+R)) := by
    intro r hr
    let e (r : ℝ) : CapRotation := (t,w,x,(r,r))
    have he : Continuous e := by unfold e; fun_prop
    have hF := (hSmooth _ (hBall ((hIn r hr).trans_lt hRV))).fderiv_right
      (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 3)
    have hD := (hF.clm_apply (g := fun _ => sampleInclusion (1,1)) contDiffAt_const).continuousAt
    exact (hD.comp (x := r) (he.continuousAt)).continuousWithinAt
  have hMono : StrictMonoOn F (Icc (k-R) (k+R)) := by
    intro r hr q hq hl
    have h := hDiff t w x (r,r) (q,q)
      (hBall ((hIn r hr).trans_lt hRS)) (hBall ((hIn q hq).trans_lt hRS))
    have hqpos := sub_pos.mpr hl
    have hNorm : ‖((q,q) : ℝ × ℝ)-(r,r)‖ = q-r := by
      simp [Prod.norm_def,Real.norm_eq_abs,abs_of_pos hqpos]
    rw [hNorm] at h
    have hError := (abs_le.mp h).1
    have hSmall : B * max ‖(t,w,x,(r,r))-o‖ ‖(t,w,x,(q,q))-o‖ < H+D := by
      calc
        _ ≤ B*R := mul_le_mul_of_nonneg_left (max_le (hIn r hr) (hIn q hq)) hB
        _ ≤ K*R := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith only [hJ]) hR.le
        _ < min H D := hKR
        _ ≤ H+D := (min_le_left _ _).trans (le_add_of_nonneg_right hD.le)
    change F r < F q
    change -(B * max ‖(t,w,x,(r,r))-o‖ ‖(t,w,x,(q,q))-o‖ * (q-r)) ≤
      F q - F r - (10*anchorScaleCoefficient rho 1*(q-r)+2*D*(q-r)) at hError
    have hGap := mul_lt_mul_of_pos_right hSmall hqpos
    have hGain : 0 < (H+D)*(q-r) := by positivity
    dsimp [H] at hGap hGain
    linarith only [hError,hGap,hGain]
  have hZShift (r : ℝ) (hr : r ∈ Icc x.1 x.2) :
      ‖((r,r) : ℝ × ℝ)-x‖ ≤ x.2-x.1 := by
    rw [Prod.norm_def, max_le_iff]
    change |r-x.1| ≤ _ ∧ |r-x.2| ≤ _
    exact ⟨by rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]; linarith only [hr.2],
      by rw [abs_of_nonpos (sub_nonpos.mpr hr.2)]; linarith only [hr.1]⟩
  have hFirst (r : ℝ) (hr : r ∈ Icc x.1 x.2) :
      |F r-(2*H*(r-x.1)+2*D*(r-x.2))| ≤ K*n*(x.2-x.1) := by
    have h := hDiff t w x x (r,r) (hBall (hBase.trans_lt (hn.trans hRS)))
      (hBall ((hInSmall r hr).trans_lt (hn.trans hRS)))
    rw [hZero,sub_zero] at h
    have hH' : 10*anchorScaleCoefficient rho 1 = 2*H := by dsimp [H]; ring
    rw [hH'] at h
    refine h.trans (mul_le_mul ?_ (hZShift r hr) (norm_nonneg _) (by positivity))
    exact mul_le_mul (by dsimp [K]; linarith only [hJ]) (max_le hBase (hInSmall r hr))
      (le_max_of_le_left (norm_nonneg _)) hK.le
  have hEnergy' (r : ℝ) (hr : r ∈ Icc x.1 x.2) :
      |E r-(H*(r-x.1)^2+D*(r-x.2)^2)| ≤ K*n*(x.2-x.1)^2 := by
    have hx' := hNear' hmN
    have hz' := hNear' ((hDiagNorm r).symm ▸ (hAbs r hr |>.trans hmN))
    have h' := hEnergy t w x (r,r)
      (by simpa only [Metric.mem_ball,dist_eq_norm] using hx'.trans_lt (hn.trans hRU))
      (by simpa only [Metric.mem_ball,dist_eq_norm] using hz'.trans_lt (hn.trans hRU))
      (hBall (hBase.trans_lt (hn.trans hRU)))
      (hBall ((hInSmall r hr).trans_lt (hn.trans hRU)))
    dsimp only at h'
    rw [hGrad] at h'
    simp only [Prod.fst_zero,Prod.snd_zero,zero_mul,zero_add,add_zero,forall_const] at h'
    have ht2 : t^2 ≤ n := by
      rw [pow_two]
      exact (mul_le_of_le_one_right ht.le (htN.trans (hn.trans hR1).le)).trans htN
    have hz2 := pow_le_pow_left₀ (norm_nonneg _) (hZShift r hr) 2
    calc
      _ ≤ _ := h'
      _ ≤ _ := by
        apply mul_le_mul _ hz2 (sq_nonneg _) (by positivity)
        calc
          _ ≤ J*(n+n) := mul_le_mul_of_nonneg_left (add_le_add ht2 (max_le hx' hz')) hJ
          _ ≤ K*n := by
            have hJK : J+J ≤ K := by dsimp [K]; linarith only [hB]
            rw [show J*(n+n) = (J+J)*n by ring]
            exact mul_le_mul_of_nonneg_right hJK hN
  have hTiny : K*n < min H D := (mul_lt_mul_of_pos_left hn hK).trans hKR
  have hTinyH : K*n < H := hTiny.trans_le (min_le_left _ _)
  have hTinyD : K*n < D := hTiny.trans_le (min_le_right _ _)
  obtain ⟨m,hm,hMin,hUnique,hPosition,hValue⟩ := face_minimum_of_comparison hLeft hOrder hRight hH hD
    (by linarith only [hTinyH,hH])
    (by linarith only [hTinyD,hD])
    hDeriv hCont hMono hFirst hEnergy'
  refine ⟨m,hm,hMin,hUnique,?_,?_⟩
  · have hCoef : K*n/(2*(H+D)) ≤ (K+K/(2*(H+D)))*n := by
      calc
        _ = K/(2*(H+D))*n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK.le) hN
    exact hPosition.trans (mul_le_mul_of_nonneg_right hCoef (sub_nonneg.mpr hOrder.le))
  · have hCoef : K ≤ K+K/(2*(H+D)) := le_add_of_nonneg_right (by positivity)
    exact hValue.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCoef hN) (sq_nonneg _))

private theorem transfer_gap_rate {g d e A B L c E P : ℝ} (hg : 0 < g) (hd : 0 < d)
    (he : 0 ≤ e) (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L) (hc : 0 ≤ c)
    (hTiny : B*e ≤ 1) (hGap : |g-d| ≤ B*e*d)
    (hPos : |P| ≤ A*(L*e)*g) (hVal : |E-c*g^2| ≤ A*(L*e)*g^2) :
    |P| ≤ (2*A*L+4*A*L+3*c*B)*e*d ∧
      |E/d^2-c| ≤ (2*A*L+4*A*L+3*c*B)*e := by
  have hg₂ : g ≤ 2*d := by
    have h := (abs_le.mp hGap).2.trans (mul_le_of_le_one_left hd.le hTiny)
    linarith only [h]
  have hSum : 0 ≤ g+d := add_nonneg hg.le hd.le
  have hSquare : |g^2-d^2| ≤ 3*B*e*d^2 := by
    rw [show g^2-d^2 = (g-d)*(g+d) by ring,abs_mul,abs_of_nonneg hSum]
    calc
      _ ≤ (B*e*d)*(3*d) := mul_le_mul hGap (by linarith only [hg₂]) hSum (by positivity)
      _ = _ := by ring
  have hBound : g^2 ≤ (2*d)^2 := pow_le_pow_left₀ hg.le hg₂ _
  refine ⟨?_,?_⟩
  · calc
      _ ≤ A*(L*e)*(2*d) := hPos.trans (mul_le_mul_of_nonneg_left hg₂ (by positivity))
      _ ≤ _ := by
        have hx : 0 ≤ (4*A*L+3*c*B)*e*d := by positivity
        linarith only [show (2*A*L+4*A*L+3*c*B)*e*d =
          A*(L*e)*(2*d)+(4*A*L+3*c*B)*e*d by ring, hx]
  · have hd2 := pow_pos hd 2
    rw [show E/d^2-c = (E-c*d^2)/d^2 by field_simp [hd.ne'],
      abs_div,abs_of_pos hd2,div_le_iff₀ hd2]
    calc
      _ = |(E-c*g^2)+c*(g^2-d^2)| := by congr 1; ring
      _ ≤ |E-c*g^2|+|c*(g^2-d^2)| := abs_add_le ..
      _ ≤ A*(L*e)*(2*d)^2+c*(3*B*e*d^2) := by
        rw [abs_mul,abs_of_nonneg hc]
        exact add_le_add (hVal.trans (mul_le_mul_of_nonneg_left hBound (by positivity)))
          (mul_le_mul_of_nonneg_left hSquare hc)
      _ ≤ _ := by
        have hx : 0 ≤ 2*A*L*e*d^2 := by positivity
        linarith only [show (2*A*L+4*A*L+3*c*B)*e*d^2 =
          A*(L*e)*(2*d)^2+c*(3*B*e*d^2)+2*A*L*e*d^2 by ring, hx]

set_option maxHeartbeats 3000000 in
/-- The actual reference-direction energy has a unique local upper-face minimum with a linear
relative rate above contact. -/
theorem moving_cap_upper_face_minimum :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap, weight, depth, direction) := input
      lineHessian (normalizeCost 1 0 weight cap) depth direction
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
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
        ∃ m ∈ Ioo (k-R) (k+R), IsMinOn E (Icc (k-R) (k+R)) m ∧
          (∀ r ∈ Icc (k-R) (k+R), E r = E m → r = m) ∧
          |m-(H*x.1+D*x.2)/(H+D)| ≤ C*(t+|w-k|)*d ∧
          |E m/d^2-H*D/(H+D)| ≤ C*(t+|w-k|) := by
  intro readH rho hRoot k H D f q
  obtain ⟨W,B,hW0,_,hW,hB,hOpt,hGap⟩ := moving_cap_contact_face_rate (rho := rho) hRoot
  obtain ⟨s,a,U,hs0,hs,_,_,_,_,hStationary,_,_,_,hBranch⟩ := contact_branch_values (k := k) hRoot rfl
  obtain ⟨_,hA,_,hD,_,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  have hH : 0 < H := by dsimp [H]; positivity
  let c := H*D/(H+D)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  obtain ⟨R,A,hR,hA0,hFace⟩ := reference_face_local (k := k) hRoot rfl
  obtain ⟨Ls,V,hV,hLipschitz⟩ := (hs.of_le (by norm_num)).exists_lipschitzOnWith
  let L := 1+(Ls : ℝ)
  have hL : 0 < L := by dsimp [L]; positivity
  let ε (p : ℝ × ℝ) := |p.1|+|p.2-k|
  have hε : Continuous ε := by unfold ε; fun_prop
  have hT : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,k), ε p < min (R/L) (1/(B+1)) := by
    apply hε.continuousAt.eventually_lt continuousAt_const
    dsimp [ε]
    rw [abs_zero,sub_self,abs_zero,add_zero]
    positivity
  let C := 2*A*L+4*A*L+3*c*B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hResult : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,k), 0 < p.1 →
      (∃ y ∈ cappedUnitDirections, f p y = q p ∧
        ∀ z ∈ cappedUnitDirections, f p z = q p →
          z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      ∀ y ∈ cappedUnitDirections, f p y = q p → W p.1 < p.2 →
        let x := scaledDepth p.1 y.1
        let d := p.2-W p.1
        let E (r : ℝ) := normalizedReferenceExcess rho p.2 (p.1,x,(r,r))
        ∃ m ∈ Ioo (k-R) (k+R), IsMinOn E (Icc (k-R) (k+R)) m ∧
          (∀ r ∈ Icc (k-R) (k+R), E r = E m → r = m) ∧
          |m-(H*x.1+D*x.2)/(H+D)| ≤ C*(p.1+|p.2-k|)*d ∧
          |E m/d^2-c| ≤ C*(p.1+|p.2-k|) := by
    filter_upwards [hOpt,hGap,hBranch,hStationary,hV,hT] with p hpOpt hpGap hpBranch hpStat hpV hpT
    intro ht
    refine ⟨hpOpt ht,?_⟩
    intro y hy hyQ hRight
    let x := scaledDepth p.1 y.1
    let d := p.2-W p.1
    let e := p.1+|p.2-k|
    let E (r : ℝ) := normalizedReferenceExcess rho p.2 (p.1,x,(r,r))
    let g := x.2-x.1
    have hd : 0 < d := sub_pos.mpr hRight
    have he : 0 < e := by dsimp [e]; positivity
    obtain ⟨y₀,hy₀,hy₀Q,hClass₀⟩ := hpOpt ht
    have hInactive := (hClass₀ y hy hyQ).2
    have hyFace : y.1.2 ≠ 1 := fun hh => hRight.not_ge (hInactive.mp hh)
    obtain ⟨_,_,_,hClass⟩ := hpBranch ht
    obtain ⟨hCut,hDepth,_⟩ := hClass y hy hyQ
    rw [ite_eq_right (mt hCut.mpr hyFace)] at hDepth
    have hx : x = s p := hDepth
    have hGrad : movingGradient rho (p,x) = 0 := hx.symm ▸ hpStat
    have hg : 0 < g := by
      change 0 < (1-(y.1.1+y.1.2)/2)/p.1-(y.1.2-y.1.1)/2/p.1
      rw [← sub_div]
      exact div_pos (by linarith only [lt_of_le_of_ne hy.1.2.2 hyFace]) ht
    have hGap' : |g-d| ≤ B*e*d := by
      simpa only [g,x,d,e,max_eq_right hd.le] using hpGap ht y hy hyQ
    have hParam : ‖p-(0,k)‖ ≤ e := by
      rw [Prod.norm_def,Real.norm_eq_abs, Real.norm_eq_abs]
      change max |p.1-0| |p.2-k| ≤ e
      rw [sub_zero,abs_of_pos ht]
      exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left ht.le)
    have hDepthNear : ‖x-(k,k)‖ ≤ (Ls : ℝ)*e := by
      have hLip := hLipschitz.dist_le_mul p hpV (0,k) (mem_of_mem_nhds hV)
      rw [dist_eq_norm,dist_eq_norm,hs0,← hx] at hLip
      exact hLip.trans (mul_le_mul_of_nonneg_left hParam (by positivity))
    let n := e+‖x-(k,k)‖
    have hnLe : n ≤ L*e := by
      unfold n L
      rw [add_mul,one_mul]
      exact add_le_add (le_refl e) hDepthNear
    have hεe : ε p = e := by simp [ε,e,abs_of_pos ht]
    rw [hεe] at hpT
    have hSmall : n < R := hnLe.trans_lt ((lt_div_iff₀ hL).mp (hpT.trans_le (min_le_left _ _))
      |> fun h => by rwa [mul_comm] at h)
    have hBsmall : B*e ≤ 1 := by
      have hlt := (lt_div_iff₀ (by positivity : 0 < B+1)).mp (hpT.trans_le (min_le_right _ _))
      nlinarith only [he, hlt]
    obtain ⟨m,hm,hMin,hUni,hPos,hVal⟩ := hFace p.1 p.2 x ht hSmall (sub_pos.mp hg) hGrad
    have hm₁ : k-R < x.1 := by
      have hh : |x.1-k| ≤ ‖x-(k,k)‖ := by
        rw [Prod.norm_def]
        exact le_max_left _ _
      have := (abs_le.mp hh).1
      dsimp [n] at hSmall
      linarith only [this,hSmall,he]
    have hm₂ : x.2 < k+R := by
      have hh : |x.2-k| ≤ ‖x-(k,k)‖ := by
        rw [Prod.norm_def]
        exact le_max_right _ _
      have := (abs_le.mp hh).2
      dsimp [n] at hSmall
      linarith only [this,hSmall,he]
    have hCoeff := mul_le_mul_of_nonneg_left hnLe hA0
    have hPos' := hPos.trans (mul_le_mul_of_nonneg_right hCoeff hg.le)
    have hVal' := hVal.trans (mul_le_mul_of_nonneg_right hCoeff (sq_nonneg g))
    refine ⟨m,⟨hm₁.trans hm.1,hm.2.trans hm₂⟩,hMin,hUni,?_⟩
    exact transfer_gap_rate hg hd he.le hA0 hB hL.le hc hBsmall hGap' hPos' hVal'
  obtain ⟨δ,hδ,hFin⟩ := Metric.eventually_nhds_iff_ball.mp hResult
  refine ⟨W,R,C,δ,hW0,hW,hR,hC,hδ,?_⟩
  intro t w ht htδ hw
  apply hFin (t,w) _ ht
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero,abs_of_pos ht]
  exact ⟨htδ,hw⟩

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.UpperFaceMinimum
