/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCurve
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCurve
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Existence, uniqueness and exact contact of the joint optimum near the critical cap offset. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeakGapLocalization

/-! The exact transition between upper-depth contact and an interior optimum. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCurve

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapWeakGap FixedCapAnchorRadial SignedDirectionGain WeightedCappedLimit QuarticDepthInfima
open JointDirectionReduction ContactProfile

noncomputable section

def depthGradient (F : (ℝ × ℝ) → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (fderiv ℝ F x (1,0), fderiv ℝ F x (0,1))

private def leadingProfile (A b D w : ℝ) (x : ℝ × ℝ) : ℝ :=
  A*x.1^2 + b/x.1^3 + D*(x.2-w)^2

def diagonalMap (a d : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (d • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem leading_gradient (A b D w : ℝ) {x : ℝ × ℝ} (hx : x.1 ≠ 0) :
    depthGradient (leadingProfile A b D w) x =
      (2*A*x.1-3*b/x.1^4, 2*D*(x.2-w)) := by
  let R (r : ℝ) := A*r^2 + b/r^3
  let Q (q : ℝ) := D*(q-w)^2
  have hR : HasDerivAt R ((2*x.1)*A + -(b*((3:ℝ)*x.1^2))/(x.1^3)^2) x.1 := by
    unfold R
    convert ((hasDerivAt_pow 2 x.1).const_mul A).add
      ((hasDerivAt_const x.1 b).div (hasDerivAt_pow 3 x.1) (pow_ne_zero 3 hx)) using 1
    field_simp [hx]
    ring
  have hR' : HasDerivAt R (2*A*x.1-3*b/x.1^4) x.1 := by
    convert hR using 1
    field_simp [hx]
    ring
  have hQ : HasDerivAt Q (2*D*(x.2-w)) x.2 := by
    unfold Q
    convert ((((hasDerivAt_id x.2).sub_const w).pow 2).const_mul D) using 1
    · funext q
      simp
    · norm_num
      ring
  have h1 := hR'.hasFDerivAt.comp x (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h2 := hQ.hasFDerivAt.comp x (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have h := h1.add h2
  change HasFDerivAt (leadingProfile A b D w) _ x at h
  unfold depthGradient
  rw [h.fderiv]
  ext <;> simp

private theorem leading_stationary {A b D w k : ℝ} (hk : 0 < k)
    (hScale : 2*A*k^5 = 3*b) :
    depthGradient (leadingProfile A b D w) (k,w) = 0 := by
  rw [leading_gradient A b D w hk.ne']
  have hh : 2*A*k=3*b/k^4 := by
    apply (eq_div_iff (pow_ne_zero 4 hk.ne')).2
    linear_combination hScale
  simp [hh]

private theorem leading_gradient_derivative {A b D w k : ℝ} (hk : 0 < k)
    (hScale : 2*A*k^5 = 3*b) :
    HasFDerivAt (depthGradient (leadingProfile A b D w)) (diagonalMap (10*A) (2*D)) (k,w) := by
  have hEq : depthGradient (leadingProfile A b D w) =ᶠ[𝓝 (k,w)]
      (fun x : ℝ × ℝ => (2*A*x.1-3*b/x.1^4, 2*D*(x.2-w))) := by
    filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds hk :
      Ioi 0 ∈ 𝓝 ((k,w) : ℝ × ℝ).1)] with x hx
    exact leading_gradient A b D w (ne_of_gt hx)
  let R (r : ℝ) := 2*A*r-3*b/r^4
  have hRec := (hasDerivAt_const k (3*b)).div (hasDerivAt_pow 4 k) (pow_ne_zero 4 hk.ne')
  have hCalc := ((hasDerivAt_id k).const_mul (2*A)).sub hRec
  have hV : 2*A*1 - (0*k^4-3*b*(4*k^3))/(k^4)^2 = 10*A := by
    field_simp [hk.ne']
    linear_combination (-4 : ℝ) * hScale
  have hR : HasDerivAt R (10*A) k := by
    rw [← hV]
    exact hCalc
  have hQ : HasDerivAt (fun q : ℝ => 2*D*(q-w)) (2*D) w := by
    simpa using (((hasDerivAt_id w).sub_const w).const_mul (2*D))
  have h1 := hR.hasFDerivAt.comp (k,w) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h2 := hQ.hasFDerivAt.comp (k,w) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have h := h1.prodMk h2
  have he : (ContinuousLinearMap.toSpanSingleton ℝ (10*A) ∘L ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.toSpanSingleton ℝ (2*D) ∘L ContinuousLinearMap.snd ℝ ℝ ℝ) =
        diagonalMap (10*A) (2*D) := by
    ext <;> simp [diagonalMap, mul_comm]
  change HasFDerivAt (fun x : ℝ × ℝ => (R x.1, 2*D*(x.2-w))) _ (k,w) at h
  rw [he] at h
  exact h.congr_of_eventuallyEq hEq

private theorem diagonalMap_invertible {a d : ℝ} (ha : a ≠ 0) (hd : d ≠ 0) :
    (diagonalMap a d).IsInvertible := by
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := {
    toLinearEquiv := {
      toLinearMap := (diagonalMap a d).toLinearMap
      invFun := fun x => (x.1/a,x.2/d)
      left_inv := by
        intro x
        change (a*x.1/a, d*x.2/d) = x
        apply Prod.ext <;> dsimp <;> field_simp
      right_inv := by
        intro x
        change (a*(x.1/a), d*(x.2/d)) = x
        apply Prod.ext <;> dsimp <;> field_simp }
    continuous_toFun := (diagonalMap a d).continuous
    continuous_invFun := by
      change Continuous (fun x : ℝ × ℝ => (x.1/a,x.2/d))
      fun_prop }
  exact ⟨e,rfl⟩

def movingGradient (rho : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  depthGradient (fun x => movingJointProfile rho (p.1.1,p.1.2,x)) p.2

theorem moving_gradient_smooth {rho w r q : ℝ} (hrho : rho ∈ Ioo 0 1) (hr : r ≠ 0) :
    ContDiffAt ℝ 2 (movingGradient rho) ((0,w),(r,q)) := by
  let p₀ : (ℝ × ℝ) × (ℝ × ℝ) := ((0,w),(r,q))
  let lift (v : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) : ℝ × ℝ × ℝ × ℝ :=
    (v.1.1.1,v.1.1.2,v.2)
  have hLift : ContDiffAt ℝ 3 lift (p₀,p₀.2) := by unfold lift; fun_prop
  have hF := (moving_joint_profile_smooth (w := w) (q := q) hrho hr).1
  have hF' : ContDiffAt ℝ 3
      (Function.uncurry (fun (p : (ℝ × ℝ) × (ℝ × ℝ)) x => movingJointProfile rho (p.1.1,p.1.2,x)))
      (p₀,p₀.2) :=
    (show ContDiffAt ℝ 3 (movingJointProfile rho ∘ lift) (p₀,p₀.2) from hF.comp (p₀,p₀.2) hLift)
  have hGrad := hF'.fderiv (m := 2) contDiffAt_snd (by norm_num)
  exact (hGrad.clm_apply contDiffAt_const).prodMk (hGrad.clm_apply contDiffAt_const)

theorem moving_stationary_branch {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hkDef : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    let A := anchorScaleCoefficient rho 1
    let b := leadingGap rho 1
    let D := radialCoefficient rho rho 1
    rho ∈ Ioo 0 1 ∧ 0 < A ∧ 0 < b ∧ 0 < D ∧ 0 < k ∧ 2*A*k^5 = 3*b ∧
    (fderiv ℝ (movingGradient rho) ((0,k),(k,k)) ∘L
        ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ) = diagonalMap (10*A) (2*D)) ∧
    (∀ w : ℝ, movingGradient rho ((0,w),(k,k)) = (2*A*k-3*b/k^4,2*D*(k-w))) ∧
    ∃ s : ℝ × ℝ → ℝ × ℝ, s (0,k) = (k,k) ∧ ContDiffAt ℝ 2 s (0,k) ∧
      (∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,s p) = 0) ∧
      (∀ᶠ v in 𝓝 ((0,k),(k,k)), movingGradient rho v = 0 ↔ s v.1 = v.2) ∧
      (∀ᶠ w in 𝓝 k, s (0,w) = (k,w)) := by
  intro A b D
  obtain ⟨hrho,hD⟩ := radial_threshold_data hRoot
  have hA : 0 < A := anchorScaleCoefficient_pos zero_lt_one (by simpa using hrho.2)
  have hb : 0 < b := leadingGap_pos zero_lt_one (by simpa using hrho.2)
  obtain ⟨hkPos,hkBal⟩ := SaturatedMovingCapWeakGap.fifth_root_balance hA hb
  have hk : 0 < k := hkDef ▸ hkPos
  have hScale : 2*A*k^5 = 3*b := hkDef ▸ hkBal.symm
  have hAt (w : ℝ) : (fun x : ℝ × ℝ => movingGradient rho ((0,w),x)) =
      depthGradient (leadingProfile A b D w) := by
    have hF : (fun x : ℝ × ℝ => movingJointProfile rho (0,w,x)) = leadingProfile A b D w := by
      funext x
      rw [moving_joint_profile_zero hrho]
      unfold A b D leadingProfile
      ring
    funext x
    unfold movingGradient
    rw [hF]
  have hG := moving_gradient_smooth (w := k) (q := k) hrho hk.ne'
  have h0 : movingGradient rho ((0,k),(k,k)) = 0 := by
    change (fun x : ℝ × ℝ => movingGradient rho ((0,k),x)) (k,k) = 0
    rw [hAt]
    exact leading_stationary hk hScale
  let L := diagonalMap (10*A) (2*D)
  let u : (ℝ × ℝ) × (ℝ × ℝ) := ((0,k),(k,k))
  let pull (x : ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) := ((0,k),x)
  let incl := ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)
  have hPull : HasFDerivAt pull incl u.2 := by
    have hE := (hasFDerivAt_const (𝕜 := ℝ) ((0 : ℝ),k) u.2).prodMk (hasFDerivAt_id u.2)
    exact hE
  have hDeriv : fderiv ℝ (movingGradient rho) u ∘L incl = L := by
    have hSide := leading_gradient_derivative (D := D) (w := k) hk hScale
    have hSide' : HasFDerivAt (movingGradient rho ∘ pull) L u.2 := by
      show HasFDerivAt (fun x : ℝ × ℝ => movingGradient rho ((0,k),x)) L u.2
      rw [hAt]
      exact hSide
    have hComp := (hG.differentiableAt (by norm_num)).hasFDerivAt.comp u.2 hPull
    exact hComp.unique hSide'
  have hInv : (fderiv ℝ (movingGradient rho) u ∘L incl).IsInvertible := by
    rw [hDeriv]
    exact diagonalMap_invertible (mul_ne_zero (by norm_num) hA.ne')
      (mul_ne_zero (by norm_num) hD.ne')
  have hG' : ContDiffAt ℝ 2 (movingGradient rho) u := hG
  let s := hG'.implicitFunction (by norm_num) hInv
  have hS := hG'.eventually_apply_implicitFunction (by norm_num) hInv
  have hU := hG'.eventually_apply_eq_iff_implicitFunction (by norm_num) hInv
  have hU' : ∀ᶠ v in 𝓝 u, movingGradient rho v = 0 ↔ s v.1 = v.2 :=
    hU.mono (fun _ h => by rwa [h0] at h)
  let z (w : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) := ((0,w),(k,w))
  have hzT : Tendsto z (𝓝 k) (𝓝 u) := by
    have hzC : ContinuousAt z k := by unfold z; fun_prop
    exact hzC.tendsto
  refine ⟨hrho,hA,hb,hD,hk,hScale,hDeriv,?_,s,
    hG'.implicitFunction_apply_self (by norm_num) hInv,
    hG'.contDiffAt_implicitFunction (by norm_num) hInv,
    hS.mono (fun _ h => h.trans h0),hU',?_⟩
  · intro w
    change (fun x : ℝ × ℝ => movingGradient rho ((0,w),x)) (k,k) = _
    rw [hAt]
    exact leading_gradient A b D w hk.ne'
  · filter_upwards [hzT.eventually hU'] with w hw
    apply hw.mp
    change (fun x : ℝ × ℝ => movingGradient rho ((0,w),x)) (k,w) = 0
    rw [hAt]
    exact leading_stationary hk hScale

theorem strictConvexOn_of_pos_second {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {s : Set E}
    (hConv : Convex ℝ s) (hSmooth : ∀ x ∈ s, ContDiffAt ℝ 2 f x)
    (hPos : ∀ x ∈ s, ∀ d : E, d ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x d d) :
    StrictConvexOn ℝ s f := by
  refine ⟨hConv,?_⟩
  intro x hx y hy hxy a b ha hb hab
  let d := y-x
  let p (t : ℝ) := x+t • d
  let g : ℝ → ℝ := f ∘ p
  have hp (u : ℝ) (hu : u ∈ Icc 0 1) : p u ∈ s := by
    have h := hConv hx hy (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
    convert h using 1
    dsimp [p,d]
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hLine (t : ℝ) : HasDerivAt p d t := by
    unfold p
    simpa using (((hasDerivAt_id t).smul_const d).const_add x)
  have hD (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt g (fderiv ℝ f (p t) d) t :=
    ((hSmooth (p t) (hp t ht)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
      t (hLine t) rfl
  have hDD (t : ℝ) (ht : t ∈ Icc 0 1) : 0 < deriv (deriv g) t := by
    have hC := hSmooth (p t) (hp t ht)
    have hDiff : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ f (p u) :=
      (hLine t).continuousAt.tendsto.eventually
        ((hC.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num))
    have hFun : (fun u => fderiv ℝ f (p u) d) =ᶠ[𝓝 t] deriv g := hDiff.mono fun u hu =>
      (hu.hasFDerivAt.comp_hasDerivAt_of_eq u (hLine u) rfl).deriv.symm
    have h1 := (hC.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h2 := (h1.hasFDerivAt.comp_hasDerivAt_of_eq t (hLine t) rfl).clm_apply
      (hasDerivAt_const t d)
    have hD2 : HasDerivAt (fun u => fderiv ℝ f (p u) d) (fderiv ℝ (fderiv ℝ f) (p t) d d) t := by
      simpa using h2
    have hD2' : HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ f) (p t) d d) t :=
      hD2.congr_of_eventuallyEq hFun.symm
    rw [hD2'.deriv]
    exact hPos (p t) (hp t ht) d (sub_ne_zero.mpr hxy.symm)
  have hS : StrictConvexOn ℝ (Icc 0 1) g :=
    strictConvexOn_of_deriv2_pos' (convex_Icc 0 1)
      (fun t ht => (hD t ht).continuousAt.continuousWithinAt) hDD
  have h := hS.2 (by norm_num : (0:ℝ) ∈ Icc 0 1) (by norm_num : (1:ℝ) ∈ Icc 0 1)
    (by norm_num : (0:ℝ) ≠ 1) ha hb hab
  have hP0 : p 0 = x := by simp [p]
  have hP1 : p 1 = y := by simp [p,d]
  have hPb : p b = a • x + b • y := by
    have haEq : a = 1-b := by linarith
    rw [haEq]
    dsimp [p,d]
    rw [smul_sub, sub_smul, one_smul]
    abel
  simpa [g,hP0,hP1,hPb] using h

private theorem eventually_positive_bilinear {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : X → (E →L[ℝ] E →L[ℝ] ℝ)} {x₀ : X} {m : ℝ} (hm : 0 < m)
    (hH : ContinuousAt H x₀) (hLower : ∀ d : E, m * ‖d‖^2 ≤ H x₀ d d) :
    ∀ᶠ x in 𝓝 x₀, ∀ d : E, d ≠ 0 → 0 < H x d d := by
  have hBall := hH.eventually (Metric.ball_mem_nhds (H x₀) hm)
  filter_upwards [hBall] with x hx d hd
  have hOp : ‖H x-H x₀‖ < m :=
    calc
      ‖H x-H x₀‖ = dist (H x) (H x₀) := (dist_eq_norm (H x) (H x₀)).symm
      _ < m := hx
  have hd2 : 0 < ‖d‖^2 := pow_pos (norm_pos_iff.mpr hd) _
  have hBound : ‖(H x-H x₀) d d‖ ≤ ‖H x-H x₀‖*‖d‖^2 := by
    calc
      _ ≤ ‖(H x-H x₀) d‖*‖d‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖H x-H x₀‖*‖d‖)*‖d‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = _ := by ring
  have hErr := hBound.trans_lt (mul_lt_mul_of_pos_right hOp hd2)
  have hErr' : -m*‖d‖^2 < H x d d-H x₀ d d := by
    simp only [sub_apply, Real.norm_eq_abs] at hErr
    simpa only [neg_mul] using (abs_lt.mp hErr).1
  linarith only [hErr',hLower d]

def movingHessian (rho : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (fun x => movingJointProfile rho (p.1.1,p.1.2,x))) p.2

theorem moving_hessian_continuous {rho w r q : ℝ} (hrho : rho ∈ Ioo 0 1) (hr : r ≠ 0) :
    ContinuousAt (movingHessian rho) ((0,w),(r,q)) := by
  let p₀ : (ℝ × ℝ) × (ℝ × ℝ) := ((0,w),(r,q))
  let lift (v : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) : ℝ × ℝ × ℝ × ℝ := (v.1.1.1,v.1.1.2,v.2)
  let S := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) x => movingJointProfile rho (p.1.1,p.1.2,x)
  have hl : ContDiffAt ℝ 3 lift (p₀,p₀.2) := by unfold lift; fun_prop
  have hS : ContDiffAt ℝ 3 (Function.uncurry S) (p₀,p₀.2) :=
    (show ContDiffAt ℝ 3 (movingJointProfile rho ∘ lift) (p₀,p₀.2) from
      (moving_joint_profile_smooth (w := w) (q := q) hrho hr).1.comp (p₀,p₀.2) hl)
  let P (p : (ℝ × ℝ) × (ℝ × ℝ)) := fderiv ℝ (S p) p.2
  have hP : ContDiffAt ℝ 2 P p₀ := hS.fderiv contDiffAt_snd (by norm_num)
  let lift' (v : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) := (v.1.1,v.2)
  have hLift' : ContDiffAt ℝ 2 lift' (p₀,p₀.2) := by unfold lift'; fun_prop
  have hP' : ContDiffAt ℝ 2 (Function.uncurry (fun (p : (ℝ × ℝ) × (ℝ × ℝ)) x => P (p.1,x))) (p₀,p₀.2) :=
    (show ContDiffAt ℝ 2 (P ∘ lift') (p₀,p₀.2) from hP.comp (p₀,p₀.2) hLift')
  have hD := hP'.fderiv (m := 1) contDiffAt_snd (by norm_num)
  exact hD.continuousAt

theorem moving_hessian_base {rho k : ℝ} (hrho : rho ∈ Ioo 0 1)
    (hk : 0 < k) (hScale : 2*anchorScaleCoefficient rho 1*k^5 = 3*leadingGap rho 1)
    (d : ℝ × ℝ) :
    movingHessian rho ((0,k),(k,k)) d d =
      10*anchorScaleCoefficient rho 1*d.1^2 + 2*radialCoefficient rho rho 1*d.2^2 := by
  let A := anchorScaleCoefficient rho 1
  let b := leadingGap rho 1
  let D := radialCoefficient rho rho 1
  let f := leadingProfile A b D k
  have hF : (fun x : ℝ × ℝ => movingJointProfile rho (0,k,x)) = f := by
    funext x
    rw [moving_joint_profile_zero hrho]
    unfold f leadingProfile A b D
    ring
  unfold movingHessian
  rw [hF]
  have hSmooth : ContDiffAt ℝ 2 f (k,k) := by
    unfold f leadingProfile
    fun_prop (disch := exact pow_ne_zero 3 hk.ne')
  have hD1 := hSmooth.fderiv_right (m := 1) (by norm_num)
  have hFD := (hD1.differentiableAt (by norm_num)).hasFDerivAt
  have hF1 := hFD.clm_apply (hasFDerivAt_const (𝕜 := ℝ) ((1,0) : ℝ × ℝ) (k,k))
  have hF2 := hFD.clm_apply (hasFDerivAt_const (𝕜 := ℝ) ((0,1) : ℝ × ℝ) (k,k))
  have hGrad := leading_gradient_derivative (D := D) (w := k) hk hScale
  have hGrad1 := hGrad.fst
  have hGrad2 := hGrad.snd
  have h1 := congrArg (fun f : (ℝ × ℝ) →L[ℝ] ℝ => f d) (hF1.unique hGrad1)
  have h2 := congrArg (fun f : (ℝ × ℝ) →L[ℝ] ℝ => f d) (hF2.unique hGrad2)
  simp [diagonalMap, D] at h1 h2
  nth_rw 2 [show d = d.1 • ((1,0) : ℝ × ℝ) + d.2 • ((0,1) : ℝ × ℝ) by
    apply Prod.ext <;> simp]
  rw [map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  rw [h1,h2]
  ring

theorem moving_hessian_eventually_positive {rho k : ℝ} (hrho : rho ∈ Ioo 0 1)
    (hk : 0 < k) (hScale : 2*anchorScaleCoefficient rho 1*k^5 = 3*leadingGap rho 1)
    (hA : 0 < anchorScaleCoefficient rho 1) (hD : 0 < radialCoefficient rho rho 1) :
    ∀ᶠ p in 𝓝 (((0,k),(k,k)) : (ℝ × ℝ) × (ℝ × ℝ)),
      ∀ d : ℝ × ℝ, d ≠ 0 → 0 < movingHessian rho p d d := by
  let m := min (10*anchorScaleCoefficient rho 1) (2*radialCoefficient rho rho 1)
  have hm : 0 < m := lt_min (by positivity) (by positivity)
  apply eventually_positive_bilinear hm (moving_hessian_continuous hrho hk.ne')
  intro d
  rw [moving_hessian_base hrho hk hScale, Prod.norm_def]
  rcases le_total ‖d.1‖ ‖d.2‖ with h | h
  · rw [max_eq_right h, Real.norm_eq_abs, sq_abs]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      (le_add_of_nonneg_left (by positivity))
  · rw [max_eq_left h, Real.norm_eq_abs, sq_abs]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))

private theorem stationary_isMinOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → ℝ} {C : Set E} {x : E}
    (hConv : ConvexOn ℝ C F) (hx : x ∈ C)
    (hDiff : DifferentiableAt ℝ F x) (hx' : fderiv ℝ F x = 0) : IsMinOn F C x := by
  intro y hy
  let p : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  have hp0 : p 0 = x := AffineMap.lineMap_apply_zero x y
  have hp1 : p 1 = y := AffineMap.lineMap_apply_one x y
  have hx0 : (0:ℝ) ∈ p ⁻¹' C := by simpa [hp0] using hx
  have hx1 : (1:ℝ) ∈ p ⁻¹' C := by simpa [hp1] using hy
  have hpD : HasDerivAt p (y-x) 0 := by
    have h := (((hasDerivAt_id (0:ℝ)).smul_const (y-x)).add_const x)
    have hEq : (p : ℝ → E) = fun t => t • (y-x) + x := by
      funext t
      exact AffineMap.lineMap_apply_module' x y t
    rw [hEq]
    simpa only [id_eq,one_smul] using h
  have hG : HasDerivAt (F ∘ p) 0 0 := by
    have hd := hDiff.hasFDerivAt
    rw [hx'] at hd
    have hD : HasFDerivAt F 0 (p 0) := hp0.symm ▸ hd
    simpa using hD.comp_hasDerivAt 0 hpD
  have hl := (hConv.comp_affineMap p).le_slope_of_hasDerivAt hx0 hx1 zero_lt_one hG
  simpa [slope_def_field, hp0, hp1] using hl

private theorem cap_contact_of_has_unique_stationary {F : (ℝ × ℝ) → ℝ} {C : Set (ℝ × ℝ)}
    {x s : ℝ × ℝ} (hOpen : IsOpen C) (hConv : StrictConvexOn ℝ C F)
    (hx : x ∈ C) (hxFeas : x.1 ≤ x.2) (hMin : IsMinOn F (C ∩ {v | v.1 ≤ v.2}) x)
    (hs : s ∈ C) (hDiff : DifferentiableAt ℝ F s) (hS : fderiv ℝ F s = 0)
    (hUnique : ∀ v ∈ C, fderiv ℝ F v = 0 → v = s) :
    x.1 < x.2 ↔ s.1 < s.2 := by
  constructor
  · intro hGap
    have hC : C ∈ 𝓝 x := hOpen.mem_nhds hx
    have hGapEvent : {v : ℝ × ℝ | v.1 < v.2} ∈ 𝓝 x :=
      (isOpen_lt continuous_fst continuous_snd).mem_nhds hGap
    have hFeasEvent : {v : ℝ × ℝ | v.1 ≤ v.2} ∈ 𝓝 x :=
      Filter.mem_of_superset hGapEvent fun v h => by
        change v.1 ≤ v.2
        exact le_of_lt h
    have hLocal := hMin.isLocalMin (inter_mem hC hFeasEvent)
    rwa [← hUnique x hx hLocal.fderiv_eq_zero]
  · intro hGap
    have hSet : Convex ℝ {v : ℝ × ℝ | v.1 ≤ v.2} := by
      intro a ha b hb u v hu hv hsum
      change a.1 ≤ a.2 at ha
      change b.1 ≤ b.2 at hb
      change u*a.1+v*b.1 ≤ u*a.2+v*b.2
      exact add_le_add (mul_le_mul_of_nonneg_left ha hu) (mul_le_mul_of_nonneg_left hb hv)
    have hStrict := hConv.subset (inter_subset_left : C ∩ {v : ℝ × ℝ | v.1 ≤ v.2} ⊆ C)
      (hConv.1.inter hSet)
    have hMinS : IsMinOn F (C ∩ {v | v.1 ≤ v.2}) s :=
      (stationary_isMinOn hConv.convexOn hs hDiff hS).of_subset inter_subset_left
    have he := hStrict.eq_of_isMinOn hMin hMinS ⟨hx,hxFeas⟩ ⟨hs,hGap.le⟩
    rwa [he]

private theorem compact_sublevel_reduction {X P : Type*} [TopologicalSpace X]
    {K : Set X} {s : Set P} {F : X → ℝ} {H : P → ℝ} {depth : P → X}
    (hK : IsCompact K) (hKNonempty : K.Nonempty) (hCont : ContinuousOn F K)
    (hBdd : BddBelow (H '' s)) {ε : ℝ} (hε : 0 < ε)
    (hRealize : ∀ x ∈ K, ∃ p ∈ s, depth p = x ∧ H p = F x)
    (hNear : ∀ p ∈ s, H p < sInf (H '' s) + ε → depth p ∈ K ∧ F (depth p) ≤ H p) :
    ∃ x ∈ K, IsMinOn F K x ∧ F x = sInf (H '' s) ∧
      (∀ p ∈ s, H p = sInf (H '' s) → depth p ∈ K ∧ F (depth p) = F x) := by
  obtain ⟨x,hx,hMin⟩ := hK.exists_isMinOn hKNonempty hCont
  obtain ⟨p,hp,_,hE⟩ := hRealize x hx
  have hLower : sInf (H '' s) ≤ F x := hE ▸ csInf_le hBdd ⟨p,hp,rfl⟩
  have hEq : F x = sInf (H '' s) := by
    refine le_antisymm ?_ hLower
    by_contra! hLt
    have hn : (H '' s).Nonempty := ⟨H p,p,hp,rfl⟩
    obtain ⟨v,⟨q,hq,rfl⟩,hSmall⟩ := exists_lt_of_csInf_lt hn
      (lt_min hLt (lt_add_of_pos_right _ hε))
    have h := hNear q hq (hSmall.trans_le (min_le_right _ _))
    exact (not_lt_of_ge ((hMin h.1).trans h.2)) (hSmall.trans_le (min_le_left _ _))
  refine ⟨x,hx,hMin,hEq,?_⟩
  intro q hq hQ
  obtain ⟨hDepth,hBound⟩ := hNear q hq (hQ ▸ lt_add_of_pos_right _ hε)
  exact ⟨hDepth,le_antisymm (hBound.trans_eq (hQ.trans hEq.symm)) (hMin hDepth)⟩

open AllPathWeakGap FiniteScaleWeakGapLocalization ProfileHalfGap




def capAt (rho : ℝ) (p : ℝ × ℝ) := rho / (1 - p.1 * p.2)

def scaledDepth (t : ℝ) (d : ℝ × ℝ) : ℝ × ℝ :=
  ((d.2 - d.1) / 2 / t, (1 - (d.1 + d.2) / 2) / t)

private theorem capAt_continuousAt (rho k : ℝ) : ContinuousAt (capAt rho) (0,k) := by
  unfold capAt
  fun_prop (disch := norm_num)

private theorem capAt_offset {rho t w : ℝ} (hρ : rho ≠ 0) (ht : t ≠ 0) : (1-rho/capAt rho (t,w))/t = w := by
  unfold capAt
  dsimp
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hρ]
  rw [sub_sub_cancel, mul_comm t w, mul_div_cancel_right₀ _ ht]

set_option maxHeartbeats 1000000 in
theorem moving_sublevels_localize_proportional {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) :
    let H (p : ℝ × ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (p.1^5) (capAt rho p)) x.1 x.2
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    ∀ ε > 0, ∃ α > 0, ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ),
      0 < p.1 → ∀ x ∈ cappedUnitDirections, H p x < Q p + α*p.1^2 →
        scaledDepth p.1 x.1 ∈ Metric.ball (k,k) ε := by
  intro H Q k ε hε
  obtain ⟨hρ,_⟩ := radial_threshold_data hRoot
  let A := (30*rho^2-33*rho+36)/(1-rho)
  let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
  let b := leadingGap rho 1
  let F := centeredProfile A b D
  let P (w : ℝ) := sInf (F w '' Ioi 0)
  have hAeq : anchorScaleCoefficient rho 1 = A := by simp [A,anchorScaleCoefficient]
  have hA : 0 < A := hAeq ▸ anchorScaleCoefficient_pos zero_lt_one (by simpa using hρ.2)
  have hb : 0 < b := leadingGap_pos zero_lt_one (by simpa using hρ.2)
  have hD : 0 < D := by
    exact div_pos (mul_pos hρ.1 (by nlinarith only [sq_nonneg (rho-53/72)]))
      (mul_pos (by norm_num) (pow_pos (sub_pos.mpr hρ.2) 2))
  obtain ⟨y,hy,C,hC,η,hη,hLoc⟩ := (finite_scale_weak_gap_localization hRoot).2
  obtain ⟨z,hz,_,_⟩ := centered_profile_optimizer hA hb hD
  have hK : (3*b/(2*A))^((5 : ℝ)⁻¹) = k := by simp only [k,b,hAeq]
  have hyz (w : ℝ) : y w = z w := by
    have h := (hz w).2.2.2.1 _ (hy w).1
    change A*(y w-z w)^2 ≤ F w (y w)-F w (z w) at h
    have hyMin : F w (y w) = P w := (hy w).2.2
    have hzMin : F w (z w) = P w := (hz w).2.2.1
    rw [hyMin,hzMin,sub_self] at h
    by_contra hn
    exact (not_lt_of_ge h) (mul_pos hA (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)))
  have hyBounds (w : ℝ) : min w k ≤ y w ∧ y w ≤ k := by
    rw [hyz]
    have hu := (hz w).1.2
    have hCases := (hz w).2.2.2.2.2
    rw [hK] at hu hCases
    refine ⟨?_, hu⟩
    rcases le_or_gt k w with hw | hw
    · exact (min_le_right w k).trans_eq ((hCases.1 hw).symm)
    · exact (min_le_left w k).trans ((le_max_right 0 w).trans (hCases.2 hw).1.le)
  have hyT : Tendsto y (𝓝 k) (𝓝 k) := by
    have hLower : ContinuousAt (fun w : ℝ => min w k) k := continuousAt_id.min continuousAt_const
    have hLower' : Tendsto (fun w : ℝ => min w k) (𝓝 k) (𝓝 k) := by
      simpa only [min_self] using hLower.tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hLower' tendsto_const_nhds
      (fun w => (hyBounds w).1) (fun w => (hyBounds w).2)
  have hYP : 0 < y k := (hy k).1
  have hEqY : y k = k := le_antisymm (hyBounds k).2 (by simpa using (hyBounds k).1)
  have hk : 0 < k := hEqY ▸ hYP
  have hP₀ : 0 < P k := (hy k).2.1
  have hF : ContinuousAt (fun p : ℝ × ℝ => F p.1 p.2) (k,k) := by
    unfold F centeredProfile
    fun_prop (disch := exact pow_ne_zero _ hk.ne')
  have hP : Tendsto P (𝓝 k) (𝓝 (P k)) := by
    have hEq : F k (y k) = P k := (hy k).2.2
    rw [hEqY] at hEq
    rw [← hEq]
    exact (hF.tendsto.comp (tendsto_id.prodMk_nhds hyT)).congr (fun w => (hy w).2.2)
  let o : (ℝ × ℝ) × ℝ := ((0,k),0)
  let L : Filter ((ℝ × ℝ) × ℝ) := 𝓝 o
  have htT : Tendsto (fun v : (ℝ × ℝ) × ℝ => v.1.1) L (𝓝 (0 : ℝ)) := by
    exact (continuous_fst.comp continuous_fst).continuousAt.tendsto
  have hwT : Tendsto (fun v : (ℝ × ℝ) × ℝ => v.1.2) L (𝓝 k) := by
    exact (continuous_snd.comp continuous_fst).continuousAt.tendsto
  have hc : ContinuousAt (fun v : (ℝ × ℝ) × ℝ => capAt rho v.1) o := by
    unfold capAt
    fun_prop (disch := norm_num [o])
  have hcT : Tendsto (fun v : (ℝ × ℝ) × ℝ => capAt rho v.1) L (𝓝 rho) := by
    simpa [o,capAt] using hc.tendsto
  have hαT : Tendsto (fun v : (ℝ × ℝ) × ℝ => v.2) L (𝓝 (0 : ℝ)) :=
    continuous_snd.continuousAt.tendsto
  let δ (v : (ℝ × ℝ) × ℝ) := |capAt rho v.1 - rho| + v.1.1 + v.2/P v.1.2
  have hδ : Tendsto δ L (𝓝 0) := by
    simpa [δ] using ((hcT.sub_const rho).abs.add htT).add (hαT.div (hP.comp hwT) hP₀.ne')
  have hyT' := hyT.comp hwT
  have hMaxT : Tendsto (fun v : (ℝ × ℝ) × ℝ => max v.1.2 (y v.1.2)) L (𝓝 k) := by
    simpa only [max_self, Function.comp_apply] using hwT.max hyT'
  have hErr : Tendsto (fun v : (ℝ × ℝ) × ℝ => y v.1.2 * (C * Real.sqrt (δ v))) L (𝓝 0) := by
    simpa using hyT'.mul ((hδ.sqrt).const_mul C)
  have hWindow : ∀ᶠ v : (ℝ × ℝ) × ℝ in L, capAt rho v.1 ∈ Ioo 0 1 ∧ δ v < η ∧
      y v.1.2*(C*Real.sqrt (δ v)) < ε/2 ∧ y v.1.2 ∈ Metric.ball k (ε/2) ∧
      max v.1.2 (y v.1.2) ∈ Metric.ball k (ε/2) := by
    filter_upwards [hcT.eventually (Ioo_mem_nhds hρ.1 hρ.2),hδ.eventually (Iio_mem_nhds hη),
      hErr.eventually (Iio_mem_nhds (show 0 < ε/2 by positivity)),
      hyT'.eventually (Metric.ball_mem_nhds k (show 0 < ε/2 by positivity)),
      hMaxT.eventually (Metric.ball_mem_nhds k (show 0 < ε/2 by positivity))] with
        v hc hSmall hErrP hyP hMaxP
    exact ⟨hc,hSmall,hErrP,hyP,hMaxP⟩
  obtain ⟨R,hR,hBox⟩ := Metric.eventually_nhds_iff_ball.mp hWindow
  let α := R/2
  have hα : 0 < α := half_pos hR
  refine ⟨α,hα,?_⟩
  filter_upwards [Metric.ball_mem_nhds ((0,k) : ℝ × ℝ) hR] with p hp
  have hV : (p,α) ∈ Metric.ball o R := by
    rw [Metric.mem_ball,Prod.dist_eq]
    refine max_lt (Metric.mem_ball.mp hp) ?_
    change dist α (0 : ℝ) < R
    rw [Real.dist_eq,sub_zero,abs_of_pos hα]
    exact half_lt_self hR
  obtain ⟨hc,hSmall,hErrP,hyP,hMaxP⟩ := hBox (p,α) hV
  intro ht x hx hxNear
  let t := p.1
  let w := p.2
  let c := capAt rho p
  have hW : (1-rho/capAt rho p)/p.1 = p.2 := by
    obtain ⟨a,b⟩ := p
    exact capAt_offset hρ.1.ne' ht.ne'
  let e := (H p x-Q p)/(t^2*P w)
  have hPpos : 0 < P w := (hy w).2.1
  have hE : e ≤ α/P w := by
    have ht0 : t ≠ 0 := ht.ne'
    have hEq : α/P w = (α*t^2)/(t^2*P w) := by field_simp [ht0,hPpos.ne']
    rw [hEq]
    exact div_le_div_of_nonneg_right (by linarith only [hxNear]) (by positivity)
  let ηx := |c-rho|+t+e
  have hLe : ηx ≤ δ (p,α) := add_le_add_right hE _
  have hM := hLoc hc ht (show (0:ℝ) ∈ Icc 0 1 by norm_num) x hx
  dsimp only at hM
  simp only [hW, mul_zero, sub_zero, mul_one] at hM
  have hSmall' : ηx < η := hLe.trans_lt hSmall
  let g := (x.1.2-x.1.1)/2
  let m := (x.1.1+x.1.2)/2
  have hyPos := (hy w).1
  have hProd := mul_pos ht hyPos
  have hEst : |g/(t*y w)-1|+|m-(1-t*max w (y w))|/(t*y w) ≤ C*Real.sqrt (δ (p,α)) :=
    (hM hSmall').1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hLe) hC)
  have hrEq : (g/t-y w)/(y w) = g/(t*y w)-1 := by
    field_simp [ht.ne',hyPos.ne']
  have htPos : 0 < t := ht
  have ht₀ : t ≠ 0 := htPos.ne'
  have hqEq : (1-m)/t-max w (y w) = -(m-(1-t*max w (y w)))/t := by
    field_simp [ht₀]
    ring
  have hr : |g/t-y w| ≤ y w*(C*Real.sqrt (δ (p,α))) := by
    have hh := (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hProd.le)).trans hEst
    rw [← hrEq,abs_div,abs_of_pos hyPos] at hh
    simpa only [mul_comm (C*Real.sqrt (δ (p,α))) (y w)] using (div_le_iff₀ hyPos).mp hh
  have hq : |(1-m)/t-max w (y w)| ≤ y w*(C*Real.sqrt (δ (p,α))) := by
    rw [hqEq,abs_div,abs_neg,abs_of_pos htPos]
    have h := (le_add_of_nonneg_left (abs_nonneg _)).trans hEst
    rw [← div_div] at h
    simpa only [mul_comm (C*Real.sqrt (δ (p,α))) (y w)] using (div_le_iff₀ hyPos).mp h
  have hrNear : |g/t-k| < ε := by
    have h := abs_sub_le (g/t) (y w) k
    have h' : |y w-k| < ε/2 := by simpa [Metric.mem_ball,Real.dist_eq,w] using hyP
    linarith only [h,hr,h',hErrP]
  have hqNear : |(1-m)/t-k| < ε := by
    have h := abs_sub_le ((1-m)/t) (max w (y w)) k
    have h' : |max w (y w)-k| < ε/2 := by simpa [Metric.mem_ball,Real.dist_eq,w] using hMaxP
    linarith only [h,hq,h',hErrP]
  simpa only [scaledDepth, Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq] using
    And.intro hrNear hqNear

set_option maxHeartbeats 600000 in
theorem moving_sublevels_localize {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) :
    let H (p : ℝ × ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (p.1^5) (capAt rho p)) x.1 x.2
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    ∀ ε > 0, ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ),
      0 < p.1 → ∀ x ∈ cappedUnitDirections, H p x < Q p + p.1^5 →
        scaledDepth p.1 x.1 ∈ Metric.ball (k,k) ε := by
  intro H Q k ε hε
  obtain ⟨α,hα,hLoc⟩ := moving_sublevels_localize_proportional hRoot ε hε
  have hCube : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,k), p.1^3 < α := by
    have hT : Tendsto (fun p : ℝ × ℝ => p.1^3) (𝓝 (0,k)) (𝓝 (0 : ℝ)) := by
      have hF : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (𝓝 (0,k)) (𝓝 (0 : ℝ)) :=
        continuous_fst.continuousAt.tendsto
      simpa only [zero_pow (by decide : 3 ≠ 0)] using hF.pow 3
    exact hT.eventually (Iio_mem_nhds hα)
  filter_upwards [hLoc,hCube] with p hLocP hCubeP
  intro ht x hx hNear
  apply hLocP ht x hx
  have hScale := mul_lt_mul_of_pos_right hCubeP (pow_pos ht 2)
  have hFive : p.1^5 = p.1^3*p.1^2 := by ring
  change H p x < Q p + α*p.1^2
  rw [← hFive] at hScale
  exact hNear.trans (add_lt_add_right hScale (Q p))

open MovingCapWeakGap

theorem scaledDepth_inverse {t : ℝ} (ht : t ≠ 0) (d : ℝ × ℝ) :
    depths (t,scaledDepth t d) = d := by
  apply Prod.ext <;> dsimp [depths,scaledDepth] <;> field_simp [ht] <;> ring

theorem scaledDepth_feasible {t : ℝ} (ht : 0 < t) {d : ℝ × ℝ}
    (hd : d ∈ depthTriangle 1) : (scaledDepth t d).1 ≤ (scaledDepth t d).2 := by
  apply div_le_div_of_nonneg_right _ ht.le
  linarith only [hd.2.2]

theorem depthTriangle_of_scaled {t : ℝ} {x : ℝ × ℝ} (ht : 0 < t)
    (hr : 0 < x.1) (hq : x.1 ≤ x.2) (hx : t*(x.1+x.2) < 1) :
    depths (t,x) ∈ depthTriangle 1 := by
  have hGap := mul_pos ht hr
  have hFeas := mul_le_mul_of_nonneg_left hq ht.le
  refine ⟨?_, ?_, ?_⟩ <;> dsimp [depths] <;>
    linarith only [hGap,hFeas,mul_add t x.1 x.2 ▸ hx]

theorem depthGradient_eq_zero_iff {F : (ℝ × ℝ) → ℝ} {x : ℝ × ℝ} :
    depthGradient F x = 0 ↔ fderiv ℝ F x = 0 := by
  constructor
  · intro h
    have h1 : fderiv ℝ F x (1,0) = 0 := congrArg Prod.fst h
    have h2 : fderiv ℝ F x (0,1) = 0 := congrArg Prod.snd h
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ F x v = 0
    have hv : v = v.1 • ((1,0) : ℝ × ℝ) + v.2 • ((0,1) : ℝ × ℝ) := by
      ext <;> simp
    rw [hv, map_add, map_smul, map_smul, h1,h2]
    simp
  · intro h
    simp [depthGradient,h]

theorem capAt_admissible {rho k : ℝ} (hρ : rho ∈ Ioo 0 1) :
    ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), capAt rho p ∈ Ioo 0 1 ∧ 0 < 1-p.1*p.2 := by
  have hC : Tendsto (capAt rho) (𝓝 (0,k)) (𝓝 rho) := by
    simpa [capAt] using (capAt_continuousAt rho k).tendsto
  have hD : Tendsto (fun p : ℝ × ℝ => 1-p.1*p.2) (𝓝 (0,k)) (𝓝 1) := by
    have h : ContinuousAt (fun p : ℝ × ℝ => 1-p.1*p.2) (0,k) := by fun_prop
    simpa using h.tendsto
  exact (hC.eventually (Ioo_mem_nhds hρ.1 hρ.2)).and (hD.eventually (Ioi_mem_nhds zero_lt_one))

theorem hessian_bddBelow {rho c t : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hc : c ∈ Ioo 0 1) (ht : 0 < t) :
    BddBelow ((fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      lineHessian (normalizeCost 1 0 (t^5) c) p.1 p.2) '' cappedUnitDirections) := by
  refine ⟨capBaseline rho c, ?_⟩
  rintro _ ⟨p,hp,rfl⟩
  have ha := (pure_anchor_glb_image hc hRoot).1 ⟨p,hp,rfl⟩
  have hc' : c ∈ Ioc 0 1 := ⟨hc.1,hc.2.le⟩
  have ho := fixedCap_outer_hessian_nonneg (γ := 1) zero_le_one hc' hp
  change capBaseline rho c ≤ lineHessian (normalizeCost 1 (0 : ℝ) (t^5) c) p.1 p.2
  rw [hessian_add_weights hc' hp]
  simp only [zero_mul, add_zero]
  exact ha.trans (le_add_of_nonneg_right (mul_nonneg (pow_nonneg ht.le _) ho))

set_option maxHeartbeats 900000 in
/-- Exact upper-depth contact and joint attainment near the critical cap offset. -/
theorem moving_contact_curve {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hkPos : 0 < k) (hA : 0 < anchorScaleCoefficient rho 1)
    (hScale : 2 * anchorScaleCoefficient rho 1 * k^5 = 3 * leadingGap rho 1)
    (hkDef : k = (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹))
    {s : ℝ × ℝ → ℝ × ℝ} (hs₀ : s (0,k) = (k,k)) (hs : ContDiffAt ℝ 2 s (0,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,s p) = 0)
    (hUnique : ∀ᶠ v in 𝓝 ((0,k),(k,k)), movingGradient rho v = 0 ↔ s v.1 = v.2)
    (hZero : ∀ᶠ w in 𝓝 k, s (0,w) = (k,w)) :
    let H (p : ℝ × ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (p.1^5) (capAt rho p)) x.1 x.2
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ W : ℝ → ℝ, W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧
      (∀ᶠ t in 𝓝 0, (s (t,W t)).2 = (s (t,W t)).1) ∧
      ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
        ∃ x d : ℝ × ℝ, (x,d) ∈ cappedUnitDirections ∧ H p (x,d) = Q p ∧
          (x.2 = 1 ↔ p.2 ≤ W p.1) ∧
          ∀ y ∈ cappedUnitDirections, H p y = Q p ↔ y.1 = x ∧ (y.2 = d ∨ y.2 = -d) := by
  intro H Q
  obtain ⟨hρ,hD⟩ := radial_threshold_data hRoot
  have hLocal :
    ∃ W : ℝ → ℝ, W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧
      (∀ᶠ t in 𝓝 0, (s (t,W t)).2 = (s (t,W t)).1) ∧
      (∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), (s p).1 < (s p).2 ↔ W p.1 < p.2) := by
    let g (p : ℝ × ℝ) := (s p).2-(s p).1
    let j (w : ℝ) : ℝ × ℝ := (0,w)
    let i := ContinuousLinearMap.inr ℝ ℝ ℝ
    have hg : ContDiffAt ℝ 2 g (0,k) := hs.snd.sub hs.fst
    have hj : HasFDerivAt j i k := by
      exact (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) k).prodMk (hasFDerivAt_id k)
    have hForm : g ∘ j =ᶠ[𝓝 k] fun w => w-k :=
      hZero.mono (fun w h => by simp [g,j,h])
    have hg0 : g (0,k) = 0 := by
      simpa [j] using hForm.eq_of_nhds
    have hLin : HasFDerivAt (fun w : ℝ => w-k) (ContinuousLinearMap.id ℝ ℝ) k := by
      simpa using (hasFDerivAt_id (𝕜 := ℝ) k).sub_const k
    have hDeriv : fderiv ℝ g (0,k) ∘L i = ContinuousLinearMap.id ℝ ℝ :=
      ((hg.differentiableAt (by norm_num)).hasFDerivAt.comp k hj).unique
        (hLin.congr_of_eventuallyEq hForm)
    have hInv : (fderiv ℝ g (0,k) ∘L i).IsInvertible := by
      rw [hDeriv]
      exact ⟨ContinuousLinearEquiv.refl ℝ ℝ,rfl⟩
    let W := hg.implicitFunction (by norm_num) hInv
    have hE := hg.eventually_apply_implicitFunction (by norm_num) hInv
    have hW₀ : W 0 = k := hg.implicitFunction_apply_self (by norm_num) hInv
    have hW : ContDiffAt ℝ 2 W 0 := hg.contDiffAt_implicitFunction (by norm_num) hInv
    refine ⟨W,hW₀,hW,hE.mono (fun _ h => sub_eq_zero.mp (h.trans hg0)),?_⟩
    let derivative (p : ℝ × ℝ) : ℝ := fderiv ℝ g p (0,1)
    have hD₀ : derivative (0,k) = 1 := by
      have hh := congrArg (fun f : ℝ →L[ℝ] ℝ => f 1) hDeriv
      exact hh
    have hDerivPos : ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < derivative p := by
      have hCont : ContinuousAt derivative (0,k) :=
        (hg.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
      exact hCont.eventually (Ioi_mem_nhds (hD₀.symm ▸ zero_lt_one))
    obtain ⟨ε,hε,hBox⟩ := Metric.eventually_nhds_iff_ball.mp
      (hDerivPos.and ((hg.eventually (by norm_num)).mono
        (fun _ h => h.differentiableAt (by norm_num))))
    have hWt : Tendsto W (𝓝 0) (𝓝 k) := hW₀ ▸ hW.continuousAt.tendsto
    have hWnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,k), W p.1 ∈ Metric.ball k ε :=
      (hWt.comp continuous_fst.continuousAt.tendsto).eventually (Metric.ball_mem_nhds k hε)
    have hAt : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,k), g (p.1,W p.1) = 0 :=
      (continuous_fst.continuousAt.tendsto (x := (0,k))).eventually
        (hE.mono fun _ h => h.trans hg0)
    filter_upwards [Metric.ball_mem_nhds ((0,k) : ℝ × ℝ) hε,hWnear,hAt] with p hp hwp ht
    have hp' : p.2 ∈ Metric.ball k ε := (Metric.mem_ball.mp hp).trans_le' (by
      rw [Prod.dist_eq]
      exact le_max_right _ _)
    let f (w : ℝ) := g (p.1,w)
    have hf (w : ℝ) (hw : w ∈ Metric.ball k ε) : HasDerivAt f (derivative (p.1,w)) w ∧
        0 < derivative (p.1,w) := by
      have hh : (p.1,w) ∈ Metric.ball ((0,k) : ℝ × ℝ) ε := by
        have hpFirst : dist p.1 0 < ε := (le_max_left (dist p.1 0) (dist p.2 k)).trans_lt
          (by simpa only [Metric.mem_ball, Prod.dist_eq] using hp)
        simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using And.intro hpFirst (Metric.mem_ball.mp hw)
      have hLine : HasDerivAt (fun w : ℝ => (p.1,w)) (0,1) w :=
        (hasDerivAt_const w p.1).prodMk (hasDerivAt_id w)
      exact ⟨(hBox (p.1,w) hh).2.hasFDerivAt.comp_hasDerivAt_of_eq w hLine rfl,
        (hBox (p.1,w) hh).1⟩
    have hMono : StrictMonoOn f (Metric.ball k ε) := by
      apply strictMonoOn_of_deriv_pos (convex_ball k ε)
      · exact fun w hw => (hf w hw).1.continuousAt.continuousWithinAt
      · intro w hw
        have hv := interior_subset hw
        rw [(hf w hv).1.deriv]
        exact (hf w hv).2
    have hlt := hMono.lt_iff_lt hwp hp'
    change f (W p.1) < f p.2 ↔ W p.1 < p.2 at hlt
    change f (W p.1) = 0 at ht
    rw [ht] at hlt
    have hh : 0 < (s p).2-(s p).1 ↔ W p.1 < p.2 := by
      simpa [f,g] using hlt
    exact sub_pos.symm.trans hh
  obtain ⟨W,hW₀,hW,hContactZero,hSign⟩ := hLocal
  let F (p x : ℝ × ℝ) := movingJointProfile rho (p.1,p.2,x)
  let S (p x : ℝ × ℝ) := jointSeparation (capAt rho p) (p.1,x)
  let u : (ℝ × ℝ) × (ℝ × ℝ) := ((0,k),(k,k))
  let lift (v : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ × ℝ × ℝ := (v.1.1,v.1.2,v.2)
  have hLift : ContDiffAt ℝ 3 lift u := by unfold lift; fun_prop
  obtain ⟨hBaseSmooth,hBaseSep,hBasePos,_⟩ :=
    moving_joint_profile_extension (w := k) (q := k) hρ hkPos.ne'
  have hSmooth₀ : ContDiffAt ℝ 3 (fun v : (ℝ × ℝ) × (ℝ × ℝ) => F v.1 v.2) u :=
    (show ContDiffAt ℝ 3 (movingJointProfile rho ∘ lift) u from hBaseSmooth.comp u hLift)
  have hSep₀ : ContinuousAt (fun v : (ℝ × ℝ) × (ℝ × ℝ) => S v.1 v.2) u :=
    (show ContinuousAt ((fun p : ℝ × ℝ × ℝ × ℝ => jointSeparation (movingCap rho p)
      (p.1,p.2.2)) ∘ lift) u from hBaseSep.continuousAt.comp_of_eq hLift.continuousAt rfl)
  have hSepPos : 0 < S u.1 u.2 := hBasePos
  have hR : ∀ᶠ v : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 u, 0 < v.2.1 ∧ v.1.1*(v.2.1+v.2.2)<1 := by
    have hc : ContinuousAt (fun v : (ℝ × ℝ) × (ℝ × ℝ) => v.1.1*(v.2.1+v.2.2)) u := by fun_prop
    exact ((continuous_fst.comp continuous_snd).continuousAt.eventually (Ioi_mem_nhds hkPos)).and
      (hc.eventually (Iio_mem_nhds (show u.1.1*(u.2.1+u.2.2)<1 by simp [u])))
  have hHess := moving_hessian_eventually_positive hρ hkPos hScale hA hD
  obtain ⟨ε,hε,hBox⟩ := Metric.eventually_nhds_iff_ball.mp
    (hR.and ((hSmooth₀.eventually (by norm_num)).and
      ((hSep₀.eventually (Ioi_mem_nhds hSepPos)).and (hHess.and hUnique))))
  let C := Metric.ball ((k,k) : ℝ × ℝ) ε
  let B := {x : ℝ × ℝ | x.1 ≤ x.2}
  let K := Metric.closedBall ((k,k) : ℝ × ℝ) (ε/2) ∩ B
  have hε₂ : 0 < ε/2 := by positivity
  have hKopen : K ⊆ C ∩ B := by
    intro x hx
    exact ⟨Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx.1).trans_lt (by linarith)),hx.2⟩
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_fst continuous_snd)
  have hNE : K.Nonempty := ⟨(k,k),Metric.mem_closedBall_self hε₂.le,(show k ≤ k from le_rfl)⟩
  have hB : Convex ℝ B := by
    intro a ha b hb a₁ a₂ h₁ h₂ _
    exact add_le_add (mul_le_mul_of_nonneg_left ha h₁) (mul_le_mul_of_nonneg_left hb h₂)
  have hsT : Tendsto s (𝓝 (0,k)) (𝓝 (k,k)) := hs₀ ▸ hs.continuousAt.tendsto
  have hSub := moving_sublevels_localize hRoot (ε/2) hε₂
  rw [← hkDef] at hSub
  refine ⟨W,hW₀,hW,hContactZero,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0,k) hε,capAt_admissible (k := k) hρ,
    hsT.eventually (Metric.ball_mem_nhds (k,k) hε),hStat,hSign,hSub] with
    p hp hCap hsIn hsStat hSgn hpSub
  intro ht
  let c := capAt rho p
  let t := p.1
  let w := p.2
  have ht₀ : t ≠ 0 := ht.ne'
  let b := diagonalCurvature c (1-t*w)
  let V (x : ℝ × ℝ) := b+t^2*F p x
  have hProd : c*(1-t*w) = rho := div_mul_cancel₀ _ hCap.2.ne'
  have hProperties (x : ℝ × ℝ) (hx : x ∈ C) :
      (0 < x.1 ∧ t*(x.1+x.2)<1) ∧
        ContDiffAt ℝ 2 (F p) x ∧ 0 < S p x ∧
        (∀ d : ℝ × ℝ, d ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (F p)) x d d) ∧
        (movingGradient rho (p,x) = 0 ↔ s p = x) := by
    have he := hBox (p,x) (by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hp) (Metric.mem_ball.mp hx))
    refine ⟨he.1,?_,he.2.2.1,he.2.2.2.1,he.2.2.2.2⟩
    exact (he.2.1.comp x (by fun_prop : ContDiffAt ℝ 3 (fun y => (p,y)) x)).of_le (by norm_num)
  have hStrict : StrictConvexOn ℝ C (F p) :=
    strictConvexOn_of_pos_second (convex_ball _ _) (fun x hx => (hProperties x hx).2.1)
      (fun x hx => (hProperties x hx).2.2.2.1)
  have hStrictB := hStrict.subset (inter_subset_left : C ∩ B ⊆ C) (hStrict.1.inter hB)
  have hExact (x : ℝ × ℝ) (hx : x ∈ C ∩ B) :
      let d := movingJointDirection rho c w (t,x)
      (depths (t,x),d) ∈ cappedUnitDirections ∧ H p (depths (t,x),d) = V x ∧
      ∀ e : ℝ × ℝ, euclideanSquare e = 1 →
        V x ≤ H p (depths (t,x),e) ∧
          (H p (depths (t,x),e) = V x ↔ e = d ∨ e = -d) := by
    obtain ⟨hR,hF,hS,_,_⟩ := hProperties x hx.1
    have hDepth := depthTriangle_of_scaled ht hR.1 hx.2 hR.2
    obtain ⟨hUnit,hValue,hDir⟩ := reduced_moving_exact hCap.1 ht hCap.2 hρ.2 hProd hRoot
      hR.1 hDepth hS
    exact ⟨⟨hDepth,hUnit⟩,hValue,hDir⟩
  have hBdd : BddBelow (H p '' cappedUnitDirections) := hessian_bddBelow hRoot hCap.1 ht
  obtain ⟨x,hxK,hMinK,hValue,hAll⟩ := compact_sublevel_reduction (F := V)
    (depth := fun a => scaledDepth t a.1) hK hNE
    (fun x hx => (continuousAt_const.add (continuousAt_const.mul
      (hProperties x (hKopen hx).1).2.1.continuousAt)).continuousWithinAt)
    hBdd (pow_pos ht 5) (by
      intro x hx
      obtain ⟨hUnit,hEq,_⟩ := hExact x (hKopen hx)
      refine ⟨_,hUnit,?_,hEq⟩
      apply Prod.ext <;> dsimp [scaledDepth,depths] <;> field_simp [ht₀] <;> ring)
    (by
      intro a ha hSmall
      let z := scaledDepth t a.1
      have hClose : z ∈ Metric.closedBall (k,k) (ε/2) :=
        Metric.ball_subset_closedBall (hpSub ht a ha hSmall)
      have hzK : z ∈ K := ⟨hClose,scaledDepth_feasible ht ha.1⟩
      refine ⟨hzK,?_⟩
      have he := ((hExact z (hKopen hzK)).2.2 a.2 ha.2).1
      rwa [scaledDepth_inverse ht.ne'] at he)
  have hxB := hKopen hxK
  have hMinB : IsMinOn (F p) (C ∩ B) x := by
    intro y hy
    obtain ⟨hyMem,hyValue,_⟩ := hExact y hy
    have hLe := csInf_le hBdd ⟨_,hyMem,rfl⟩
    rw [← hValue,hyValue] at hLe
    exact le_of_mul_le_mul_left (le_of_add_le_add_left hLe) (pow_pos ht 2)
  have hStationary : fderiv ℝ (F p) (s p) = 0 := depthGradient_eq_zero_iff.mp hsStat
  have hContact := cap_contact_of_has_unique_stationary Metric.isOpen_ball hStrict
    hxB.1 hxB.2 hMinB hsIn ((hProperties _ hsIn).2.1.differentiableAt (by norm_num)) hStationary
    (fun y hy hDer => ((hProperties y hy).2.2.2.2.mp (depthGradient_eq_zero_iff.mpr hDer)).symm)
  have hActive : (depths (t,x)).2 = 1 ↔ w ≤ W t := by
    have hEq : (depths (t,x)).2 = 1 ↔ x.1 = x.2 := by
      change 1-t*x.2+t*x.1 = 1 ↔ x.1=x.2
      constructor
      · intro he
        exact mul_left_cancel₀ ht.ne' (by linarith only [he])
      · intro he
        rw [he]
        ring
    have hLeEq : x.1 = x.2 ↔ ¬ x.1 < x.2 :=
      ⟨fun h => h ▸ lt_irrefl _, fun h => le_antisymm hxB.2 (le_of_not_gt h)⟩
    exact hEq.trans (hLeEq.trans ((not_congr (hContact.trans hSgn)).trans not_lt))
  obtain ⟨hStar,hStarValue,hDirection⟩ := hExact x hxB
  refine ⟨_,_,hStar,hStarValue.trans hValue,hActive,?_⟩
  intro a ha
  constructor
  · intro hEq
    obtain ⟨haK,haV⟩ := hAll a ha hEq
    have hVal : F p (scaledDepth t a.1) = F p x :=
      mul_left_cancel₀ (pow_ne_zero 2 ht.ne') (add_left_cancel haV)
    have haB := hKopen haK
    have haMin : IsMinOn (F p) (C ∩ B) (scaledDepth t a.1) := by
      intro y hy
      change F p (scaledDepth t a.1) ≤ F p y
      rw [hVal]
      exact hMinB hy
    have he : scaledDepth t a.1 = x := hStrictB.eq_of_isMinOn haMin hMinB haB hxB
    have hDepth : a.1 = depths (t,x) := by rw [← he,scaledDepth_inverse ht.ne']
    have hDir := (hDirection a.2 ha.2).2
    change lineHessian (normalizeCost 1 0 (t^5) c) a.1 a.2 = Q p at hEq
    rw [hDepth] at hEq
    exact ⟨hDepth,hDir.mp (hEq.trans hValue.symm)⟩
  · rintro ⟨hDepth,hDir⟩
    change lineHessian (normalizeCost 1 0 (t^5) c) a.1 a.2 = Q p
    rw [hDepth]
    exact ((hDirection _ ha.2).2.mpr hDir).trans hValue

theorem moving_cap_contact_curve :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (c, w, x, d) := input
      lineHessian (normalizeCost 1 0 w c) x d
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H (p : ℝ × ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (rho/(1-p.1*p.2),p.1^5,x.1,x.2)
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ W : ℝ → ℝ, W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧
      ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
        ∃ x d : ℝ × ℝ, (x,d) ∈ cappedUnitDirections ∧ H p (x,d) = Q p ∧
          (x.2 = 1 ↔ p.2 ≤ W p.1) ∧
          ∀ y ∈ cappedUnitDirections, H p y = Q p ↔ y.1 = x ∧ (y.2 = d ∨ y.2 = -d) := by
  intro readH rho hRoot k H Q
  obtain ⟨_,hA,_,_,hk,hScale,_,_,s,hs₀,hs,hStat,hUnique,hZero⟩ :=
    moving_stationary_branch hRoot (k := k) rfl
  obtain ⟨W,hW₀,hW,_,hOpt⟩ :=
    moving_contact_curve hRoot hk hA hScale rfl hs₀ hs hStat hUnique hZero
  exact ⟨W,hW₀,hW,hOpt⟩

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCurve
