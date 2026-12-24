/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactValueLoss
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactValueLoss
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Taylor]
   utility: none
   digest: Uniform minimum Hessian value loss and its critical-window limit at moving-cap contact. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactDeficit
import Mathlib.Analysis.Calculus.Taylor

/-! The minimum Hessian value lost to the upper-depth constraint. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactValueLoss

open Filter Set Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapWeakGap FixedCapAnchorRadial SignedDirectionGain WeightedCappedLimit QuarticDepthInfima
open JointDirectionReduction MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactSlope MovingCapWeakGap.ContactDeficit

noncomputable section

private theorem hessian_relative {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : X} {H : X → E →L[ℝ] E →L[ℝ] ℝ} (hH : ContinuousAt H x₀)
    {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) (hLower : ∀ d, m * ‖d‖^2 ≤ H x₀ d d) :
    ∀ᶠ x in 𝓝 x₀, ∀ d,
      (1-ε)*H x₀ d d ≤ H x d d ∧ H x d d ≤ (1+ε)*H x₀ d d := by
  filter_upwards [hH.eventually (Metric.ball_mem_nhds (H x₀) (mul_pos hε hm))] with x hx d
  have hOp : ‖H x - H x₀‖ ≤ ε * m :=
    (calc
      ‖H x - H x₀‖ = dist (H x) (H x₀) := (dist_eq_norm (H x) (H x₀)).symm
      _ < ε*m := Metric.mem_ball.mp hx).le
  have hBound : ‖(H x-H x₀) d d‖ ≤ ‖H x-H x₀‖ * ‖d‖^2 :=
    calc
      ‖(H x-H x₀) d d‖ ≤ ‖(H x-H x₀) d‖*‖d‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖H x-H x₀‖*‖d‖)*‖d‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖H x-H x₀‖*‖d‖^2 := by ring
  have hErr : |H x d d-H x₀ d d| ≤ ε * H x₀ d d := by
    calc
      _ ≤ ‖H x-H x₀‖ * ‖d‖^2 := by
        simpa only [sub_apply,Real.norm_eq_abs] using hBound
      _ ≤ (ε*m)*‖d‖^2 := mul_le_mul_of_nonneg_right hOp (sq_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hLower d) hε.le
  obtain ⟨hL,hR⟩ := abs_le.mp hErr
  constructor <;> nlinarith only [hL,hR]

private theorem segment_taylor_remainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x d : E} {lower upper : ℝ}
    (hSmooth : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x+t • d))
    (hBounds : ∀ t ∈ Ioo (0 : ℝ) 1,
      lower ≤ fderiv ℝ (fderiv ℝ f) (x+t • d) d d ∧
        fderiv ℝ (fderiv ℝ f) (x+t • d) d d ≤ upper) :
    lower/2 ≤ f (x+d)-f x - fderiv ℝ f x d ∧
      f (x+d)-f x - fderiv ℝ f x d ≤ upper/2 := by
  let p (t : ℝ) := x+t • d
  let g : ℝ → ℝ := f ∘ p
  have hpDiff (t : ℝ) : ContDiffAt ℝ 2 p t := by unfold p; fun_prop
  have hg : ContDiffOn ℝ 2 g (Icc 0 1) := fun t ht =>
    ((hSmooth t ht).comp t (hpDiff t)).contDiffWithinAt
  have hpLine (t : ℝ) : HasDerivAt p d t := by
    unfold p
    simpa using (((hasDerivAt_id t).smul_const d).const_add x)
  have hZero : HasDerivAt g (fderiv ℝ f x d) 0 := by
    have hd := ((hSmooth 0 ⟨le_rfl,zero_le_one⟩).differentiableAt (by norm_num)).hasFDerivAt
    have h := hd.comp_hasDerivAt_of_eq 0 (hpLine 0) rfl
    have he : p 0 = x := by simp [p]
    change HasDerivAt g (fderiv ℝ f (p 0) d) 0 at h
    simpa only [he] using h
  have hIterated (t : ℝ) (ht : t ∈ Ioo 0 1) :
      iteratedDeriv 2 g t = fderiv ℝ (fderiv ℝ f) (p t) d d := by
    have hC := hSmooth t (Ioo_subset_Icc_self ht)
    have hDiff : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ f (p u) :=
      (hpLine t).continuousAt.tendsto.eventually
        ((hC.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num))
    have hFun : (fun u => fderiv ℝ f (p u) d) =ᶠ[𝓝 t] deriv g := hDiff.mono fun u hu =>
      (hu.hasFDerivAt.comp_hasDerivAt_of_eq u (hpLine u) rfl).deriv.symm
    have h1 := (hC.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h2 := (h1.hasFDerivAt.comp_hasDerivAt_of_eq t (hpLine t) rfl).clm_apply
      (hasDerivAt_const t d)
    have hDD : HasDerivAt (fun u => fderiv ℝ f (p u) d)
        (fderiv ℝ (fderiv ℝ f) (p t) d d) t := by simpa using h2
    rw [show (2 : ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (hDD.congr_of_eventuallyEq hFun.symm).deriv
  have hInterval : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hOpenInterval : uIoo (0 : ℝ) 1 = Ioo 0 1 := uIoo_of_le zero_le_one
  obtain ⟨z,hz,hR⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (n := 1)
      (show (0 : ℝ) ≠ 1 by norm_num) (hInterval.symm ▸ hg)
  have hD0 : derivWithin g (Icc 0 1) 0 = fderiv ℝ f x d :=
    hZero.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc zero_lt_one) 0 ⟨le_rfl,zero_le_one⟩)
  have hP : taylorWithinEval g 1 (uIcc 0 1) 0 1 = g 0 + fderiv ℝ f x d := by
    rw [hInterval, show (1 : ℕ) = 0 + 1 by rfl, taylorWithinEval_succ]
    simp [iteratedDerivWithin_one,hD0,add_comm]
  rw [hP] at hR
  rw [hOpenInterval] at hz
  rw [hIterated z hz] at hR
  have h0 : g 0 = f x := by simp [g,p]
  have h1 : g 1 = f (x+d) := by simp [g,p]
  rw [h0,h1] at hR
  have h := hBounds z hz
  norm_num at hR
  constructor <;> linarith only [hR,h.1,h.2]

private theorem segment_taylor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x d : E} {lower upper : ℝ}
    (hSmooth : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x+t • d))
    (hStationary : fderiv ℝ f x = 0)
    (hBounds : ∀ t ∈ Ioo (0 : ℝ) 1,
      lower ≤ fderiv ℝ (fderiv ℝ f) (x+t • d) d d ∧
        fderiv ℝ (fderiv ℝ f) (x+t • d) d d ≤ upper) :
    lower/2 ≤ f (x+d)-f x ∧ f (x+d)-f x ≤ upper/2 := by
  simpa only [hStationary, zero_apply, sub_zero] using segment_taylor_remainder hSmooth hBounds

/-- Uniform quadratic remainder for the moving profile after its exact first variation. -/
theorem moving_profile_taylor_uniform {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hkDef : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    {η : ℝ} (hη : 0 < η) :
    let F (p z : ℝ × ℝ) := movingJointProfile rho (p.1,p.2,z)
    ∃ R > 0, ∀ p ∈ Metric.ball (0,k) R, ∀ x ∈ Metric.ball (k,k) R,
      ∀ y ∈ Metric.ball (k,k) R,
        let d := y - x
        |F p y - F p x - fderiv ℝ (F p) x d -
          (5*anchorScaleCoefficient rho 1*d.1^2+radialCoefficient rho rho 1*d.2^2)| ≤
            η*(d.1^2+d.2^2) := by
  intro F
  obtain ⟨hρ,_,_,_,hk,hScale,_,_,_⟩ := moving_stationary_branch hRoot hkDef
  let o : (ℝ × ℝ) × (ℝ × ℝ) := ((0,k),(k,k))
  let lift (v : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ × ℝ × ℝ := (v.1.1,v.1.2,v.2)
  have hLift : ContDiffAt ℝ 3 lift o := by unfold lift; fun_prop
  have hSmooth : ContDiffAt ℝ 3 (fun v => F v.1 v.2) o :=
    (show ContDiffAt ℝ 3 (movingJointProfile rho ∘ lift) o from
      (moving_joint_profile_smooth (w := k) (q := k) hρ hk.ne').1.comp o hLift)
  have hHess := (moving_hessian_continuous (w := k) (q := k) hρ hk.ne').eventually
    (Metric.ball_mem_nhds (movingHessian rho o) (show 0 < 2*η by positivity))
  obtain ⟨R,hR,hBox⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hSmooth.eventually (by norm_num)).and hHess)
  refine ⟨R,hR,?_⟩
  intro p hp x hx y hy d
  have hPath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x+t • d ∈ Metric.ball (k,k) R := by
    have h := (convex_ball _ _) hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    convert h using 1
    dsimp [d]
    rw [smul_sub,sub_smul,one_smul]
    abel
  have hAt (z : ℝ × ℝ) (hz : z ∈ Metric.ball (k,k) R) := hBox (p,z) (by
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hp) (Metric.mem_ball.mp hz))
  have hSm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ 2 (F p) (x+t • d) :=
    ((hAt _ (hPath t ht)).1.comp _
      (by fun_prop : ContDiffAt ℝ 3 (fun z => (p,z)) (x+t • d))).of_le (by norm_num)
  let S := d.1^2+d.2^2
  have hNorm : ‖d‖^2 ≤ S := by
    rw [Prod.norm_def]
    rcases le_total ‖d.1‖ ‖d.2‖ with h | h
    · rw [max_eq_right h,Real.norm_eq_abs,sq_abs]
      dsimp [S]
      nlinarith [sq_nonneg d.1]
    · rw [max_eq_left h,Real.norm_eq_abs,sq_abs]
      dsimp [S]
      nlinarith [sq_nonneg d.2]
  have hBounds (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      movingHessian rho o d d - 2*η*S ≤ fderiv ℝ (fderiv ℝ (F p)) (x+t • d) d d ∧
      fderiv ℝ (fderiv ℝ (F p)) (x+t • d) d d ≤ movingHessian rho o d d + 2*η*S := by
    let B := movingHessian rho (p,x+t • d) - movingHessian rho o
    have hOp : ‖B‖ ≤ 2*η := by
      exact (dist_eq_norm (movingHessian rho (p,x+t • d)) (movingHessian rho o)) ▸
        ((hAt _ (hPath t (Ioo_subset_Icc_self ht))).2).le
    have hb : ‖B d d‖ ≤ 2*η*S := calc
      ‖B d d‖ ≤ ‖B d‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖B‖*‖d‖)*‖d‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖B‖*‖d‖^2 := by ring
      _ ≤ 2*η*S := mul_le_mul hOp hNorm (sq_nonneg _) (by positivity)
    change |B d d| ≤ _ at hb
    have hb' := abs_le.mp hb
    change -(2*η*S) ≤ movingHessian rho (p,x+t • d) d d - movingHessian rho o d d ∧
      movingHessian rho (p,x+t • d) d d - movingHessian rho o d d ≤ 2*η*S at hb'
    change _ ≤ movingHessian rho (p,x+t • d) d d ∧
      movingHessian rho (p,x+t • d) d d ≤ _
    constructor <;> linarith only [hb'.1,hb'.2]
  obtain ⟨hLower,hUpper⟩ := segment_taylor_remainder hSm hBounds
  have hBase := moving_hessian_base hρ hk hScale d
  have he : x+d = y := by dsimp [d]; abel
  rw [he,show o = ((0,k),(k,k)) by rfl,hBase] at hLower hUpper
  apply abs_le.mpr
  change -(η*S) ≤ _ ∧ _
  constructor <;> linarith only [hLower,hUpper]

/-- The quadratic cost of the explicit weighted correction. For geometric projection take nonnegative weights with positive sum. -/
theorem weighted_projection_cost (a b : ℝ) (s : ℝ × ℝ) :
    let d := max 0 (s.1-s.2)
    let P := s+(-b*d/(a+b),a*d/(a+b))
    let R (z : ℝ × ℝ) := a*z.1^2+b*z.2^2
    R (P-s) = a*b/(a+b)*d^2 := by
  intro d P R
  have h : P-s = (-b*d/(a+b),a*d/(a+b)) := add_sub_cancel_left _ _
  rw [h]
  dsimp [R]
  by_cases hDen : a+b = 0
  · simp [hDen]
  · field_simp [hDen]
    ring

private theorem weighted_projection_expansion (a b : ℝ) (s x : ℝ × ℝ) :
    let d := max 0 (s.1-s.2)
    let P := s+(-b*d/(a+b),a*d/(a+b))
    let F (z : ℝ × ℝ) := a*z.1^2+b*z.2^2
    F (x-s) = F (P-s) + F (x-P) + 2*a*b*d/(a+b)*(x.2-x.1) := by
  intro d P F
  rcases le_or_gt s.1 s.2 with hs | hs
  · have hd : d = 0 := max_eq_left (sub_nonpos.mpr hs)
    have hP : P = s := by simp [P, hd]
    simp [hP, F, hd]
  · have hd : d = s.1-s.2 := max_eq_right (sub_nonneg.mpr hs.le)
    by_cases hDen : a+b = 0
    · have hP : P = s := by simp [P, hDen]
      simp [hP, F, hDen]
    · dsimp [F,P]
      rw [hd]
      field_simp [hDen]
      ring

/-- The weighted quadratic excess dominates the squared distance to the projection. -/
theorem weighted_projection_excess {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {s x : ℝ × ℝ} (hx : x.1 ≤ x.2) :
    let d := max 0 (s.1-s.2)
    let P := s+(-b*d/(a+b),a*d/(a+b))
    let F (z : ℝ × ℝ) := a*z.1^2+b*z.2^2
    F (P-s) + F (x-P) ≤ F (x-s) := by
  intro d P F
  have h : F (x-s) = F (P-s) + F (x-P) + 2*a*b*d/(a+b)*(x.2-x.1) := weighted_projection_expansion a b s x
  rw [h]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ 2*a*b*d/(a+b)) (sub_nonneg.mpr hx))

set_option maxHeartbeats 1000000 in
theorem attained_stationary_profile_comparison {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hkDef : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    {s : ℝ × ℝ → ℝ × ℝ} (hs0 : s (0,k) = (k,k)) (hs : ContinuousAt s (0,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,s p) = 0) :
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (p.1^5) (capAt rho p)) y.1 y.2
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    let F (p x : ℝ × ℝ) := movingJointProfile rho (p.1,p.2,x)
    let A := 5 * anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    ∀ ε > 0, ∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
      ∀ y ∈ cappedUnitDirections, H p y = Q p →
        let z := scaledDepth p.1 y.1
        let d := max 0 ((s p).1-(s p).2)
        let P := s p+(-D*d/(A+D), A*d/(A+D))
        let R (v : ℝ × ℝ) := A*v.1^2+D*v.2^2
        z.1 ≤ z.2 ∧ Q p = diagonalCurvature (capAt rho p) (1-p.1*p.2) + p.1^2*F p z ∧
          F p z ≤ F p P ∧
          ((1-ε)*R (z-s p) ≤ F p z-F p (s p) ∧
            F p z-F p (s p) ≤ (1+ε)*R (z-s p)) ∧
          ((1-ε)*R (P-s p) ≤ F p P-F p (s p) ∧
            F p P-F p (s p) ≤ (1+ε)*R (P-s p)) := by
  intro H Q F A D ε hε
  obtain ⟨hρ,hA,_,hD,hk,hScale,_,_,_⟩ := moving_stationary_branch hRoot hkDef
  have ha : 0 < A := by dsimp [A]; positivity
  have hb : 0 < D := hD
  let o : (ℝ × ℝ) × (ℝ × ℝ) := ((0,k),(k,k))
  let lift (v : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ × ℝ × ℝ := (v.1.1,v.1.2,v.2)
  have hLift : ContDiffAt ℝ 3 lift o := by unfold lift; fun_prop
  have hSmooth : ContDiffAt ℝ 3 (fun v => F v.1 v.2) o :=
    (show ContDiffAt ℝ 3 (movingJointProfile rho ∘ lift) o from
      (moving_joint_profile_extension (w := k) (q := k) hρ hk.ne').1.comp o hLift)
  let m := min (2*A) (2*D)
  have hm : 0 < m := lt_min (by positivity) (by positivity)
  have hKin (d : ℝ × ℝ) :
      movingHessian rho o d d = 2*(A*d.1^2+D*d.2^2) := by
    rw [moving_hessian_base hρ hk hScale]
    dsimp [A,D]
    ring
  have hEll (d : ℝ × ℝ) : m*‖d‖^2 ≤ movingHessian rho o d d := by
    rw [hKin,Prod.norm_def]
    rcases le_total ‖d.1‖ ‖d.2‖ with h | h
    · rw [max_eq_right h, Real.norm_eq_abs, sq_abs]
      have h₁ := mul_le_mul_of_nonneg_right (min_le_right (2*A) (2*D)) (sq_nonneg d.2)
      have h₂ := mul_nonneg ha.le (sq_nonneg d.1)
      linarith only [h₁,h₂]
    · rw [max_eq_left h, Real.norm_eq_abs, sq_abs]
      have h₁ := mul_le_mul_of_nonneg_right (min_le_left (2*A) (2*D)) (sq_nonneg d.1)
      have h₂ := mul_nonneg hb.le (sq_nonneg d.2)
      linarith only [h₁,h₂]
  have hRel := hessian_relative (moving_hessian_continuous (w := k) (q := k) hρ hk.ne') hm hε hEll
  obtain ⟨η,hη,hBox⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hSmooth.eventually (by norm_num)).and hRel)
  obtain ⟨δ₀,hδ₀,hReduce⟩ := moving_reduced_minimizer hRoot hkDef
  let δ := min δ₀ η
  have hδ : δ ∈ Ioc 0 δ₀ := ⟨lt_min hδ₀ hη,min_le_left _ _⟩
  let B := Metric.ball ((k,k) : ℝ × ℝ) δ
  let P (z : ℝ × ℝ) := z+(-D*max 0 (z.1-z.2)/(A+D), A*max 0 (z.1-z.2)/(A+D))
  have hP : ContinuousAt P (k,k) := by unfold P; fun_prop
  have hP0 : P (k,k) = (k,k) := by simp [P]
  have hsNear : ∀ᶠ p in 𝓝 (0,k), s p ∈ B :=
    (hs0 ▸ hs.tendsto).eventually (Metric.ball_mem_nhds (k,k) hδ.1)
  have hPT : Tendsto (fun p => P (s p)) (𝓝 (0,k)) (𝓝 (k,k)) :=
    hP0 ▸ hP.tendsto.comp (hs0 ▸ hs.tendsto)
  have hPNear : ∀ᶠ p in 𝓝 (0,k), P (s p) ∈ B :=
    hPT.eventually (Metric.ball_mem_nhds (k,k) hδ.1)
  filter_upwards [Metric.ball_mem_nhds (0,k) hη,hReduce δ hδ,hsNear,hPNear,hStat]
    with p hp hMinimizer hsB hPB hSt
  intro ht y hy hAtt
  let z := scaledDepth p.1 y.1
  obtain ⟨hzFeas,hVal,hMin⟩ := hMinimizer ht y hy hAtt
  have hEval (x : ℝ × ℝ) (hx : x ∈ B) :=
    hBox (p,x) (by
      rw [Metric.mem_ball,Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hp) ((Metric.mem_ball.mp hx).trans_le (min_le_right _ _)))
  have hZero : fderiv ℝ (F p) (s p) = 0 := depthGradient_eq_zero_iff.mp hSt
  have hQuadratic (x : ℝ × ℝ) (hx : x ∈ B) :
      let d := x-s p
      (1-ε)*(A*d.1^2+D*d.2^2) ≤ F p x-F p (s p) ∧
        F p x-F p (s p) ≤ (1+ε)*(A*d.1^2+D*d.2^2) := by
    intro d
    have hPath (t : ℝ) (ht : t ∈ Icc 0 1) : s p+t • d ∈ B := by
      have h := (convex_ball _ _) hsB hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      convert h using 1
      dsimp [d]
      rw [smul_sub,sub_smul,one_smul]
      abel
    have hSm (t : ℝ) (ht : t ∈ Icc 0 1) : ContDiffAt ℝ 2 (F p) (s p+t • d) := by
      have h := (hEval _ (hPath t ht)).1
      exact (h.comp _ (by fun_prop : ContDiffAt ℝ 3 (fun x => (p,x)) (s p+t • d))).of_le (by norm_num)
    have hBound (t : ℝ) (ht : t ∈ Ioo 0 1) :=
      (hEval _ (hPath t (Ioo_subset_Icc_self ht))).2 d
    have hTaylor := segment_taylor hSm hZero (fun t ht => hBound t ht)
    rw [hKin] at hTaylor
    have he : s p+d = x := by dsimp [d]; abel
    rw [he] at hTaylor
    constructor <;> linarith only [hTaylor.1,hTaylor.2]
  let d := max 0 ((s p).1-(s p).2)
  have hPFeas : (P (s p)).1 ≤ (P (s p)).2 := by
    have hD := le_max_right (0 : ℝ) ((s p).1-(s p).2)
    change _ ≤ d at hD
    change (s p).1+(-D*d/(A+D)) ≤ (s p).2+(A*d/(A+D))
    have hp : A*d/(A+D) - (-D*d/(A+D)) = d := by
      field_simp [(add_pos ha hb).ne']
      ring
    linarith only [hD,hp]
  exact ⟨hzFeas.2,hVal,hMin ⟨hPB,hPFeas⟩,hQuadratic z hzFeas.1,hQuadratic _ hPB⟩

set_option maxHeartbeats 1000000 in
private theorem stationary_value_comparison {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hkDef : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    {s : ℝ × ℝ → ℝ × ℝ} (hs0 : s (0,k) = (k,k)) (hs : ContinuousAt s (0,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,s p) = 0) :
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (p.1^5) (capAt rho p)) y.1 y.2
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    let Qstat (p : ℝ × ℝ) := diagonalCurvature (capAt rho p) (1-p.1*p.2) +
      p.1^2 * movingJointProfile rho (p.1,p.2,s p)
    let A := 5 * anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let C := A*D/(A+D)
    ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
      ∀ y ∈ cappedUnitDirections, H p y = Q p →
        let d := max 0 ((s p).1-(s p).2)
        (1-ε)*p.1^2*C*d^2 ≤ Q p-Qstat p ∧ Q p-Qstat p ≤ (1+ε)*p.1^2*C*d^2 := by
  intro H Q Qstat A D C ε hε
  obtain ⟨_,hA,_,hD,_,_⟩ := moving_stationary_branch hRoot hkDef
  have ha : 0 < A := by dsimp [A]; positivity
  have hb : 0 < D := hD
  have hCompare := attained_stationary_profile_comparison hRoot hkDef hs0 hs hStat ε hε.1
  filter_upwards [hCompare] with p hP
  intro ht y hy hAtt d
  let z := scaledDepth p.1 y.1
  let P := s p+(-D*d/(A+D), A*d/(A+D))
  let R (v : ℝ × ℝ) := A*v.1^2+D*v.2^2
  let F (v : ℝ × ℝ) := movingJointProfile rho (p.1,p.2,v)
  obtain ⟨hz,hVal,hMin,⟨hLo,_⟩,⟨_,hHi⟩⟩ := hP ht y hy hAtt
  have hProjection : R (P-s p) = C*d^2 := weighted_projection_cost A D (s p)
  have hExcess : R (P-s p) + R (z-P) ≤ R (z-s p) := weighted_projection_excess ha.le hb.le hz
  have hCost : C*d^2 ≤ R (z-s p) := by
    rw [← hProjection]
    exact (le_add_of_nonneg_right (by dsimp [R]; positivity)).trans hExcess
  change (1-ε)*R (z-s p) ≤ F z-F (s p) at hLo
  change F z ≤ F P at hMin
  change F P-F (s p) ≤ (1+ε)*R (P-s p) at hHi
  have hLower := (mul_le_mul_of_nonneg_left hCost (sub_nonneg.mpr hε.2.le)).trans hLo
  have hUpper := (sub_le_sub_right hMin (F (s p))).trans hHi
  rw [hProjection] at hUpper
  change Q p = diagonalCurvature (capAt rho p) (1-p.1*p.2) + p.1^2*F z at hVal
  have hGap : Q p-Qstat p = p.1^2*(F z-F (s p)) := by rw [hVal]; dsimp [Qstat,F]; ring
  rw [hGap]
  constructor
  · convert mul_le_mul_of_nonneg_left hLower (sq_nonneg p.1) using 1
    ring
  · convert mul_le_mul_of_nonneg_left hUpper (sq_nonneg p.1) using 1
    ring

theorem reflected_depth_gap {k ε : ℝ} (hε : 0 < ε)
    {s : ℝ × ℝ → ℝ × ℝ} (hs : ContDiffAt ℝ 1 s (0,k))
    (hZero : ∀ᶠ w in 𝓝 k, s (0,w) = (k,w))
    {U : ℝ → ℝ} (hU : ContinuousAt U 0) (hU0 : U 0 = k)
    (hRoot : ∀ᶠ t in 𝓝 0, (s (t,U t)).2 = (s (t,U t)).1) :
    ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ),
      (1-ε)*max 0 (U p.1-p.2) ≤ max 0 ((s p).1-(s p).2) ∧
        max 0 ((s p).1-(s p).2) ≤ (1+ε)*max 0 (U p.1-p.2) := by
  let R (p : ℝ × ℝ) := (p.1,-p.2)
  let g (p : ℝ × ℝ) := (s (R p)).1-(s (R p)).2
  let V (t : ℝ) := -U t
  have hR0 : R (0,-k) = (0,k) := by simp [R]
  have hRs : ContDiffAt ℝ 1 R (0,-k) := by unfold R; fun_prop
  have hsR := (hR0.symm ▸ hs).comp (0,-k) hRs
  have hg : ContDiffAt ℝ 1 g (0,-k) := hsR.fst.sub hsR.snd
  have hN : Tendsto (fun w : ℝ => -w) (𝓝 (-k)) (𝓝 k) := by
    simpa using continuous_neg.continuousAt.tendsto (x := -k)
  let j (w : ℝ) : ℝ × ℝ := (0,w)
  have hLine : HasDerivAt j (0,1) (-k) :=
    (hasDerivAt_const (-k) (0 : ℝ)).prodMk (hasDerivAt_id (-k))
  have hForm : g ∘ j =ᶠ[𝓝 (-k)] (fun w => w+k) :=
    (hN.eventually hZero).mono fun w hw => by simp [g,R,j,hw,sub_eq_add_neg,add_comm]
  have hT : fderiv ℝ g (0,-k) (0,1) = 1 :=
    ((hg.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq (-k) hLine rfl).unique
      (((hasDerivAt_id (𝕜 := ℝ) (-k)).add_const k).congr_of_eventuallyEq hForm)
  have hV : ContinuousAt V 0 := hU.neg
  have hV0 : V 0 = -k := congrArg Neg.neg hU0
  have hRootV : ∀ᶠ t in 𝓝 0, g (t,V t) = 0 :=
    hRoot.mono fun t ht => by exact sub_eq_zero.mpr (by simpa [g,R,V] using ht.symm)
  let δ := min ε (1/2 : ℝ)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδOne : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  have hBounds := positive_part_bounds hδ hδOne hg hT hV hV0 hRootV
  have hRT : Tendsto R (𝓝 (0,k)) (𝓝 (0,-k)) := by
    have hc : ContinuousAt R (0,k) := by unfold R; fun_prop
    exact hc.tendsto
  apply (hRT.eventually hBounds).mono
  intro p hp
  have he : R (R p) = p := by ext <;> simp [R]
  have hb : (1-δ)*max 0 (U p.1-p.2) ≤ max 0 ((s p).1-(s p).2) ∧
      max 0 ((s p).1-(s p).2) ≤ (1+δ)*max 0 (U p.1-p.2) := by
    simpa only [g,he,R,V,neg_sub_neg] using hp
  have hNonneg : 0 ≤ max 0 (U p.1-p.2) := le_max_left _ _
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith only [hδε]) hNonneg).trans hb.1,
    hb.2.trans (mul_le_mul_of_nonneg_right (by linarith only [hδε]) hNonneg)⟩

private theorem relative_square {D E C A ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hE : 0 ≤ E) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hGap : (1-ε/4)*E ≤ D ∧ D ≤ (1+ε/4)*E)
    (hVal : (1-ε/4)*C*D^2 ≤ A ∧ A ≤ (1+ε/4)*C*D^2) :
    (1-ε)*C*E^2 ≤ A ∧ A ≤ (1+ε)*C*E^2 := by
  have hLo : 0 ≤ 1-ε/4 := by linarith only [hε.2]
  have hUp : 0 ≤ 1+ε/4 := by linarith only [hε.1]
  have hLowSquare := pow_le_pow_left₀ (mul_nonneg hLo hE) hGap.1 2
  have hUpSquare := pow_le_pow_left₀ hD hGap.2 2
  have hε2 : ε^2 ≤ ε := by nlinarith only [mul_nonneg hε.1.le (sub_nonneg.mpr hε.2.le)]
  have hε3 : ε^3 ≤ ε^2 := by nlinarith only [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hε.2.le)]
  have hL : 1-ε ≤ (1-ε/4)^3 := by
    nlinarith only [hε.1, hε3, sq_nonneg ε]
  have hU : (1+ε/4)^3 ≤ 1+ε := by
    nlinarith only [hε.1, hε2,hε3]
  constructor
  · calc
      (1-ε)*C*E^2 ≤ (1-ε/4)^3*C*E^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL hC) (sq_nonneg _)
      _ = (1-ε/4)*C*((1-ε/4)*E)^2 := by ring
      _ ≤ (1-ε/4)*C*D^2 := mul_le_mul_of_nonneg_left hLowSquare (mul_nonneg hLo hC)
      _ ≤ A := hVal.1
  · calc
      A ≤ (1+ε/4)*C*D^2 := hVal.2
      _ ≤ (1+ε/4)*C*((1+ε/4)*E)^2 :=
        mul_le_mul_of_nonneg_left hUpSquare (mul_nonneg hUp hC)
      _ = (1+ε/4)^3*C*E^2 := by ring
      _ ≤ (1+ε)*C*E^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hU hC) (sq_nonneg _)

set_option maxHeartbeats 1000000 in
/-- Uniform loss in the minimum Hessian value from the upper cap, including its critical-window limit. -/
theorem moving_cap_contact_value_loss :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (c, w, x, d) := input
      lineHessian (normalizeCost 1 0 w c) x d
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let C := 5*A*D/(5*A+D)
    let k := (3*leadingGap rho 1/(2*A))^((5 : ℝ)⁻¹)
    let M := -k^2 - (k^2*deriv (anchorScaleCoefficient rho) 1 +
      deriv (leadingGap rho) 1/k^3)/(2*D)
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (rho/(1-p.1*p.2),p.1^5,y.1,y.2)
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ s : ℝ × ℝ → ℝ × ℝ, s (0,k) = (k,k) ∧ ContDiffAt ℝ 2 s (0,k) ∧
      (∀ᶠ v in 𝓝 ((0,k),(k,k)), movingGradient rho v = 0 ↔ s v.1 = v.2) ∧
      ∃ W : ℝ → ℝ, W 0 = k ∧ HasDerivAt W M 0 ∧
        (∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
          ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
            ∀ z ∈ cappedUnitDirections, H p z = Q p → (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
        let Qstat (p : ℝ × ℝ) := diagonalCurvature (capAt rho p) (1-p.1*p.2) +
          p.1^2 * movingJointProfile rho (p.1,p.2,s p)
        (∀ ε ∈ Ioo (0 : ℝ) 1, ∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
          (1-ε)*p.1^2*C*max 0 (W p.1-p.2)^2 ≤ Q p-Qstat p ∧
            Q p-Qstat p ≤ (1+ε)*p.1^2*C*max 0 (W p.1-p.2)^2) ∧
        ∀ {w : ℝ → ℝ} {L : ℝ}, Tendsto (fun t => (w t-k)/t) (𝓝[>] 0) (𝓝 L) →
          Tendsto (fun t => (Q (t,w t)-Qstat (t,w t))/t^4) (𝓝[>] 0)
            (𝓝 (C*max 0 (M-L)^2)) := by
  intro readH rho hRoot A D C k M H Q
  obtain ⟨_,hA,_,hD,hk,hBal,_,_,s,hs0,hs,hStat,hUnique,hZero⟩ :=
    moving_stationary_branch hRoot (k := k) rfl
  obtain ⟨U,hU0,hU,hRootU,hUOpt⟩ :=
    moving_contact_curve hRoot hk hA hBal rfl hs0 hs hStat hUnique hZero
  obtain ⟨_,W,hW0,hW,hWM,hWOpt,_⟩ := moving_cap_contact_slope hRoot
  change W 0 = k at hW0
  change HasDerivAt W M 0 at hWM
  have hCut : ∀ᶠ p in 𝓝 (0,k), 0 < p.1 → (p.2 ≤ U p.1 ↔ p.2 ≤ W p.1) := by
    filter_upwards [hUOpt,hWOpt] with p hu hw
    intro ht
    obtain ⟨x,d,hxd,hValue,hActive,hClass⟩ := hu ht
    obtain ⟨x',d',hx'd',hValue',hActive',_⟩ := hw ht
    have he : x' = x := ((hClass (x',d') hx'd').mp hValue').1
    rw [he] at hActive'
    exact hActive.symm.trans hActive'
  have hUeq := nearby_lower_cuts_eq
    (hU0 ▸ hU.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hW0 ▸ hW.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hCut
  have hUeqOn : ∀ᶠ t : ℝ in 𝓝 0, 0 < t → U t = W t := eventually_nhdsWithin_iff.mp hUeq
  refine ⟨s,hs0,hs,hUnique,W,hW0,hWM,?_,?_⟩
  · filter_upwards [hWOpt] with p hOpt
    intro ht
    obtain ⟨x,d,hxd,hValue,hActive,hAll⟩ := hOpt ht
    refine ⟨(x,d),hxd,hValue,?_⟩
    intro z hz hZ
    rw [((hAll z hz).mp hZ).1]
    exact hActive
  intro Qstat
  have hBounds (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) :
      ∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        (1-ε)*p.1^2*C*max 0 (W p.1-p.2)^2 ≤ Q p-Qstat p ∧
          Q p-Qstat p ≤ (1+ε)*p.1^2*C*max 0 (W p.1-p.2)^2 := by
    have hδ : ε/4 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith only [hε.1], by linarith only [hε.2]⟩
    have hDepth := reflected_depth_gap hδ.1 (hs.of_le (by norm_num)) hZero hU.continuousAt hU0 hRootU
    have hVal := stationary_value_comparison hRoot rfl hs0 hs.continuousAt hStat (ε/4) hδ
    filter_upwards [hDepth,hVal,hUOpt,
      (continuous_fst.continuousAt.tendsto (x := (0,k))).eventually hUeqOn] with p h1 h2 hOpt hEq
    intro ht
    obtain ⟨x,d,hxd,hValue,_⟩ := hOpt ht
    have hB := h2 ht (x,d) hxd hValue
    rw [hEq ht] at h1
    have hC : 0 ≤ p.1^2*C := by dsimp [C,D,A]; positivity
    have hVal' : (1-ε/4)*(p.1^2*C)*max 0 ((s p).1-(s p).2)^2 ≤ Q p-Qstat p ∧
        Q p-Qstat p ≤ (1+ε/4)*(p.1^2*C)*max 0 ((s p).1-(s p).2)^2 := by
      simpa only [Q,H,readH,Qstat,capAt,C,D,A,mul_assoc] using hB
    simpa only [mul_assoc] using
      relative_square hε (le_max_left _ _) (le_max_left _ _) hC h1 hVal'
  refine ⟨hBounds,?_⟩
  intro w L hw
  have hPositive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hId : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hW : Tendsto w (𝓝[>] 0) (𝓝 k) := by
    have hz := (hw.mul hId).add tendsto_const_nhds (b := k)
    rw [mul_zero, zero_add] at hz
    apply hz.congr'
    filter_upwards [hPositive] with t ht
    rw [div_mul_cancel₀ _ ht.ne']
    ring
  have hSlope := (hasDerivAt_iff_tendsto_slope_left_right.mp hWM).2
  have hSlopeEq : slope W 0 = (fun t => (W t-k)/t) := by
    funext t
    rw [slope_def_field, sub_zero, hW0]
  rw [hSlopeEq] at hSlope
  have hGap : Tendsto (fun t => max 0 ((W t-w t)/t)) (𝓝[>] 0) (𝓝 (max 0 (M-L))) := by
    convert tendsto_const_nhds (x := (0 : ℝ)) |>.max (hSlope.sub hw) using 1
    ext t
    rw [← sub_div]
    congr 2
    ring
  apply tendsto_of_relative_error ((hGap.pow 2).const_mul C)
  intro ε hε
  filter_upwards [(hId.prodMk_nhds hW).eventually (hBounds ε hε),hPositive] with t htBounds ht
  obtain ⟨hLo,hHi⟩ := htBounds ht
  have hDiv (b : ℝ) : (b*t^2*C*max 0 (W t-w t)^2)/t^4 =
      b*(C*max 0 ((W t-w t)/t)^2) := by
    rw [← zero_div t, max_div_div_right ht.le, zero_div, div_pow]
    field_simp
  have ht4 := pow_pos ht 4
  constructor
  · have h := (div_le_div_iff_of_pos_right ht4).2 hLo
    rwa [hDiv] at h
  · have h := (div_le_div_iff_of_pos_right ht4).2 hHi
    rwa [hDiv] at h

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactValueLoss
