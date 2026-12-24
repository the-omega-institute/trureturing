/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/FaceMinimumChartVolume
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/FaceMinimumChartVolume
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Linear relative volume error at the reflected face-minimum cutoff. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.UpperFaceMinimum
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRate
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileEllipseDeficit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.FaceMinimumChartVolume

noncomputable section

open Set Filter MeasureTheory Topology
open scoped Topology ENNReal symmDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction WeightedCappedLimit
open MovingCapWeakGap.ContactRegularity MovingCapWeakGap.ContactDeficit
open MovingCapWeakGap.ContactSublevelVolume MovingCapWeakGap.ContactSignedDensity
open MovingCapWeakGap.ContactBranchDisagreementVolume MovingCapWeakGap.ContactBranchDisagreementCoefficient
open MovingCapWeakGap.ContactFace.UpperFaceMinimum MovingCapWeakGap.ContactBranchUniformProfile
open MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactCurve

open MovingCapWeakGap.ContactBranchActiveRate MovingCapWeakGap.ContactProfileEllipseDeficit

private theorem sqrt_cube_rpow {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x)^3 = x^((3:ℝ)/2) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hx]
  norm_num

private theorem scaled_profile_at_face_range {H D k G b : ℝ} (hH : 0 < H) (hD : 0 < D)
    (hG : 0 < G) (hb : 0 < b) (hbH : b ≤ H) :
    let a := H*D/(H+D)
    (Real.sqrt b)^3*contactProfileMass H D k G (1/Real.sqrt b) =
      (Real.sqrt b)^3*(32*k/(3*G*Real.sqrt H)) -
        (16*k/(3*G*Real.sqrt (H+D)))*(Real.sqrt (max 0 (b-a)))^3 := by
  intro a
  have ha : 0 < a := by dsimp [a]; positivity
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hsH : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH
  have hs : 1/Real.sqrt a = Real.sqrt (1/H+1/D) := by
    calc
      1/Real.sqrt a = Real.sqrt (1/a) := by
        rw [Real.sqrt_div (x := 1) (y := a) (by norm_num),Real.sqrt_one]
      _ = _ := by
        congr 1
        dsimp [a]
        field_simp [hH.ne',hD.ne',(add_pos hH hD).ne']
        ring
  by_cases hab : a ≤ b
  · have hL := one_div_le_one_div_of_le hsb (Real.sqrt_le_sqrt hbH)
    have hU := one_div_le_one_div_of_le hsa (Real.sqrt_le_sqrt hab)
    rw [hs] at hU
    have hCap := contact_profile_ellipse_deficit (k := k) (G := G) hH hD hG hL hU
    dsimp only at hCap
    rw [contact_profile_saturates hH hD hG le_rfl] at hCap
    have hInner : 1-a*(1/Real.sqrt b)^2 = (b-a)/b := by
      rw [div_pow,one_pow,Real.sq_sqrt hb.le]
      field_simp [hb.ne']
    have hInner₀ : 0 ≤ 1-a*(1/Real.sqrt b)^2 := by
      rw [hInner]
      exact div_nonneg (sub_nonneg.mpr hab) hb.le
    rw [← sqrt_cube_rpow hInner₀,hInner,Real.sqrt_div (sub_nonneg.mpr hab)] at hCap
    have hMass := sub_eq_iff_eq_add.mp hCap
    rw [max_eq_right (sub_nonneg.mpr hab),
      show contactProfileMass H D k G (1/Real.sqrt b) = _ from eq_sub_of_add_eq ((add_comm _ _).trans hMass.symm)]
    field_simp [hsb.ne']
  · have hba : b ≤ a := le_of_not_ge hab
    have hSat := one_div_le_one_div_of_le hsb (Real.sqrt_le_sqrt hba)
    rw [hs] at hSat
    rw [contact_profile_saturates hH hD hG hSat,max_eq_left (sub_nonpos.mpr hba),
      Real.sqrt_zero,zero_pow (by decide : 3 ≠ 0),mul_zero,sub_zero]

private theorem scaled_profile_at_face_linear {H D k G b : ℝ} (hH : 0 < H) (hD : 0 < D)
    (hG : 0 < G) (hk : 0 < k) (hb : 0 < b) (hbH : b ≤ H) :
    let a := H*D/(H+D)
    let plateau := 32*k/(3*G*Real.sqrt H)
    let capCoefficient := 16*k/(3*G*Real.sqrt (H+D))
    |b-a| ≤ 1 →
    |(Real.sqrt b)^3*contactProfileMass H D k G (1/Real.sqrt b)
        -(Real.sqrt a)^3*plateau| ≤
      (plateau*(3*H/Real.sqrt a)+capCoefficient)*|b-a| := by
  intro a plateau capCoefficient hDiff
  have ha : 0 < a := by dsimp [a]; positivity
  have haH : a ≤ H := by
    dsimp [a]
    apply (div_le_iff₀ (add_pos hH hD)).mpr
    nlinarith only [sq_nonneg H]
  let p := Real.sqrt b
  let q := Real.sqrt a
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hq : 0 < q := Real.sqrt_pos.mpr ha
  have hp2 : p^2 = b := Real.sq_sqrt hb.le
  have hq2 : q^2 = a := Real.sq_sqrt ha.le
  have hFactor : |p-q| *(p+q) = |b-a| := by
    rw [← abs_of_nonneg (add_nonneg hp hq.le),← abs_mul]
    congr 1
    nlinarith only [hp2,hq2]
  have hRootDiff : |p-q| ≤ |b-a|/q := by
    refine (le_div_iff₀ hq).mpr ?_
    rw [← hFactor]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp) (abs_nonneg _)
  have hPq : p*q ≤ H := by
    nlinarith only [sq_nonneg (p-q),hp2,hq2,hbH,haH]
  have hCubeDiff : |p^3-q^3| ≤ (3*H/q)*|b-a| := by
    rw [show p^3-q^3 = (p-q)*(p^2+p*q+q^2) by ring,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ p^2+p*q+q^2)]
    have hQuad : p^2+p*q+q^2 ≤ 3*H := by linarith only [hp2,hq2,hPq,hbH,haH]
    exact (mul_le_mul hRootDiff hQuad (by positivity) (by positivity)).trans_eq (by ring)
  let c := max 0 (b-a)
  have hc : 0 ≤ c := le_max_left ..
  have hcDiff : c ≤ |b-a| := max_le (abs_nonneg _) (le_abs_self _)
  have hc1 : Real.sqrt c ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hcDiff.trans hDiff)
  have hCapSmall : (Real.sqrt c)^3 ≤ |b-a| := by
    calc
      _ = c*Real.sqrt c := by rw [pow_succ,Real.sq_sqrt hc]
      _ ≤ c := mul_le_of_le_one_right hc hc1
      _ ≤ _ := hcDiff
  have hP : 0 ≤ plateau := by dsimp [plateau]; positivity
  have hCap : 0 ≤ capCoefficient := by dsimp [capCoefficient]; positivity
  rw [scaled_profile_at_face_range hH hD hG hb hbH]
  change |p^3*plateau-capCoefficient*(Real.sqrt c)^3-q^3*plateau| ≤ _
  rw [show p^3*plateau-capCoefficient*(Real.sqrt c)^3-q^3*plateau =
    plateau*(p^3-q^3) - capCoefficient*(Real.sqrt c)^3 by ring]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hP,abs_of_nonneg hCap,
    abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt c)^3)]
  have hRes := add_le_add (mul_le_mul_of_nonneg_left hCubeDiff hP)
    (mul_le_mul_of_nonneg_left hCapSmall hCap)
  exact hRes.trans_eq (by ring)

/-- The full signed chart at the face-minimum cutoff has a uniform linear error above contact. -/
theorem face_minimum_chart_volume_rate :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap, weight, sample, direction) := input
      lineHessian (normalizeCost 1 0 weight cap) sample direction
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    let G := jointSeparation rho (0,k,k)
    let energy (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,y.1,y.2)
    let Q (p : ℝ × ℝ) := sInf (energy p '' cappedUnitDirections)
    ∃ (W : ℝ → ℝ) (R T : ℝ),
      W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 < R ∧ 0 < T ∧
      (∀ t w : ℝ, 0 < t → t < T → |w-k| < T →
        ∃ y ∈ cappedUnitDirections, energy (t,w) y = Q (t,w) ∧
          ∀ z ∈ cappedUnitDirections, energy (t,w) z = Q (t,w) →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ w ≤ W t)) ∧
      ∃ Cprofile ≥ 0, ∃ K ≥ 0, ∃ δ > 0, δ ≤ T ∧
        ∀ t w : ℝ, 0 < t → t < δ → |w-k| < δ → W t < w →
        ∀ y ∈ cappedUnitDirections, energy (t,w) y = Q (t,w) →
          let x := scaledDepth t y.1
          let d := w-W t
          let e := t+|w-k|
          let E (r : ℝ) := normalizedReferenceExcess rho w (t,x,(r,r))
          let I := Icc (k-R) (k+R)
          let plateau := 32*k/(3*G*Real.sqrt H)
          let capCoefficient := 16*k/(3*G*Real.sqrt (H+D))
          ∃ m ∈ Ioo (k-R) (k+R), IsMinOn E I m ∧
            (∀ r ∈ I, E r = E m → r = m) ∧
            ∀ ell : ℝ,
              let b := E m/d^2+t^2*ell
              let gate := contactSamples (energy (t,w)) y.2 (Q (t,w)+t^2*E m+t^4*d^2*ell)
              let P := branchGate t (fun β => Real.arcsin (t*β)) gate
              let N := branchGate t (fun β => Real.pi-Real.arcsin (t*β)) gate
              let V := volume.real (P ∆ N)/(t*d^3)
              (0 < b → b ≤ H →
                |V-((Real.sqrt b)^3*plateau-capCoefficient*(Real.sqrt (max 0 (b-a)))^3)| ≤
                  Cprofile*(Real.sqrt b)^3*(e+d*Real.sqrt b)) ∧
              (|ell| * t^2 ≤ e → 0 < b ∧ b ≤ H ∧
                |V-(Real.sqrt a)^3*plateau| ≤ K*e) := by
  intro readH rho hRoot k H D a G energy Q
  obtain ⟨hρ,hA,_,hD,hk,_,_,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  have hH : 0 < H := by dsimp [H]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hG : 0 < G := by
    obtain ⟨_,_,hP,_⟩ := moving_joint_profile_extension (w := k) (q := k) hρ hk.ne'
    simpa [G,movingCap] using hP
  obtain ⟨W,R,C,T,hW₀,hW,hR,hC,hT,hFace⟩ := moving_cap_upper_face_minimum hRoot
  obtain ⟨U,Cprofile,D₀,hU₀,hU,hCprofile,hD₀,hOpt,hUniform⟩ :=
    centered_finite_scale_comparison hRoot
  have hCut : ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 → (p.2 ≤ W p.1 ↔ p.2 ≤ U p.1) := by
    filter_upwards [hOpt, Metric.ball_mem_nhds ((0,k) : ℝ × ℝ) hT] with p hpO hpT ht
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,
      abs_of_pos ht] at hpT
    obtain ⟨y,hy,hyQ,hyU⟩ := hpO ht
    obtain ⟨_,_,_,hyW⟩ := (hFace p.1 p.2 ht hpT.1 hpT.2).1
    exact (hyW y hy hyQ).2.symm.trans (hyU y hy hyQ).2
  have hWT : Tendsto W (𝓝[>] 0) (𝓝 k) := by
    rw [show k = W 0 from hW₀.symm]
    exact hW.continuousAt.continuousWithinAt
  have hUT : Tendsto U (𝓝[>] 0) (𝓝 k) := by
    rw [show k = U 0 from hU₀.symm]
    exact hU.continuousAt.continuousWithinAt
  have hWU := eventually_nhdsWithin_iff.mp (nearby_lower_cuts_eq hWT hUT hCut)
  refine ⟨W,R,T,hW₀,hW,hR,hT,fun t w ht htT hwT => (hFace t w ht htT hwT).1,?_⟩
  let L := (32*k/(3*G*Real.sqrt H))*(3*H/Real.sqrt a)+16*k/(3*G*Real.sqrt (H+D))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hGapH : 0 < H-a := by
    dsimp [a]
    apply sub_pos.mpr
    apply (div_lt_iff₀ (add_pos hH hD)).mpr
    nlinarith only [sq_pos_of_pos hH]
  let S := Real.sqrt H
  have hS : 0 < S := Real.sqrt_pos.mpr hH
  let bound := min a (min (H-a) 1)
  have hBound : 0 < bound := lt_min ha (lt_min hGapH zero_lt_one)
  obtain ⟨LW,J,hJ,hLip⟩ := (hW.of_le (by norm_num)).exists_lipschitzOnWith
  let J₀ := 1+(LW:ℝ)
  have hJ₀ : 0 ≤ J₀ := by dsimp [J₀]; positivity
  let M := S^3*Cprofile*(1+S*J₀)+L*(C+1)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let e (p : ℝ × ℝ) := |p.1|+|p.2-k|
  let d (p : ℝ × ℝ) := p.2-W p.1
  have he : Continuous e := by unfold e; fun_prop
  have hd : ContinuousAt d (0,k) := by
    unfold d
    exact continuous_snd.continuousAt.sub
      (hW.continuousAt.comp (x := ((0,k) : ℝ × ℝ)) continuous_fst.continuousAt)
  have hBsmall : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,k), (C+1)*e p < bound := by
    apply (he.continuousAt.const_mul (C+1)).eventually_lt continuousAt_const
    simpa [e] using hBound
  have hDsmall : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,k), d p*S < D₀ := by
    apply (hd.mul continuousAt_const).eventually_lt continuousAt_const
    change (k-W 0)*S < D₀
    rw [show W 0 = k from hW₀,sub_self,zero_mul]
    exact hD₀
  have hEqEvent := continuous_fst.continuousAt (x := ((0,k) : ℝ × ℝ)) |>.eventually hWU
  have hJevent := continuous_fst.continuousAt (x := ((0,k) : ℝ × ℝ)) |>.eventually hJ
  obtain ⟨δ',hδ',hWin⟩ := Metric.eventually_nhds_iff_ball.mp
    (hBsmall.and (hDsmall.and (hEqEvent.and hJevent)))
  let δ := min δ' (min T D₀)
  refine ⟨Cprofile,hCprofile,M,hM,δ,lt_min hδ' (lt_min hT hD₀),
    (min_le_right ..).trans (min_le_left ..),?_⟩
  intro t w ht htδ hwδ hw y hy hyQ x gap e₀ E I plateau capCoefficient
  have hδT : δ ≤ T := (min_le_right ..).trans (min_le_left ..)
  have hδD : δ ≤ D₀ := (min_le_right ..).trans (min_le_right ..)
  have hp : (t,w) ∈ Metric.ball ((0,k) : ℝ × ℝ) δ' := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,
      abs_of_pos ht]
    exact ⟨htδ.trans_le (min_le_left ..),hwδ.trans_le (min_le_left ..)⟩
  obtain ⟨hpB,hpD,hpEq,hpJ⟩ := hWin (t,w) hp
  obtain ⟨m,hm,hMin,hUnique,_,hFaceVal⟩ :=
    (hFace t w ht (htδ.trans_le hδT) (hwδ.trans_le hδT)).2 y hy hyQ hw
  refine ⟨m,hm,hMin,hUnique,?_⟩
  intro ell b gate P N V
  have hgap : 0 < gap := sub_pos.mpr hw
  have he₀ : 0 ≤ e₀ := by dsimp [e₀]; positivity
  have hWRate : |W t-k| ≤ (LW:ℝ)*t := by
    have h := hLip.dist_le_mul t hpJ 0 (mem_of_mem_nhds hJ)
    rw [Real.dist_eq,Real.dist_eq,show W 0 = k from hW₀,sub_zero,abs_of_pos ht] at h
    exact h
  have hGapRate : gap ≤ J₀*e₀ := by
    have hgAbs : |w-W t| ≤ |w-k|+|W t-k| := by
      rw [show w-W t = (w-k)-(W t-k) by ring]
      exact abs_sub ..
    exact (le_abs_self gap).trans (hgAbs.trans (by
      dsimp [J₀,e₀]
      nlinarith only [hWRate,ht.le, mul_nonneg LW.coe_nonneg (abs_nonneg (w-k))]))
  let S₀ := Real.sqrt b
  let s := gap*S₀
  let f := S₀^3*plateau-capCoefficient*(Real.sqrt (max 0 (b-a)))^3
  have hCompare (hb₀ : 0 < b) (hb₁ : b ≤ H) :
      |V-f| ≤ Cprofile*S₀^3*(e₀+s) := by
    have hS₀ : 0 < S₀ := Real.sqrt_pos.mpr hb₀
    have hs : 0 < s := mul_pos hgap hS₀
    have hsD : s < D₀ :=
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb₁) hgap.le).trans_lt hpD
    have hsSq : s^2 = E m+t^2*gap^2*ell := by
      dsimp [s,S₀]
      rw [mul_pow,Real.sq_sqrt hb₀.le]
      dsimp [b]
      field_simp [hgap.ne']
    have hEvent : branchDisagreementEvent rho w (s^2) y.2 t = P ∆ N := by
      unfold branchDisagreementEvent
      have hLevel : contactInfimum rho (t,w)+s^2*t^2 =
          contactInfimum rho (t,w)+t^2*E m+t^4*gap^2*ell := by rw [hsSq]; ring
      rw [hLevel]
      rfl
    have hq : (w-U t)/s = 1/S₀ := by
      rw [← hpEq ht]
      change gap/(gap*S₀) = _
      field_simp [hgap.ne',hS₀.ne']
    have hA := hUniform ht (htδ.trans_le hδD) hs hsD (hwδ.trans_le hδD)
    dsimp only at hA
    have hVol := hA (by rw [hq]; exact (by norm_num : (-1:ℝ) ≤ 0).trans (by positivity)) hy hyQ
    rw [hq,hEvent] at hVol
    have hModel : S₀^3*contactProfileMass H D k G (1/S₀) = f :=
      scaled_profile_at_face_range hH hD hG hb₀ hb₁
    let A := volume.real (P ∆ N)/(t*s^3)
    have hRatio : V = S₀^3*A := by
      dsimp [V,A,s]
      field_simp [ht.ne',hgap.ne',hS₀.ne']
    rw [hRatio,← hModel,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ S₀^3)]
    exact (mul_le_mul_of_nonneg_left hVol (by positivity : 0 ≤ S₀^3)).trans_eq
      (by dsimp [e₀]; ring)
  refine ⟨hCompare,?_⟩
  intro hEll
  have hbRate : |b-a| ≤ (C+1)*e₀ := by
    calc
      _ ≤ |E m/gap^2-a|+|t^2*ell| := by
        rw [show b-a = (E m/gap^2-a)+t^2*ell by dsimp [b]; ring]
        exact abs_add_le ..
      _ ≤ _ := by
        rw [abs_mul,abs_of_nonneg (sq_nonneg t),mul_comm (t^2)]
        exact (add_le_add hFaceVal hEll).trans_eq (by dsimp [e₀]; ring)
  have hbErr : |b-a| < bound :=
    hbRate.trans_lt (by simpa only [e,abs_of_pos ht] using hpB)
  have hb₀ : 0 < b := by
    have hbNeg := (abs_lt.mp (hbErr.trans_le (min_le_left ..))).1
    linarith
  have hb₁ : b ≤ H := by
    have hbUp := (abs_lt.mp (hbErr.trans_le ((min_le_right ..).trans (min_le_left ..)))).2
    linarith
  refine ⟨hb₀,hb₁,?_⟩
  have hS₀ : 0 ≤ S₀ := Real.sqrt_nonneg _
  have hSle : S₀ ≤ S := Real.sqrt_le_sqrt hb₁
  have hsRate : s ≤ (S*J₀)*e₀ := by
    dsimp [s]
    calc
      _ ≤ gap*S := mul_le_mul_of_nonneg_left hSle hgap.le
      _ ≤ _ := (mul_le_mul_of_nonneg_right hGapRate hS.le).trans_eq (by ring)
  have hFErr : |f-(Real.sqrt a)^3*plateau| ≤ L*|b-a| := by
    have hBoundModel := scaled_profile_at_face_linear hH hD hG hk hb₀ hb₁
      (hbErr.le.trans ((min_le_right ..).trans (min_le_right ..)))
    rw [scaled_profile_at_face_range hH hD hG hb₀ hb₁] at hBoundModel
    exact hBoundModel
  calc
    _ ≤ |V-f|+|f-(Real.sqrt a)^3*plateau| := by
      rw [show V-(Real.sqrt a)^3*plateau = (V-f)+(f-(Real.sqrt a)^3*plateau) by ring]
      exact abs_add_le ..
    _ ≤ Cprofile*S₀^3*(e₀+s)+L*|b-a| := add_le_add (hCompare hb₀ hb₁) hFErr
    _ ≤ M*e₀ := by
      have hscale : e₀+s ≤ (1+S*J₀)*e₀ := by nlinarith only [hsRate]
      have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS₀ hSle 3) hCprofile
      have hprod := mul_le_mul hpow hscale (by dsimp [s]; positivity) (by positivity)
      exact (add_le_add hprod (mul_le_mul_of_nonneg_left hbRate hL)).trans_eq
        (by dsimp [M]; ring)


end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.FaceMinimumChartVolume
