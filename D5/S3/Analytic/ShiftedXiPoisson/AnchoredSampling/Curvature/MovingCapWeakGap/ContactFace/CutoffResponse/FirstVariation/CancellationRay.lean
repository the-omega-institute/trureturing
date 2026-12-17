/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/CancellationRay
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/CancellationRay
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Strict signed-volume comparisons and the unique cancelling ray above contact. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeCoefficient
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.CancellationRay

open Set Filter Real MeasureTheory
open scoped Topology ContDiff symmDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap QuarticDepthInfima WeightedCappedLimit JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactSignedDensity MovingCapWeakGap.ContactBranchDisagreementVolume
open MovingCapWeakGap.ContactSublevelVolume
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeCoefficient

set_option maxHeartbeats 2000000

private theorem rational_bounds {r : ℝ} (hr : r ∈ Icc 0.82224 0.82225) :
    let aNum := 30*r^2-33*r+36
    let bNum := r^2-2*r+4
    let bDen := 4*(2-r)*(1-r)
    let A := aNum/(1-r)
    let b := bNum/bDen
    let D := r*(76-106*r+72*r^2)/(4*(1-r)^2)
    let alpha := 7*A-r*((60*r-33)/(1-r)+aNum/(1-r)^2)
    let gamma := 2*b-r*(((2*r-2)*bDen-bNum*4*(2*r-3))/bDen^2)
    let normal := 4-3*(alpha-A*gamma/b)/(5*A+D)
    let total := normal+((alpha+2*A*gamma/(3*b))/D-2)*(D/(5*A+D))^2
    (3/2 < total ∧ total < 38/25) ∧ 0 < normal := by
  intro aNum bNum bDen A b D alpha gamma normal total
  let U := 20*aNum*(1-r)+r*(76-106*r+72*r^2)
  let P := r*(76-106*r+72*r^2)
  let K := bNum*(2-r)*(1-r)
  let G := 2*K-r*(2*r-2)*(2-r)*(1-r)+r*(2*r-3)*bNum
  let X := (7*aNum-r*(60*r-33))*(1-r)-r*aNum
  let M := 4*U*K-12*(X*K-aNum*(1-r)*G)
  let fDen := 3*U^2*K
  let fNum := 3*U*M+P*(12*X*K+8*aNum*(1-r)*G-6*P*K)
  have hp : 0 < P := by dsimp [P]; dyadic_interval +kernel [prec := 32]
  have hu : 0 < U := by dsimp [U,aNum]; dyadic_interval +kernel [prec := 32]
  have hk : 0 < K := by dsimp [K,bNum]; dyadic_interval +kernel [prec := 32]
  have hb : 0 < bNum := by dsimp [bNum]; dyadic_interval +kernel [prec := 32]
  have hz : (0 : ℝ) < 1-r := by linarith [hr.2]
  have hy : (0 : ℝ) < 2-r := by linarith
  have hbd : 0 < bDen := by dsimp [bDen]; positivity
  have ha : 0 < aNum := by dsimp [aNum]; dyadic_interval +kernel [prec := 32]
  have hd : 0 < D := by change 0 < P/(4*(1-r)^2); positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hb' : 0 < b := by dsimp [b]; positivity
  have hn : 0 < 5*A+D := by positivity
  have hAlpha : alpha = X/(1-r)^2 := by
    dsimp only [alpha,A,X]
    field_simp [hz.ne']
    ring
  have hRatio : gamma/b = G/K := by
    dsimp only [gamma,b,bDen,G,K]
    field_simp [hz.ne',hy.ne',hb.ne']
    ring
  have hSum : 5*A+D = U/(4*(1-r)^2) := by
    dsimp only [A,D,U]
    field_simp [hz.ne']
    ring
  have hMixed : A*gamma/b = aNum*(1-r)*G/((1-r)^2*K) := by
    rw [mul_div_assoc,hRatio]
    dsimp only [A]
    field_simp [hz.ne',hk.ne']
  have hN : normal = M/(U*K) := by
    dsimp only [normal,M]
    rw [hAlpha,hMixed,hSum]
    field_simp [hz.ne',hk.ne',hu.ne']
    ring
  have hD : D = P/(4*(1-r)^2) := rfl
  have hF : total = fNum/fDen := by
    dsimp only [total,fNum,fDen]
    rw [hN,hAlpha,show 2*A*gamma/(3*b) = (2/3)*(A*gamma/b) by
      field_simp [hb'.ne'],hMixed,hSum,hD]
    field_simp [hz.ne',hk.ne',hu.ne',hp.ne']
    ring
  have hLo : 3*fDen < 2*fNum := by
    dsimp [fDen,fNum,M,U,P,K,G,X,aNum,bNum]
    dyadic_interval +kernel [prec := 32]
  have hHi : 25*fNum < 38*fDen := by
    dsimp [fDen,fNum,M,U,P,K,G,X,aNum,bNum]
    dyadic_interval +kernel [prec := 32]
  have hM : 0 < M := by dsimp [M,U,P,K,G,X,aNum,bNum]; dyadic_interval +kernel [prec := 32]
  have hFden : 0 < fDen := by dsimp [fDen]; positivity
  rw [hN,hF]
  refine ⟨⟨(lt_div_iff₀ hFden).2 ?_, (div_lt_iff₀ hFden).2 ?_⟩, by positivity⟩
  · linarith only [hLo]
  · linarith only [hHi]

private theorem scale_deriv {r : ℝ} (hr : r < 1) :
    deriv (fun y => anchorScaleCoefficient y 1) r =
      (60*r-33)/(1-r)+(30*r^2-33*r+36)/(1-r)^2 := by
  have hd : HasDerivAt (fun y : ℝ => (1-y)) (-1) r := (hasDerivAt_id r).const_sub 1
  have hp : HasDerivAt (fun y : ℝ => 30*y^2-33*y+36) (30*(2*r)-33*1) r := by
    simpa using ((((hasDerivAt_id r).pow 2).const_mul 30).sub
      ((hasDerivAt_id r).const_mul 33)).add_const 36
  have hquot := (hp.div hd (sub_pos.mpr hr).ne').deriv
  rw [show (fun y => anchorScaleCoefficient y 1) =
      (fun y : ℝ => (30*y^2-33*y+36)/(1-y)) by
    funext y
    simp [anchorScaleCoefficient]]
  change deriv (fun y : ℝ => (30*y^2-33*y+36)/(1-y)) r = _ at hquot
  rw [hquot]
  field_simp [(sub_pos.mpr hr).ne']
  ring

private theorem gap_deriv {r : ℝ} (hr : r < 1) :
    deriv (fun y => leadingGap y 1) r =
      ((2*r-2)*(4*(2-r)*(1-r))-(r^2-2*r+4)*4*(2*r-3))/(4*(2-r)*(1-r))^2 := by
  have h2 : 0 < 2-r := by linarith
  have hd : HasDerivAt (fun y : ℝ => 4*(2-y)*(1-y)) (4*(2*r-3)) r := by
    have h := (((hasDerivAt_id r).const_sub 2).const_mul 4).mul
      ((hasDerivAt_id r).const_sub 1)
    change HasDerivAt (fun y : ℝ => 4*(2-y)*(1-y))
      (4*(-1)*(1-r)+(4*(2-r))*(-1)) r at h
    convert h using 1
    ring
  have hp : HasDerivAt (fun y : ℝ => y^2-2*y+4) (2*r-2) r := by
    simpa using ((((hasDerivAt_id r).pow 2).sub
      ((hasDerivAt_id r).const_mul 2)).add_const 4)
  have hden : 0 < 4*(2-r)*(1-r) := by positivity
  rw [show (fun y => leadingGap y 1) = (fun y : ℝ => (y^2-2*y+4)/(4*(2-y)*(1-y))) by
    funext y
    simp [leadingGap]]
  have hquot := (hp.div hd hden.ne').deriv
  change deriv (fun y : ℝ => (y^2-2*y+4)/(4*(2-y)*(1-y))) r = _ at hquot
  rw [hquot]
  ring

private theorem radial_value {r : ℝ} (hr : r ∈ Ioo 0 1)
    (hp : anchorRadialNumerator r = 0) :
    radialCoefficient r r 1 = r*(76-106*r+72*r^2)/(4*(1-r)^2) := by
  have hp' : anchorRadialNumerator (r*1) = 0 := by simpa using hp
  have hlimit := (critical_radial_quadratic_coefficient (m := 1) hr.1 zero_lt_one
    (by simpa using hr.2) hp').2
  have hcont : ContinuousAt (radialCoefficient r r) 1 := by
    unfold radialCoefficient U
    fun_prop (disch := simp [hr.1.ne', (sub_pos.mpr hr.2).ne'])
  exact tendsto_nhds_unique hcont.tendsto (by simpa using hlimit)

private theorem normalized_time_coefficient_bounds {r : ℝ} (hp : anchorRadialNumerator r = 0) :
    let A := anchorScaleCoefficient r 1
    let b := leadingGap r 1
    let D := radialCoefficient r r 1
    let alpha := 7*A-r*deriv (fun y => anchorScaleCoefficient y 1) r
    let gamma := 2*b-r*deriv (fun y => leadingGap y 1) r
    let normal := 4-3*(alpha-A*gamma/b)/(5*A+D)
    let total := normal+((alpha+2*A*gamma/(3*b))/D-2)*(D/(5*A+D))^2
    (3/2 < total ∧ total < 38/25) ∧ 0 < normal := by
  obtain ⟨p, hpBracket, _, hUnique, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hr : r ∈ Icc 0.82224 0.82225 := by
    rw [hUnique r hp]
    constructor
    · exact (by norm_num : (0.82224 : ℝ) ≤ 82224/100000).trans hpBracket.1.le
    · exact hpBracket.2.le.trans (by norm_num)
  have hUnit : r ∈ Ioo 0 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  dsimp only
  rw [scale_deriv hUnit.2, gap_deriv hUnit.2, radial_value hUnit hp]
  simpa only [anchorScaleCoefficient, leadingGap, mul_one, one_pow, mul_assoc, one_mul]
    using rational_bounds hr


private theorem cutoff_coefficient_signs {rho k C₀ : ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hC : 0 < C₀) :
    let A := anchorScaleCoefficient rho 1
    let b := leadingGap rho 1
    let D := radialCoefficient rho rho 1
    let alpha := 7*A-rho*deriv (fun y => anchorScaleCoefficient y 1) rho
    let gamma := 2*b-rho*deriv (fun y => leadingGap y 1) rho
    let H := 5*A
    let u := D/(H+D)
    let E := k*alpha-3*gamma/(2*k^4)
    let s := (k^2*alpha+gamma/k^3)/(2*D)-k^2
    let At := C₀*(4*k-3*E/(H+D)+2*s*u^2/k)
    let Aw := -2*C₀*u^2/k
    let slope := At/(-Aw)
    (3/2 < At/(C₀*k) ∧ At/(C₀*k) < 38/25) ∧ Aw < 0 ∧
      s < slope ∧ ∀ lambda : ℝ, At+lambda*Aw = 0 ↔ lambda = slope := by
  intro A b D alpha gamma H u E s At Aw slope
  obtain ⟨_, hA, hb, hD, hk₀, hBal, _⟩ := moving_stationary_branch hRoot hk
  have hDen : 0 < H+D := by dsimp [H]; positivity
  have hu : 0 < u := div_pos hD hDen
  have hK : k ≠ 0 := hk₀.ne'
  have hInv : 1/k^5 = 2*A/(3*b) := by
    have hb₀ : b ≠ 0 := hb.ne'
    exact (div_eq_div_iff (pow_ne_zero 5 hK) (mul_ne_zero (by norm_num) hb₀)).2
      (by simpa only [one_mul] using hBal.symm)
  have hCross : E/k = alpha-A*gamma/b := by
    calc
      E/k = alpha-(3*gamma/2)*(1/k^5) := by dsimp [E]; field_simp [hK]
      _ = alpha-A*gamma/b := by rw [hInv]; ring
  have hSlope : 2*s/k^2 = (alpha+2*A*gamma/(3*b))/D-2 := by
    calc
      2*s/k^2 = (alpha+gamma*(1/k^5))/D-2 := by dsimp [s]; field_simp [hK,hD.ne']
      _ = _ := by rw [hInv]; ring
  let normal := 4-3*(alpha-A*gamma/b)/(H+D)
  have hAt : At/(C₀*k) = normal+(2*s/k^2)*u^2 := by
    dsimp only [At,normal]
    rw [← hCross]
    field_simp [hK,hC.ne',hDen.ne']
  obtain ⟨hBounds, hNormal⟩ := normalized_time_coefficient_bounds hRoot
  change 0 < normal at hNormal
  have hAtBounds : 3/2 < At/(C₀*k) ∧ At/(C₀*k) < 38/25 := by
    rw [hAt,hSlope]
    exact hBounds
  have hAw : Aw < 0 := by
    dsimp only [Aw]
    rw [show -2*C₀*u^2/k = -(2*C₀*u^2/k) by ring]
    exact neg_lt_zero.mpr (by positivity)
  have hCombined : At+s*Aw = C₀*k*normal := by
    dsimp only [At,Aw,normal]
    rw [← hCross]
    field_simp [hK,hDen.ne']
    ring
  refine ⟨hAtBounds,hAw,?_,?_⟩
  · apply (lt_div_iff₀ (neg_pos.mpr hAw)).2
    have hp : 0 < C₀*k*normal := by positivity
    rw [← hCombined] at hp
    linarith only [hp]
  · intro lambda
    have hEq : At = slope*(-Aw) := by
      dsimp only [slope]
      rw [div_mul_cancel₀ _ (neg_ne_zero.mpr hAw.ne)]
    rw [hEq]
    constructor
    · intro h
      exact (mul_eq_zero.mp (show (lambda-slope)*Aw=0 by linear_combination h)).resolve_right hAw.ne
        |> sub_eq_zero.mp
    · rintro rfl
      ring

private theorem ray_above_contact {W : ℝ → ℝ} {k s direction : ℝ}
    (hW₀ : W 0 = k) (hW : HasDerivAt W s 0) (hSlope : s < direction) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), W t < k+direction*t := by
  filter_upwards [hW.tendsto_slope_zero_right.eventually_lt_const hSlope,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht hpos
  change 0 < t at hpos
  have hquot : (W t-k)/t < direction := by
    simpa only [zero_add,hW₀,smul_eq_mul,div_eq_mul_inv,mul_comm] using ht
  have h := (div_lt_iff₀ hpos).mp hquot
  linarith only [h]

theorem moving_cap_fixed_reference_cancellation_ray :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap, weight, depth, direction) := input
      lineHessian (normalizeCost 1 0 weight cap) depth direction
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H := 5 * anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let c := 32*k*(√(H*D/(H+D)))^3/(3*jointSeparation rho (0,k,k)*√H)
    let energy (t w : ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho (t,w),t^5,y.1,y.2)
    let Q (t w : ℝ) := sInf (energy t w '' cappedUnitDirections)
    ∃ (W : ℝ → ℝ) (r T : ℝ), W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 < r ∧ 0 < T ∧
      (∀ t w : ℝ, 0 < t → t < T → |w-k| < T →
        ∃ y ∈ cappedUnitDirections, energy t w y = Q t w ∧
          ∀ z ∈ cappedUnitDirections, energy t w z = Q t w →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ w ≤ W t)) ∧
      (∀ t w : ℝ, 0 < t → t < T → |w-k| < T → W t < w →
        ∀ y ∈ cappedUnitDirections, energy t w y = Q t w →
          let E (m : ℝ) := normalizedReferenceExcess rho w (t,scaledDepth t y.1,(m,m))
          ∃ m ∈ Ioo (k-r) (k+r), IsMinOn E (Icc (k-r) (k+r)) m ∧
            ∀ v ∈ Icc (k-r) (k+r), E v = E m → v = m) ∧
      let u := D/(H+D)
      let alpha := 7*anchorScaleCoefficient rho 1-rho*deriv (fun v => anchorScaleCoefficient v 1) rho
      let gamma := 2*leadingGap rho 1-rho*deriv (fun v => leadingGap v 1) rho
      let s := (k^2*alpha+gamma/k^3)/(2*D)-k^2
      let At := c*(4*k-3*(k*alpha-3*gamma/(2*k^4))/(H+D)+2*s*u^2/k)
      let Aw := -2*c*u^2/k
      let cancellation := At/(-Aw)
      (3/2 < At/(c*k) ∧ At/(c*k) < 38/25) ∧ Aw < 0 ∧
        HasDerivAt W s 0 ∧ s < cancellation ∧
        ∀ (slope L ε : ℝ), s < slope → 0 < L → 0 < ε →
          ∀ᶠ t in 𝓝[>] (0 : ℝ),
          let w := k+slope*t
          W t < w ∧
          ∀ y ∈ cappedUnitDirections, energy t w y = Q t w →
            let E (m : ℝ) := normalizedReferenceExcess rho w (t,scaledDepth t y.1,(m,m))
            ∀ m ∈ Icc (k-r) (k+r), IsMinOn E (Icc (k-r) (k+r)) m →
            ∀ ell ∈ Icc (-L) L,
              let d := w-W t
              let gate := contactSamples (energy t w) y.2 (Q t w+t^2*E m+t^4*d^2*ell)
              let volumeAt := volume.real
                (branchGate t (fun u => arcsin (t*u)) gate ∆
                  branchGate t (fun u => π-arcsin (t*u)) gate)/(t*d^3)
              (slope < cancellation → c < volumeAt) ∧
              (cancellation < slope → volumeAt < c) ∧
              (slope = cancellation → dist volumeAt c ≤ ε*t) := by
  intro readH rho hRadial k H D c energy Q
  obtain ⟨hRho,hA,_,hD,hk,_⟩ := moving_stationary_branch hRadial (k := k) rfl
  obtain ⟨_,_,hSep,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
  have hG : 0 < jointSeparation rho (0,k,k) := by simpa [movingCap] using hSep
  have hH : 0 < H := mul_pos (by norm_num) hA
  have hc : 0 < c := by dsimp only [c]; positivity
  obtain ⟨W,r,T,hW₀,hW,hr,hT,hOpt,_,_,_,_,_,_,_,_,_,_,_,_,hSlope,_,hVar⟩ :=
    moving_cap_fixed_reference_closed_coefficients (rho := rho) hRadial
  refine ⟨W,r,T,hW₀,hW,hr,hT,?_,?_,?_⟩
  · intro t w ht htT hw
    exact (hOpt t w ht htT hw).1
  · intro t w ht htT hw hAbove y hy hQ E
    exact (hOpt t w ht htT hw).2 y hy hQ hAbove
  intro u alpha gamma s At Aw cancellation
  obtain ⟨hAt,hAw,hCancel,hZero⟩ := cutoff_coefficient_signs hRadial (k := k) rfl hc
  refine ⟨hAt,hAw,hSlope,hCancel,?_⟩
  intro slope L ε hs hL hε
  let response := At+slope*Aw
  let tolerance := if response = 0 then ε else |response|/2
  have hTolerance : 0 < tolerance := by
    dsimp [tolerance]
    split
    · exact hε
    · positivity
  have hDen : 0 < 1+|slope| := by positivity
  obtain ⟨δ,hδ,_,hBounds⟩ := hVar L (tolerance/(1+|slope|)) hL (div_pos hTolerance hDen)
  have hNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < δ/(1+|slope|) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hδ hDen))
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hNear,
    ray_above_contact hW₀ hSlope hs] with t htPos htNear hAbove
  change 0 < t at htPos
  intro w
  refine ⟨hAbove,?_⟩
  have hSmall := (lt_div_iff₀ hDen).mp htNear
  have hSmallT : t < δ := by nlinarith [mul_nonneg htPos.le (abs_nonneg slope)]
  have hw : w-k = slope*t := by dsimp only [w]; ring
  have hSmallW : |w-k| < δ := by rw [hw,abs_mul,abs_of_pos htPos]; nlinarith
  intro y hy hQ E m hm hMin ell hell d gate volumeAt
  have hApprox := hBounds t w htPos hSmallT hSmallW hAbove y hy hQ m hm hMin ell hell
  change |volumeAt-c-At*t+2*c*u^2/k*(w-k)| ≤ tolerance/(1+|slope|)*(t+|w-k|) at hApprox
  rw [hw,abs_mul,abs_of_pos htPos,show t+|slope| * t = (1+|slope|)*t by ring,
    ← mul_assoc (tolerance/(1+|slope|)) (1+|slope|) t,
    div_mul_cancel₀ _ hDen.ne'] at hApprox
  have hBound : |volumeAt-(c+response*t)| ≤ tolerance*t := by
    rw [show volumeAt-(c+response*t) = volumeAt-c-At*t+2*c*u^2/k*(slope*t) by
      dsimp only [response,Aw]; ring]
    exact hApprox
  have hAt' : At = cancellation*(-Aw) := (div_mul_cancel₀ _ (neg_ne_zero.mpr hAw.ne)).symm
  have hResponse : response = (cancellation-slope)*(-Aw) := by dsimp only [response]; rw [hAt']; ring
  refine ⟨?_,?_,?_⟩
  · intro hlt
    have hpos : 0 < response := hResponse ▸ mul_pos (sub_pos.mpr hlt) (neg_pos.mpr hAw)
    have hTol : tolerance = response/2 := by simp [tolerance,hpos.ne',abs_of_pos hpos]
    have hBound := (abs_le.mp hBound).1
    rw [hTol] at hBound
    nlinarith [mul_pos hpos htPos]
  · intro hgt
    have hneg : response < 0 := hResponse ▸ mul_neg_of_neg_of_pos (sub_neg.mpr hgt) (neg_pos.mpr hAw)
    have hTol : tolerance = -response/2 := by simp [tolerance,hneg.ne,abs_of_neg hneg]
    have hBound := (abs_le.mp hBound).2
    rw [hTol] at hBound
    nlinarith [mul_neg_of_neg_of_pos hneg htPos]
  · intro heq
    have hR : response = 0 := (hZero slope).2 heq
    simpa [Real.dist_eq,tolerance,hR] using hBound

#print axioms moving_cap_fixed_reference_cancellation_ray

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.CancellationRay
