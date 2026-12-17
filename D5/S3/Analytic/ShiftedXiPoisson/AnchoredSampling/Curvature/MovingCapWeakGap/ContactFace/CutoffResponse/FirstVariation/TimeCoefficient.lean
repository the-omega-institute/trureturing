/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeCoefficient
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeCoefficient
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: The actual uniform signed-volume expansion with both coefficients evaluated. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeEnergy
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeMass
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TransverseCoefficient

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeCoefficient

noncomputable section

set_option maxHeartbeats 3000000

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeEnergy
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeMass

section

open Set Filter Real MeasureTheory
open scoped Topology ContDiff symmDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap QuarticDepthInfima WeightedCappedLimit JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactSignedDensity MovingCapWeakGap.ContactBranchDisagreementVolume MovingCapWeakGap.ContactSublevelVolume
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TransverseCoefficient


private theorem cutoff_contact_curve_slope
    {rho k : ℝ} {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hW₀ : W 0 = k) (hW : DifferentiableAt ℝ W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0)
    (hRootW : ∀ᶠ t in 𝓝 0, (x (t,W t)).2 = (x (t,W t)).1) :
    let α := 7*anchorScaleCoefficient rho 1-rho*deriv (fun y => anchorScaleCoefficient y 1) rho
    let γ := 2*leadingGap rho 1-rho*deriv (fun y => leadingGap y 1) rho
    let D := radialCoefficient rho rho 1
    deriv W 0 = (k^2*α+γ/k^3)/(2*D)-k^2 := by
  intro α γ D
  have hxLine := (stationary_contact_germ hRoot hk hx₀ hx.continuousAt hStat).2
  let d (p : ℝ × ℝ) := (x p).2-(x p).1
  let L := fderiv ℝ d (0,k)
  let s := (k^2*α+γ/k^3)/(2*D)
  have hd : HasFDerivAt d L (0,k) :=
    ((hx.snd.sub hx.fst).differentiableAt (by norm_num)).hasFDerivAt
  have ht := (stationary_branch_time_jet hRoot hk hx₀ hx.continuousAt hStat).self_of_nhds
  have ht₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 ht
  have ht₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 ht
  have hT : L (1,0) = -s+k*k := by
    have hl : HasDerivAt (fun t : ℝ => (t,k)) (1,0) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 k)
    have hh := (hd.comp_hasDerivAt_of_eq 0 hl rfl).unique (ht₂.sub ht₁)
    change L (1,0) = -(k^2*α+γ/k^3)/(2*D)-(-k*k) at hh
    rw [hh]
    unfold s
    ring
  have hP : HasDerivAt (fun w => d (0,w)) 1 k := by
    apply ((hasDerivAt_id k).sub_const k).congr_of_eventuallyEq
    filter_upwards [hxLine] with w hw
    simp [d,hw]
  have hV : L (0,1) = 1 := by
    have hl : HasDerivAt (fun w : ℝ => ((0:ℝ),w)) (0,1) k :=
      (hasDerivAt_const k (0:ℝ)).prodMk (hasDerivAt_id k)
    exact (hd.comp_hasDerivAt_of_eq k hl rfl).unique hP
  have hWpath : HasDerivAt (fun t : ℝ => (t,W t)) (1,deriv W 0) 0 :=
    (hasDerivAt_id 0).prodMk hW.hasDerivAt
  have hZero : HasDerivAt (fun t => d (t,W t)) 0 0 :=
    (hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq
      (hRootW.mono fun t ht => sub_eq_zero.mpr ht)
  have hp := (hd.comp_hasDerivAt_of_eq 0 hWpath (by simp [hW₀])).unique hZero
  have hSplit : ((1,deriv W 0) : ℝ × ℝ) = ((1,0) : ℝ × ℝ) + (deriv W 0) • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  rw [hSplit,map_add,map_smul,hT,hV,smul_eq_mul,mul_one] at hp
  change deriv W 0 = s-k^2
  linarith only [hp]

theorem actual_time_cutoff_coefficient
    {rho k S : ℝ} {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ} {τ : ℝ × ℝ → ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 1 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContinuousAt x (0,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0)
    (hτSmooth : ContDiffAt ℝ 1 τ (0,k))
    (hτ : ∀ᶠ p in 𝓝 (0,k), p.2 ≠ W p.1 → ((x p).2-(x p).1)/(p.2-W p.1) = τ p) :
    let A := anchorScaleCoefficient rho 1
    let H := 5*A
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    √a < S →
    let α := 7*A-rho*deriv (fun y => anchorScaleCoefficient y 1) rho
    let γ := 2*leadingGap rho 1-rho*deriv (fun y => leadingGap y 1) rho
    let E₁₂ := k*α-3*γ/(2*k^4)
    let u := D/(H+D)
    let G := jointSeparation rho (0,k,k)
    let face (z : (ℝ × ℝ) × ℝ) :=
      energyAverage rho ((z.1.1,z.1.2,x z.1),z.1.2-W z.1.1,(z.2,z.2-τ z.1))
    let Bf := (fderiv ℝ face ((0,k),u)).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)
    let M := actualPolarMass rho S W x
    fderiv ℝ M ((0,k),a) ((1,0), Bf (1,0)) =
      (32*k*(√a)^3/(3*G*√H))*(4*k-3*E₁₂/(H+D)+2*(deriv W 0)*u^2/k) := by
  intro A H D a hS α γ E₁₂ u G face Bf M
  have hx := (stationary_contact_germ hRoot hk hx₀ hx hStat).1
  obtain ⟨hRho,hA,_,hD,hk₀,_⟩ := moving_stationary_branch hRoot hk
  have hH : 0 < H := mul_pos (by norm_num) hA
  have hx₁ : ContDiffAt ℝ 1 x (0,k) := hx.of_le (by norm_num)
  have hτ₀ := contact_ratio_at_zero hW₀ hτSmooth.continuousAt
    (stationary_contact_germ hRoot hk hx₀ hx.continuousAt hStat).2 hτ
  let q₀ : ℝ × ℝ := (u,u-1)
  let chart (z : (ℝ × ℝ) × ℝ) : ChartParameter :=
    ((z.1.1,z.1.2,x z.1),z.1.2-W z.1.1,(z.2,z.2-τ z.1))
  have hC₀ : chart ((0,k),u) = ((0,k,k,k),0,q₀) := by
    simp [chart,hx₀,hW₀,hτ₀,q₀]
  have hChart : ContDiffAt ℝ 1 chart ((0,k),u) := by
    have hF : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × ℝ => z.1) ((0,k),u) := by fun_prop
    have hT : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × ℝ => z.1.1) ((0,k),u) := by fun_prop
    have hx' := hx₁.comp ((0,k),u) hF
    have hW' := hW.comp ((0,k),u) hT
    have hτ' := hτSmooth.comp ((0,k),u) hF
    unfold chart
    fun_prop (disch := assumption)
  have hSmooth : ContDiffAt ℝ 1 face ((0,k),u) := by
    change ContDiffAt ℝ 1 (energyAverage rho ∘ chart) ((0,k),u)
    have hf : ContDiffAt ℝ 1 (energyAverage rho) (chart ((0,k),u)) := by
      rw [hC₀]
      exact actual_energy_has_smooth_hessian_average hRho hk₀.ne' q₀
    exact hf.comp _ hChart
  let b' := 7*k*a - (2*k*α-3*γ/k^4)*u*(1-u) + (4/3)*H*(deriv W 0)*u^3/k + 2*k*a
  have hFace := actual_cutoff_face_level_time_jet hRoot hk hW₀ hW hx₀ hx.continuousAt hStat hτSmooth hτ
  have hAxis : HasDerivAt (fun t : ℝ => ((t,k),u)) ((1,0),0) 0 :=
    ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 k)).prodMk (hasDerivAt_const 0 u)
  have hBf : Bf (1,0) = b' :=
    (hSmooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hAxis rfl |>.unique hFace
  let path (t : ℝ) : LevelParameter := ((t,k),a+b'*t)
  have hPath : HasDerivAt path ((1,0),b') 0 :=
    ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 k)).prodMk (by
      simpa using (((hasDerivAt_id (0:ℝ)).const_mul b').const_add a))
  have hAt : ((0,k),a) = path 0 := by simp [path]
  have hM := (actual_fixed_interval_polar_mass_hasFDerivAt hRoot hk hW₀ hW hx₀ hx₁ hS).2.2.2.2
  have h := hM.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hPath hAt
  have hExact := actual_time_mass_jet (b' := b') hRoot hk hW₀ hW hx₀ hx.continuousAt hStat hS
  have hEq : fderiv ℝ M ((0,k),a) ((1,0), b') =
      (k+3*(b'-7*k*a)/(2*a))*(32*k*(√a)^3/(3*G*√H)) := h.unique hExact
  rw [hBf,hEq]
  have ha : 0 < a := by unfold a; positivity
  have hu : 0 < u := by unfold u; positivity
  have hAu : a = H*u := by unfold a u; ring
  have hComp : 1-u = H/(H+D) := by
    apply (eq_div_iff (add_pos hH hD).ne').2
    unfold u
    rw [sub_mul,one_mul,div_mul_cancel₀ _ (add_pos hH hD).ne']
    ring
  have hCross : u*(1-u)/a = 1/(H+D) := by
    rw [hAu,hComp]
    field_simp [hH.ne',hu.ne',(add_pos hH hD).ne']
  have hCubic : H*u^3/a = u^2 := by
    unfold u a
    field_simp [hH.ne',hD.ne',(add_pos hH hD).ne']
  have hMixed : 2*k*α-3*γ/k^4 = 2*E₁₂ := by unfold E₁₂; ring
  have hScalar : k+3*(b'-7*k*a)/(2*a) = 4*k-3*E₁₂/(H+D)+2*(deriv W 0)*u^2/k := by
    calc
      _ = 4*k-3*E₁₂*(u*(1-u)/a)+2*(deriv W 0)*(H*u^3/a)/k := by
        unfold b'
        rw [hMixed]
        field_simp [hk₀.ne',ha.ne']
        ring
      _ = _ := by rw [hCross,hCubic]; ring
  rw [hScalar]
  ring

end

section

open Set Filter Real MeasureTheory
open scoped Topology ContDiff symmDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap QuarticDepthInfima WeightedCappedLimit JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactSignedDensity MovingCapWeakGap.ContactBranchDisagreementVolume MovingCapWeakGap.ContactSublevelVolume
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TransverseCoefficient


theorem moving_cap_fixed_reference_closed_coefficients :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap, weight, depth, direction) := input
      lineHessian (normalizeCost 1 0 weight cap) depth direction
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H := 5 * anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    let G := jointSeparation rho (0,k,k)
    let energy (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p, p.1^5, y.1, y.2)
    let Q (p : ℝ × ℝ) := sInf (energy p '' cappedUnitDirections)
    ∃ (W : ℝ → ℝ) (R T : ℝ), W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 < R ∧ 0 < T ∧
      (∀ t w : ℝ, 0 < t → t < T → |w - k| < T →
        (∃ y ∈ cappedUnitDirections, energy (t, w) y = Q (t, w) ∧
          ∀ z ∈ cappedUnitDirections, energy (t, w) z = Q (t, w) →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ w ≤ W t)) ∧
        ∀ y ∈ cappedUnitDirections, energy (t, w) y = Q (t, w) → W t < w →
          let E (r : ℝ) := normalizedReferenceExcess rho w (t, scaledDepth t y.1, (r, r))
          ∃ m ∈ Ioo (k - R) (k + R), IsMinOn E (Icc (k - R) (k + R)) m ∧
            ∀ r ∈ Icc (k - R) (k + R), E r = E m → r = m) ∧
      ∃ (Wₛ : ℝ → ℝ) (x : ℝ × ℝ → ℝ × ℝ) (τ : ℝ × ℝ → ℝ),
        Wₛ 0 = k ∧ ContDiffAt ℝ 2 Wₛ 0 ∧ W =ᶠ[𝓝[>] 0] Wₛ ∧
        x (0,k) = (k,k) ∧ ContDiffAt ℝ 2 x (0,k) ∧
        (∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0) ∧
        τ (0,k) = 1 ∧ ContDiffAt ℝ 1 τ (0,k) ∧
        (∀ᶠ p in 𝓝 (0,k), p.2 ≠ Wₛ p.1 →
          ((x p).2-(x p).1)/(p.2-Wₛ p.1) = τ p) ∧
        let α := 7*anchorScaleCoefficient rho 1-rho*deriv (fun y => anchorScaleCoefficient y 1) rho
        let γ := 2*leadingGap rho 1-rho*deriv (fun y => leadingGap y 1) rho
        let E₁₂ := k*α-3*γ/(2*k^4)
        let contactSlope := (k^2*α+γ/k^3)/(2*D)-k^2
        let timeCoefficient := (32*k*(√a)^3/(3*G*√H))*
          (4*k-3*E₁₂/(H+D)+2*contactSlope*(D/(H+D))^2/k)
        HasDerivAt W contactSlope 0 ∧ HasDerivAt Wₛ contactSlope 0 ∧
        ∀ L ε : ℝ, 0 < L → 0 < ε → ∃ δ > 0, δ ≤ T ∧
          ∀ t w : ℝ, 0 < t → t < δ → |w-k| < δ → W t < w →
          ∀ y ∈ cappedUnitDirections, energy (t,w) y = Q (t,w) →
            let x := scaledDepth t y.1
            let d := w-W t
            let E (r : ℝ) := normalizedReferenceExcess rho w (t,x,(r,r))
            ∀ m ∈ Icc (k-R) (k+R), IsMinOn E (Icc (k-R) (k+R)) m →
              ∀ ell ∈ Icc (-L) L,
                let gate := contactSamples (energy (t,w)) y.2 (Q (t,w)+t^2*E m+t^4*d^2*ell)
                let P := branchGate t (fun β => arcsin (t*β)) gate
                let N := branchGate t (fun β => π-arcsin (t*β)) gate
                let V := volume.real (P ∆ N)
                |V/(t*d^3)-32*k*(√a)^3/(3*G*√H)-timeCoefficient*t+2*(32*k*(√a)^3/(3*G*√H))*(D/(H+D))^2/k*(w-k)| ≤ ε*(t+|w-k|) := by
  intro readH rho hRoot k H D a G energy Q
  obtain ⟨W,R,T,hW₀,hW,hR,hT,hOpt,U,x,τ,hU₀,hU,hSame,hx₀,hx,hStat,hτ₀,hτ,hMatch,hVar⟩ :=
    moving_cap_fixed_reference_transverse_coefficient (rho := rho) hRoot
  refine ⟨W,R,T,hW₀,hW,hR,hT,hOpt,U,x,τ,hU₀,hU,hSame,hx₀,hx,hStat,hτ₀,hτ,hMatch,?_⟩
  intro α γ E₁₂ contactSlope timeCoefficient
  let face (z : (ℝ × ℝ) × ℝ) :=
          energyAverage rho ((z.1.1,z.1.2,x z.1),z.1.2-U z.1.1,(z.2,z.2-τ z.1))
  let Bf := (fderiv ℝ face ((0,k),D/(H+D))).comp
          (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)
  let M := actualPolarMass rho (√a+1) U x
  let A := (fderiv ℝ M ((0,k),a)).comp ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod Bf)

  have hS : √a < √a+1 := by linarith
  have hU₁ : ContDiffAt ℝ 1 U 0 := hU.of_le (by norm_num)
  have hx₁ : ContDiffAt ℝ 1 x (0,k) := hx.of_le (by norm_num)
  have hRootU := actual_cutoff_contact_root_of_ratio hU₀ hU₁.continuousAt hx₁ hτ hMatch
  have hU' : deriv U 0 = contactSlope :=
    cutoff_contact_curve_slope hRoot rfl hU₀ (hU₁.differentiableAt (by norm_num))
      hx₀ hx hStat hRootU
  have hCoeff : A (1,0) = timeCoefficient := by
    have h := actual_time_cutoff_coefficient hRoot (k := k) rfl hU₀ hU₁
      hx₀ hx.continuousAt hStat hτ hMatch hS
    change A (1,0) = (32*k*(√a)^3/(3*G*√H))*
      (4*k-3*E₁₂/(H+D)+2*(deriv U 0)*(D/(H+D))^2/k) at h
    rw [hU'] at h
    exact h
  have hUSlope : HasDerivAt U contactSlope 0 :=
    hU'.symm ▸ (hU₁.differentiableAt (by norm_num)).hasDerivAt
  have hWWithin : HasDerivWithinAt W contactSlope (Ioi 0) 0 :=
    hUSlope.hasDerivWithinAt.congr_of_eventuallyEq hSame (hW₀.trans hU₀.symm)
  have hWDifferentiable : DifferentiableAt ℝ W 0 := hW.differentiableAt (by norm_num)
  have hWDeriv : HasDerivAt W (deriv W 0) 0 := hWDifferentiable.hasDerivAt
  have hWSlope : deriv W 0 = contactSlope :=
    (hWDeriv.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
      (hWWithin.derivWithin (uniqueDiffWithinAt_Ioi 0))
  refine ⟨hWSlope ▸ hWDeriv, hUSlope, ?_⟩
  intro L ε hL hε
  obtain ⟨δ,hδ,hδT,hBound⟩ := hVar L ε hL hε
  refine ⟨δ,hδ,hδT,?_⟩
  intro t w ht htδ hw hAbove y hy hEnergy depth d E m hm hMin ell hEll gate P N V
  have estimate := hBound t w ht htδ hw hAbove y hy hEnergy m hm hMin ell hEll
  change |V/(t*d^3)-32*k*(√a)^3/(3*G*√H)-A (1,0)*t+2*(32*k*(√a)^3/(3*G*√H))*(D/(H+D))^2/k*(w-k)| ≤
    ε*(t+|w-k|) at estimate
  rw [hCoeff] at estimate
  exact estimate

end

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeCoefficient
