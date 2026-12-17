/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TransverseCoefficient
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TransverseCoefficient
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Closed transverse coefficient in the actual uniform first variation. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TransverseMass
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SignedVolume

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TransverseCoefficient

noncomputable section

set_option maxHeartbeats 2500000

open Set Filter Real MeasureTheory
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactDeficit
open MovingCapWeakGap.ContactBranchDisagreementVolume MovingCapWeakGap.ContactBranchSmallExcess
open MovingCapWeakGap.ContactBranchVariableGeometry MovingCapWeakGap.ContactBranchJointGeometry
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.RadialSublevel D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.PolarMass
open Set MeasureTheory Real
open scoped ContDiff symmDiff Topology
open Filter
open FixedCapAnchorRadial FixedCapWeakGap QuarticDepthInfima WeightedCappedLimit
open JointDirectionReduction MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactSignedDensity MovingCapWeakGap.ContactBranchDisagreementVolume MovingCapWeakGap.ContactSublevelVolume
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SignedVolume
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TransverseData D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TransverseMass

private theorem transverse_face_volume_coefficient {H D k a C₀ : ℝ}
    (hk : k ≠ 0) (hH : H ≠ 0) (hu : D/(H+D) ≠ 0) (ha : a = H*(D/(H+D))) :
    let b := -(4/3)*H*(D/(H+D))^3/k
    (3*b/(2*a))*C₀ = -2*C₀*(D/(H+D))^2/k := by
  intro b
  dsimp [b]
  rw [ha]
  generalize D/(H+D) = u at *
  field_simp [hH,hu,hk]
  ring

theorem actual_transverse_cutoff_coefficient
    {rho k S : ℝ} {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ} {τ : ℝ × ℝ → ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 1 W 0)
    (hx : ContDiffAt ℝ 1 x (0,k)) (hxLine : ∀ᶠ w in 𝓝 k, x (0,w) = (k,w))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0)
    (hτ₀ : τ (0,k) = 1) (hτSmooth : ContDiffAt ℝ 1 τ (0,k))
    (hτ : ∀ᶠ p in 𝓝 (0,k), p.2 ≠ W p.1 → ((x p).2-(x p).1)/(p.2-W p.1) = τ p) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    √a < S →
    let u := D/(H+D)
    let G := jointSeparation rho (0,k,k)
    let face (z : (ℝ × ℝ) × ℝ) :=
      energyAverage rho ((z.1.1,z.1.2,x z.1),z.1.2-W z.1.1,(z.2,z.2-τ z.1))
    let Bf := (fderiv ℝ face ((0,k),u)).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)
    let M := actualPolarMass rho S W x
    fderiv ℝ M ((0,k),a) ((0,1), Bf (0,1)) =
      -2*(32*k*(√a)^3/(3*G*√H))*u^2/k := by
  intro H D a hS u G face Bf M
  obtain ⟨hRho,hA,_,hD,hk₀,_⟩ := moving_stationary_branch hRoot hk
  have hH : 0 < H := mul_pos (by norm_num) hA
  have hu : 0 < u := by dsimp [u]; positivity
  let q₀ : ℝ × ℝ := (u,u-1)
  let chart (z : (ℝ × ℝ) × ℝ) : ChartParameter :=
    ((z.1.1,z.1.2,x z.1),z.1.2-W z.1.1,(z.2,z.2-τ z.1))
  have hx₀ := hxLine.self_of_nhds
  have hC₀ : chart ((0,k),u) = ((0,k,k,k),0,q₀) := by
    simp [chart,hx₀,hW₀,hτ₀,q₀]
  have hChart : ContDiffAt ℝ 1 chart ((0,k),u) := by
    have hF : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × ℝ => z.1) ((0,k),u) := by fun_prop
    have hT : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × ℝ => z.1.1) ((0,k),u) := by fun_prop
    have hx' := hx.comp ((0,k),u) hF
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
  let b' := -(4/3)*H*u^3/k
  have hFace := transverse_face_level_jet hRoot hk hW₀ hxLine hStat hτ₀ hτ
  have hAxis : HasDerivAt (fun w : ℝ => (((0:ℝ),w),u)) ((0,1),0) k :=
    ((hasDerivAt_const k (0:ℝ)).prodMk (hasDerivAt_id k)).prodMk (hasDerivAt_const k u)
  have hBf : Bf (0,1) = b' :=
    (hSmooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq k hAxis rfl |>.unique hFace
  let path (w : ℝ) : LevelParameter := ((0,w),a+b'*(w-k))
  have hPath : HasDerivAt path ((0,1),b') k :=
    ((hasDerivAt_const k (0:ℝ)).prodMk (hasDerivAt_id k)).prodMk (by
      simpa using ((((hasDerivAt_id k).sub_const k).const_mul b').const_add a))
  have hAt : ((0,k),a) = path k := by simp [path]
  have hM := (actual_fixed_interval_polar_mass_hasFDerivAt hRoot hk hW₀ hW hx₀ hx hS).2.2.2.2
  have h := hM.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq k hPath hAt
  have hExact := actual_transverse_mass_jet (b' := b') hRoot hk hW₀ hW hx hxLine hStat hS
  have hEq : fderiv ℝ M ((0,k),a) ((0,1), b') = (3*b'/(2*a))*(32*k*(√a)^3/(3*G*√H)) :=
    h.unique hExact
  rw [hBf,hEq]
  exact transverse_face_volume_coefficient hk₀.ne' hH.ne' hu.ne' (by dsimp [a,u]; ring)

theorem moving_cap_fixed_reference_transverse_coefficient :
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
        let face (z : (ℝ × ℝ) × ℝ) :=
          energyAverage rho ((z.1.1,z.1.2,x z.1),z.1.2-Wₛ z.1.1,(z.2,z.2-τ z.1))
        let Bf := (fderiv ℝ face ((0,k),D/(H+D))).comp
          (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)
        let M := actualPolarMass rho (√a+1) Wₛ x
        let A := (fderiv ℝ M ((0,k),a)).comp ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod Bf)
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
                |V/(t*d^3)-32*k*(√a)^3/(3*G*√H)-A (1,0)*t+2*(32*k*(√a)^3/(3*G*√H))*(D/(H+D))^2/k*(w-k)| ≤ ε*(t+|w-k|) := by
  intro readH rho hRoot k H D a G energy Q
  obtain ⟨W,R,T,hW₀,hW,hR,hT,hOpt,U,x,τ,hU₀,hU,hSame,hx₀,hx,hStat,hτ₀,hτ,hMatch,hVar⟩ :=
    moving_cap_fixed_reference_first_variation hRoot
  refine ⟨W,R,T,hW₀,hW,hR,hT,hOpt,U,x,τ,hU₀,hU,hSame,hx₀,hx,hStat,hτ₀,hτ,hMatch,?_⟩
  intro face Bf M A
  obtain ⟨_,_,_,_,_,_,_,_,branch,_,_,_,hUnique,hZero⟩ :=
    moving_stationary_branch (k := k) hRoot rfl
  have near : Tendsto (fun p : ℝ × ℝ => (p,x p)) (𝓝 (0,k)) (𝓝 ((0,k),(k,k))) := by
    rw [← hx₀]
    exact tendsto_id.prodMk_nhds hx.continuousAt.tendsto
  have hxEq : x =ᶠ[𝓝 (0,k)] branch := by
    filter_upwards [near.eventually hUnique,hStat] with p hu hstat
    exact (hu.mp hstat).symm
  have line : Tendsto (fun w : ℝ => ((0:ℝ),w)) (𝓝 k) (𝓝 (0,k)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hxLine : ∀ᶠ w in 𝓝 k, x (0,w) = (k,w) := by
    filter_upwards [line.eventually hxEq,hZero] with w hxw hw
    exact hxw.trans hw
  have hS : √a < √a+1 := by linarith
  have hCoeff : A (0,1) = -2*(32*k*(√a)^3/(3*G*√H))*(D/(H+D))^2/k :=
    actual_transverse_cutoff_coefficient hRoot (k := k) rfl hU₀
      (hU.of_le (by simp)) (hx.of_le (by simp)) hxLine hStat hτ₀ hτ hMatch hS
  intro L ε hL hε
  obtain ⟨δ,hδ,hδT,hBound⟩ := hVar L ε hL hε
  refine ⟨δ,hδ,hδT,?_⟩
  intro t w ht htδ hw hAbove y hy hEnergy depth d E m hm hMin ell hEll gate P N V
  have estimate := hBound t w ht htδ hw hAbove y hy hEnergy m hm hMin ell hEll
  change |V/(t*d^3)-32*k*(√a)^3/(3*G*√H)-A (1,0)*t-A (0,1)*(w-k)| ≤
    ε*(t+|w-k|) at estimate
  rw [hCoeff] at estimate
  convert estimate using 3 <;> ring


end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TransverseCoefficient
