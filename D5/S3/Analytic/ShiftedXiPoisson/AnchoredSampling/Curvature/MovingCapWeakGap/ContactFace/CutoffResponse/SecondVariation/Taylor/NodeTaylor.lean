/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Taylor/NodeTaylor
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Source-matched Taylor coefficients of every polar cutoff and amplitude node. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.NodeArithmetic

open Filter Asymptotics
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchDisagreementVolume MovingCapWeakGap.ContactBranchJointGeometry
open MovingCapWeakGap.ContactBranchVariableGeometry
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass
open MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.PolarFactors

namespace NymanTaylor
noncomputable section

local notation "C" => MvPowerSeries.C
local notation "X" => MvPowerSeries.X

def contactLevel (rho : ℝ) : ℝ :=
  let H := 5*anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  H*D/(H+D)

def faceLevelSeries (rho k s slope : ℝ) : BiSeries :=
  C (contactLevel rho)+C (faceCoefficient rho k s slope 1 0)*X 0+
    C (faceValueQuadratic rho k s slope)*X 0^2

private theorem face_level_on_chart_taylor
    {rho k s slope : ℝ} {b : ℝ → ℝ}
    (hb : (fun t => b t-(contactLevel rho+faceCoefficient rho k s slope 1 0*t+
          faceValueQuadratic rho k s slope*t^2)) =o[𝓝 0] (fun t => t^2)) :
    HasTruncatedTaylor 2 (fun p => b (p 0)) (faceLevelSeries rho k s slope) := by
  let T : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hT : Tendsto T (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (T.continuous.continuousAt (x := 0)).tendsto
  have hScale : (fun z : Fin 2 → ℝ => (T z)^2) =O[𝓝 0] (fun z => ‖z‖^(2:ℕ)) :=
    (T.isBigO_id (𝓝 0)).norm_right.pow 2
  let P : BiPolynomial := MvPolynomial.C (contactLevel rho)+
    MvPolynomial.C (faceCoefficient rho k s slope 1 0)*MvPolynomial.X 0+
    MvPolynomial.C (faceValueQuadratic rho k s slope)*MvPolynomial.X 0^2
  have h : (fun p => b (p 0)-P.eval p) =o[𝓝 0] (fun p => ‖p‖^(2:ℕ)) := by
    simpa [P,T,Function.comp_def] using (hb.comp_tendsto hT).trans_isBigO hScale
  have hEq : (P : BiSeries) = faceLevelSeries rho k s slope := by
    change (MvPolynomial.coeToMvPowerSeries.algHom ℝ) P = _
    simp [P,faceLevelSeries]
  rw [← hEq]
  exact BiPolynomial.hasTruncatedTaylor h

def radialScalePolynomial (scale : ℝ) (p : BiPolynomial) : BiPolynomial :=
  MvPolynomial.bind₁ ![MvPolynomial.X 0,MvPolynomial.C scale*MvPolynomial.X 1] p

private def radiusScaling (scale : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (scale • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem radiusScaling_apply (scale : ℝ) (p : ℝ × ℝ) :
    radiusScaling scale p = (p.1,scale*p.2) := rfl

theorem scaled_radius_remainder {f : ℝ × ℝ → ℝ} {P : BiPolynomial} (w : ℝ)
    (h : (fun p => f p-P.eval (twoCoordinates p)) =o[𝓝 0] (fun p => ‖p‖^(2:ℕ))) :
    (fun p => f (p.1,w*p.2)-(radialScalePolynomial w P).eval (twoCoordinates p))
      =o[𝓝 0] (fun p => ‖p‖^(2:ℕ)) := by
  let L := radiusScaling w
  have hL : Tendsto L (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (L.continuous.continuousAt (x := 0)).tendsto
  have hScale := (L.isBigO_id (𝓝 0)).norm_norm.pow 2
  have hEval (p : ℝ × ℝ) : (radialScalePolynomial w P).eval (twoCoordinates p) =
      P.eval (twoCoordinates (L p)) := by
    let x := twoCoordinates p
    change (radialScalePolynomial w P).eval x = _
    unfold radialScalePolynomial MvPolynomial.eval
    rw [MvPolynomial.eval₂Hom_bind₁]
    have he : (fun i => MvPolynomial.eval x
      (![MvPolynomial.X 0,MvPolynomial.C w*MvPolynomial.X 1] i)) = twoCoordinates (L p) := by
      funext i
      fin_cases i <;> simp [x,twoCoordinates,L,radiusScaling_apply]
    change MvPolynomial.eval (fun i => MvPolynomial.eval x
      (![MvPolynomial.X 0,MvPolynomial.C w*MvPolynomial.X 1] i)) P = _
    rw [he]
    rfl
  simpa only [Function.comp_def,hEval,L,radiusScaling_apply] using (h.comp_tendsto hL).trans_isBigO hScale

def nodeCutoffSeries (rho k s slope θ β r : ℝ) : BiSeries :=
  let v := polarDirection rho θ
  let c := rayMixedPolynomial rho k s slope (r • v) v 0
  let g := raySeparationPolynomial rho k s slope (r • v) v 0
  polarCutoffSeries (rayEnergyPolynomial rho k s slope (r • v) v 0)
    (faceLevelSeries rho k s slope) (c.eval 0) (g.eval 0) β

def nodeWeightSeries (rho k s slope θ w r : ℝ) : BiSeries :=
  let v := polarDirection rho θ
  let base := (r*w) • v
  let c := radialScalePolynomial w (rayMixedPolynomial rho k s slope base v 0)
  let g := radialScalePolynomial w (raySeparationPolynomial rho k s slope base v 0)
  polarWeightSeries c g (g.eval 0) r
    (4*w/(√(5*anchorScaleCoefficient rho 1)*√(radialCoefficient rho rho 1)))

theorem polar_node_series_match_source
    {rho k s slope : ℝ} {W b : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹))
    (hx : ContDiffAt ℝ 2 x (0,k)) (hx₀ : x (0,k) = (k,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0)
    (hW : ContDiffAt ℝ 2 W 0) (hW' : HasDerivAt W s 0) (hW₀ : W 0 = k) (hSlope : slope ≠ s)
    (hContact : ∀ᶠ t in 𝓝 0, (x (t,W t)).2 = (x (t,W t)).1)
    (hb : ContDiffAt ℝ 2 b 0) (hb₀ : b 0 = contactLevel rho)
    (hbTaylor : (fun t => b t-(contactLevel rho+faceCoefficient rho k s slope 1 0*t+
      faceValueQuadratic rho k s slope*t^2)) =o[𝓝 0] (fun t => t^2))
    (θ β w r : ℝ) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let chart := polarChart (H := H) (D := D) W x
    let c := mixedAverage rho ∘ chart
    let g := capRotationSeparation rho ∘ fun u => sampleSegment (chart u,1)
    let U (u : PolarArguments) := √((g u)^2+4*(u.1.1.1.1)^4*(chart u).2.1^2*(c u)^2)
    let ray (p : ℝ × ℝ) : PolarArguments := ((((p.1,k+slope*p.1),b p.1),(θ,β)),p.2)
    let F (p : ℝ × ℝ) := energyAverage rho (chart (ray p)) -
      p.1^2*(2*(c (ray p))^2/(U (ray p)+g (ray p)))*(1-β^2)-b p.1
    let A (p : ℝ × ℝ) := 4*p.2^2*w*c (ray (p.1,p.2*w))/(√H*√D*U (ray (p.1,p.2*w)))
    let cutoff := (nodeCutoffSeries rho k s slope θ β r).truncTotal 3
    let weight := (nodeWeightSeries rho k s slope θ w r).truncTotal 3
    ContDiffAt ℝ 2 F (0,r) ∧ ContDiffAt ℝ 2 A (0,r) ∧
    ((fun p => F (p.1,r+p.2)-cutoff.eval (twoCoordinates p)) =o[𝓝 0] (fun p => ‖p‖^(2:ℕ))) ∧
    ((fun p => A (p.1,r+p.2)-weight.eval (twoCoordinates p)) =o[𝓝 0] (fun p => ‖p‖^(2:ℕ))) := by
  intro H D chart c g U ray F A cutoff weight
  let v := polarDirection rho θ
  let b₀ := contactLevel rho
  let Cjet (u : ℝ) := rayMixedPolynomial rho k s slope (u • v) v 0
  let Gjet (u : ℝ) := raySeparationPolynomial rho k s slope (u • v) v 0
  let Ejet (u : ℝ) := rayEnergyPolynomial rho k s slope (u • v) v 0
  let z (u : ℝ) (p : ℝ × ℝ) := ray (p.1,u+p.2)
  let d (p : ℝ × ℝ) := k+slope*p.1-W p.1
  let G₀ := jointSeparation rho (0,k,k)
  let base (u : ℝ) : PolarArguments := ((((0,k),b₀),(θ,β)),u)
  have hAt (u : ℝ) : ray (0,u) = base u := by simp [ray,base,b₀,hb₀]
  have hD0 : ContinuousAt (d ∘ asPair) 0 := by
    let first : (Fin 2 → ℝ) → ℝ := fun p => p 0
    have hf : ContinuousAt first 0 := (continuous_apply 0).continuousAt
    have hWc : ContinuousAt W (first 0) := hW.continuousAt
    exact ((hf.const_mul slope).const_add k).sub (hWc.comp hf)
  have hR (u : ℝ) : ContDiffAt ℝ 2 ray (0,u) := by
    have hB : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => b p.1) (0,u) :=
      hb.comp (0,u) contDiffAt_fst
    unfold ray
    fun_prop
  obtain ⟨hRho,hScale,_,hD,hkPos,_⟩ := moving_stationary_branch hRoot hk
  have hG₀ : 0 < G₀ := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hkPos.ne'
    simpa [G₀,movingCap] using hG
  have hH : 0 < H := mul_pos (by norm_num) hScale
  have hData (u : ℝ) := actual_polar_contact_data_two hRoot hk hW₀ hW hx₀ hx (θ,β) u
  have hGAt (u : ℝ) : g (base u) = G₀ := by
    have hChart : chart (base u) = ((0,k,k,k),0,(u*Real.cos θ/√H,u*Real.sin θ/√D)) := (hData u).1
    change capRotationSeparation rho (sampleSegment (chart (base u),1)) = G₀
    rw [hChart]
    have hSeg : sampleSegment (((0,k,k,k),0,(u*Real.cos θ/√H,u*Real.sin θ/√D)),1) =
        (0,k,(k,k),(k,k)) := by simp [sampleSegment,sampleBase]
    rw [hSeg]
    exact (cap_rotation_separation_smooth_two hRho hkPos).2
  have hSmoothF : ContDiffAt ℝ 2 F (0,r) := by
    let F₀ (u : PolarArguments) := energyAverage rho (chart u)-
      u.1.1.1.1^2*(2*(c u)^2/(U u+g u))*(1-u.1.2.2^2)-u.1.1.2
    have hBase : ContDiffAt ℝ 2 F₀ (base r) := (hData r).2.2.2.2.1
    have hBase' : ContDiffAt ℝ 2 F₀ (ray (0,r)) := (hAt r).symm ▸ hBase
    exact hBase'.comp (0,r) (hR r)
  have hSmoothA : ContDiffAt ℝ 2 A (0,r) := by
    let sc (p : ℝ × ℝ) := (p.1,p.2*w)
    have hSc (p : ℝ × ℝ) : ContDiffAt ℝ 2 sc p := by unfold sc; fun_prop
    have hAt' : ray (sc (0,r)) = base (r*w) := hAt (r*w)
    have hCBase : ContDiffAt ℝ 2 c (base (r*w)) := (hData (r*w)).2.1
    have hUBase : ContDiffAt ℝ 2 U (base (r*w)) := (hData (r*w)).2.2.1
    have hPath : ContDiffAt ℝ 2 (ray ∘ sc) (0,r) := (hR (r*w)).comp (0,r) (hSc _)
    have hC' : ContDiffAt ℝ 2 c (ray (sc (0,r))) := hAt'.symm ▸ hCBase
    have hU' : ContDiffAt ℝ 2 U (ray (sc (0,r))) := hAt'.symm ▸ hUBase
    have hC := hC'.comp (0,r) hPath
    have hU := hU'.comp (0,r) hPath
    have hU₀ : U (ray (sc (0,r))) = G₀ := by
      rw [hAt']
      exact (hData (r*w)).2.2.2.1
    have hDen : √H*√D*U (ray (sc (0,r))) ≠ 0 := by
      rw [hU₀]
      positivity
    have hP : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => 4*p.2^2*w) (0,r) := by fun_prop
    have hCC : ContDiffAt ℝ 2 (c ∘ ray ∘ sc) (0,r) := hC
    have hUU : ContDiffAt ℝ 2 (U ∘ ray ∘ sc) (0,r) := hU
    exact (hP.mul hCC).div (contDiffAt_const.mul hUU) hDen
  refine ⟨hSmoothF,hSmoothA,?_,?_⟩
  · obtain ⟨he,hc,hg⟩ := actual_polar_polynomial_remainders (b := b) hRoot hk hx.continuousAt
      hx₀ hStat hW' hW₀ hSlope hContact θ β r
    have he' : HasTruncatedTaylor 2 ((fun p => energyAverage rho (chart (z r p))) ∘ asPair) (Ejet r) :=
      pair_remainder_to_series he
    have hc' : HasTruncatedTaylor 2 (c ∘ z r ∘ asPair) (Cjet r) := pair_remainder_to_series hc
    have hg' : HasTruncatedTaylor 2 (g ∘ z r ∘ asPair) (Gjet r) := pair_remainder_to_series hg
    have hb' := face_level_on_chart_taylor hbTaylor
    have hPos : 0 < (g ∘ z r ∘ asPair) 0 := by
      change 0 < g (ray (0,r+0))
      rw [add_zero,hAt,hGAt]
      exact hG₀
    have hK := polar_cutoff_has_series he' hb'
      (HasTruncatedTaylor.differentiableAt_two hc').continuousAt hD0
      (HasTruncatedTaylor.differentiableAt_two hg').continuousAt hPos β
    have hCval : (Cjet r).eval 0 = (c ∘ z r ∘ asPair) 0 := by
      simpa [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, ← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPolynomial.coeff_coe] using hc'.constantCoeff_eq (by decide)
    have hGval : (Gjet r).eval 0 = (g ∘ z r ∘ asPair) 0 := by
      simpa [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, ← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPolynomial.coeff_coe] using hg'.constantCoeff_eq (by decide)
    rw [← hCval,← hGval] at hK
    exact pair_series_to_remainder (f := fun p => F (p.1,r+p.2)) hK
  · obtain ⟨_,hc,hg⟩ := actual_polar_polynomial_remainders (b := b) hRoot hk hx.continuousAt
      hx₀ hStat hW' hW₀ hSlope hContact θ β (r*w)
    let Q (p : ℝ × ℝ) := ray (p.1,(r+p.2)*w)
    have he (p : ℝ × ℝ) : z (r*w) (p.1,w*p.2) = Q p := by
      dsimp only [z,Q]
      congr 1
      ring_nf
    let Cw := radialScalePolynomial w (Cjet (r*w))
    let Gw := radialScalePolynomial w (Gjet (r*w))
    have hc' : HasTruncatedTaylor 2 (c ∘ Q ∘ asPair) Cw := by
      have hc0 : (fun p => c (z (r*w) p) - (Cjet (r*w)).eval (twoCoordinates p))
          =o[𝓝 0] (fun p => ‖p‖^(2:ℕ)) := hc
      exact pair_remainder_to_series (f := c ∘ Q) (by
        simpa only [Cw,Function.comp_def,he] using (scaled_radius_remainder w hc0))
    have hg' : HasTruncatedTaylor 2 (g ∘ Q ∘ asPair) Gw := by
      have hg0 : (fun p => g (z (r*w) p) - (Gjet (r*w)).eval (twoCoordinates p))
          =o[𝓝 0] (fun p => ‖p‖^(2:ℕ)) := hg
      exact pair_remainder_to_series (f := g ∘ Q) (by
        simpa only [Gw,Function.comp_def,he] using (scaled_radius_remainder w hg0))
    have hPos : 0 < (g ∘ Q ∘ asPair) 0 := by
      change 0 < g (ray (0,(r+0)*w))
      rw [add_zero,hAt,hGAt]
      exact hG₀
    have hJet := polar_weight_has_series hc' hD0 hg' hPos r (4*w/(√H*√D))
    have hGval : Gw.eval 0 = (g ∘ Q ∘ asPair) 0 := by
      simpa [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, ← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPolynomial.coeff_coe] using hg'.constantCoeff_eq (by decide)
    rw [← hGval] at hJet
    apply pair_series_to_remainder (f := fun p => A (p.1,r+p.2))
    refine hJet.congr (.of_forall fun p => ?_)
    change 4*w/(√H*√D)*(r+p 1)^2*c (Q (asPair p))/U (Q (asPair p)) =
      4*(r+p 1)^2*w*c (Q (asPair p))/(√H*√D*U (Q (asPair p)))
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring


end
end NymanTaylor
