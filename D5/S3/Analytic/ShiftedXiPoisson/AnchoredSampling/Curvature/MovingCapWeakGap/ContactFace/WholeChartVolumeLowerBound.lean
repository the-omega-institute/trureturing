/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/WholeChartVolumeLowerBound
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/WholeChartVolumeLowerBound
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: A positive endpoint lower bound for the whole reflected signed chart. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ActualBoxVolumeRate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.WholeChartVolumeLowerBound

noncomputable section

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ActualBoxVolumeRate
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchVariableGeometry
open Set MeasureTheory Filter
open scoped Topology
open scoped ENNReal symmDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open QuarticDepthInfima FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit JointDirectionReduction
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open MovingCapWeakGap.ContactSublevelVolume MovingCapWeakGap.ContactSignedDensity
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchDisagreementVolume
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedBoxVolume
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedEnergyLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedGrowingBoxVolume





private theorem whole_chart_gate_finite (t : ℝ) (ht : 0 < t)
    (H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (dir : ℝ × ℝ) (τ : ℝ) (φ ψ : ℝ → ℝ) :
    let gate := contactSamples H dir τ
    volume (branchGate t φ gate ∆ branchGate t ψ gate) ≠ ∞ := by
  intro gate
  let I := Icc (-(1/t)) (1/t)
  have ht1 : 0 < 1/t := by positivity
  have boxBound (inv : ℝ → ℝ) : branchGate t inv gate ⊆ (I ×ˢ I) ×ˢ I := by
    rintro ⟨⟨r,q⟩,b⟩ hz
    obtain ⟨hb,hdepth,_⟩ := hz
    change 0 < 1-t*(q+r) ∧ 1-t*(q+r) < 1-t*(q-r) ∧ 1-t*(q-r) ≤ 1 at hdepth
    have hq : 0 ≤ q := by nlinarith only [hdepth.2.1,hdepth.2.2,ht]
    have hr : 0 ≤ r := by
      by_contra! h
      have hh := mul_neg_of_pos_of_neg ht h
      linarith only [hh,hdepth.2.1,show t*(q+r)-t*(q-r)=2*(t*r) by ring]
    have hqr : r ≤ q := by
      by_contra! h
      have hh := mul_pos ht (sub_pos.mpr h)
      linarith only [hh,hdepth.2.2,show t*(q-r)= -(t*(r-q)) by ring]
    have hUpper : q ≤ 1/t := (le_div_iff₀ ht).mpr (by
      have h := mul_nonneg ht.le hr
      nlinarith only [h,hdepth.1])
    have hb' : |b| ≤ 1/t := (le_div_iff₀ ht).mpr (by
      rw [abs_mul,abs_of_pos ht] at hb
      linarith only [hb,mul_comm |b| t])
    exact ⟨⟨⟨(neg_nonpos.mpr ht1.le).trans hr,hqr.trans hUpper⟩,
      ⟨(neg_nonpos.mpr ht1.le).trans hq,hUpper⟩⟩,abs_le.mp hb'⟩
  have hsub : branchGate t φ gate ∆ branchGate t ψ gate ⊆ (I ×ˢ I) ×ˢ I :=
    Set.symmDiff_subset_union.trans (union_subset (boxBound φ) (boxBound ψ))
  have hI : IsCompact I := isCompact_Icc
  have hFinite : volume ((I ×ˢ I) ×ˢ I) < ∞ := ((hI.prod hI).prod hI).measure_lt_top
  exact ((measure_mono hsub).trans_lt hFinite).ne

private theorem endpoint_width_identities {e lambda : ℝ} (he : 0 < e) (hlambda : 0 < lambda) :
    let B := lambda*e^(-(2/3 : ℝ))
    e*B = lambda*e^(1/3 : ℝ) ∧ e*B*Real.sqrt B = lambda*Real.sqrt lambda := by
  intro B
  have hProduct : e*B = lambda*e^(1/3 : ℝ) := by
    dsimp [B]
    rw [← mul_left_comm]
    congr 1
    calc
      e*e^(-(2/3 : ℝ)) = e^(1 : ℝ)*e^(-(2/3 : ℝ)) := by rw [Real.rpow_one]
      _ = e^(1/3 : ℝ) := by rw [← Real.rpow_add he]; congr 1; norm_num
  refine ⟨hProduct,?_⟩
  have hRoot : Real.sqrt B = Real.sqrt lambda*e^(-(1/3 : ℝ)) := by
    dsimp [B]
    rw [Real.sqrt_mul hlambda.le, Real.sqrt_eq_rpow (e^(-(2/3 : ℝ))), ← Real.rpow_mul he.le]
    congr 2
    norm_num
  rw [hProduct,hRoot]
  calc
    _ = (lambda*Real.sqrt lambda)*(e^(1/3 : ℝ)*e^(-(1/3 : ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add he,add_neg_cancel,Real.rpow_zero,mul_one]

theorem whole_chart_lower_bound_at_endpoint :
    let readH (cn : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap, weight, sample, direction) := cn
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
        ∀ ell : ℝ, ∃ c > 0, ∃ δ > 0, δ ≤ T ∧
          ∀ t w : ℝ, 0 < t → t < δ → |w-k| < δ → W t < w →
          ∀ y ∈ cappedUnitDirections, energy (t,w) y = Q (t,w) →
            let x := scaledDepth t y.1
            let d := w-W t
            let E (r : ℝ) := normalizedReferenceExcess rho w (t,x,(r,r))
            let I := Icc (k-R) (k+R)
            let e := t+|w-k|
            ∃ m ∈ Ioo (k-R) (k+R), IsMinOn E I m ∧
              (∀ r ∈ I, E r = E m → r = m) ∧
              let gate := contactSamples (energy (t,w)) y.2 (Q (t,w)+t^2*E m+t^4*d^2*ell)
              let plus := branchGate t (fun b => Real.arcsin (t*b)) gate
              let minus := branchGate t (fun b => Real.pi-Real.arcsin (t*b)) gate
              let V := volume.real (plus ∆ minus)
              c * (t^4*d^3) ≤ e * V := by
  intro readH rho hRoot k H D a G energy Q
  obtain ⟨hρ,hA,_,hD,hk,_,_,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  have hH : 0 < H := by dsimp [H]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hG : 0 < G := by
    have hGeometry := mem_of_mem_nhds (variable_depth_geometry hρ hk)
    simpa [G, capSep, movingCap] using hGeometry.2.2


  let K := 16*k*(Real.sqrt (2*a))^3/(3*G*Real.sqrt (H+D))
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨W,R,T,h0,hW,hR,hT,hClass,hRate⟩ := actual_localized_box_volume_bound hRoot
  refine ⟨W,R,T,h0,hW,hR,hT,hClass,?_⟩
  intro ell
  obtain ⟨C,hC,L,hL,B₀,hB₀,δ₀,hδ₀,hδT,hUniform⟩ := hRate ell
  let lambda := min 1 (K/(4*(L+1)))
  have hlambda : 0 < lambda := lt_min zero_lt_one (by positivity)
  have hlambda1 : lambda ≤ 1 := min_le_left ..
  have hlambdaSmall : L*(lambda*Real.sqrt lambda) ≤ K/4 := by
    have hRoot : Real.sqrt lambda ≤ 1 := (Real.sqrt_le_sqrt hlambda1).trans_eq Real.sqrt_one
    have hlambdaRoot : lambda*Real.sqrt lambda ≤ lambda := mul_le_of_le_one_right hlambda.le hRoot
    have hlambdaK : lambda ≤ K/(4*(L+1)) := min_le_right ..
    have hBound := (le_div_iff₀ (show 0 < 4*(L+1) by positivity)).mp hlambdaK
    have hProduct := mul_le_mul_of_nonneg_left hlambdaRoot hL
    nlinarith only [hProduct,hBound,hlambda.le]
  let c := (K/2)*(lambda*Real.sqrt lambda)
  have hc : 0 < c := by dsimp [c]; positivity
  let big := max B₀ (4*C/K)
  have hTend := (tendsto_rpow_neg_nhdsGT_zero (show -(2/3:ℝ) < 0 by norm_num)).const_mul_atTop hlambda
  have hEventually : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), big ≤ lambda*e^(-(2/3:ℝ)) :=
    hTend.eventually (eventually_ge_atTop big)
  obtain ⟨r,hr,hGrowth⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hEventually)
  let δ := min δ₀ (min (r/2) (1/2))
  refine ⟨c,hc,δ,by dsimp [δ]; positivity,(min_le_left ..).trans hδT,?_⟩
  intro t w ht htδ hwδ hw y hy hQ x d E I e
  have he : 0 < e := by dsimp [e]; positivity
  have heNear : e ∈ Metric.ball 0 r := by
    have hδr : δ ≤ r/2 := (min_le_right ..).trans (min_le_left ..)
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos he]
    dsimp [e]
    linarith only [htδ,hwδ,hδr]
  have heOne : e < 1 := by
    have hδhalf : δ ≤ 1/2 := (min_le_right ..).trans (min_le_right ..)
    dsimp [e]
    linarith only [htδ,hwδ,hδhalf]
  let B := lambda*e^(-(2/3:ℝ))
  have hB : big ≤ B := hGrowth e heNear he
  have hBoundB : B₀ ≤ B := (le_max_left ..).trans hB
  have hBpos : 0 < B := by dsimp [B]; positivity
  obtain ⟨hProduct,hErrorProduct⟩ := endpoint_width_identities he hlambda
  change e*B = _ at hProduct
  change e*B*Real.sqrt B = _ at hErrorProduct
  have hFitWidth : e*B < 1 := by
    rw [hProduct]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg he.le _) hlambda1).trans_lt
      (Real.rpow_lt_one he.le heOne (by norm_num))
  have hModelSmall : C*B⁻¹ ≤ K/4 := by
    have hRatio : 4*C/K ≤ B := (le_max_right ..).trans hB
    have hCB := (div_le_iff₀ hK).mp hRatio
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ hBpos).mpr
    nlinarith only [hCB]
  obtain ⟨m,hm,hMin,hUnique,_,hV⟩ := hUniform t w B ht (htδ.trans_le (min_le_left ..))
    (hwδ.trans_le (min_le_left ..)) hw hBoundB hFitWidth y hy hQ
  refine ⟨m,hm,hMin,hUnique,?_⟩
  intro gate plus minus V
  let Vwide := volume.real ((plus ∆ minus) ∩ sampleMap t d m '' box B)
  have hd : 0 < d := sub_pos.mpr hw
  let σ := t^4*d^3
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hWide : K/2 ≤ Vwide / (σ*(Real.sqrt B)^3) := by
    change |Vwide/(σ*(Real.sqrt B)^3)-K| ≤ C*B⁻¹ + L*(e*B*Real.sqrt B) at hV
    rw [hErrorProduct] at hV
    linarith only [(abs_le.mp hV).1,hModelSmall,hlambdaSmall]
  have hFinite : volume (plus ∆ minus) ≠ ∞ :=
    whole_chart_gate_finite t ht (energy (t,w)) y.2
      (Q (t,w)+t^2*E m+t^4*d^2*ell) _ _
  have hSub : Vwide ≤ V :=
    ENNReal.toReal_mono hFinite (measure_mono inter_subset_left)
  have hCube : (Real.sqrt B)^3 = B*Real.sqrt B := by
    nth_rw 2 [← Real.sq_sqrt hBpos.le]
    ring
  have hScale : e*(Real.sqrt B)^3 = lambda*Real.sqrt lambda := by
    rw [hCube, ← mul_assoc, hErrorProduct]
  have hScaled := mul_le_mul_of_nonneg_left
    ((le_div_iff₀ (show 0 < σ*(Real.sqrt B)^3 by positivity)).mp hWide) he.le
  change c*σ ≤ e*V
  calc
    _ = e*((K/2)*(σ*(Real.sqrt B)^3)) := by
      dsimp [c]
      rw [← hScale]
      ring
    _ ≤ e*Vwide := hScaled
    _ ≤ e*V := mul_le_mul_of_nonneg_left hSub he.le


end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.WholeChartVolumeLowerBound
