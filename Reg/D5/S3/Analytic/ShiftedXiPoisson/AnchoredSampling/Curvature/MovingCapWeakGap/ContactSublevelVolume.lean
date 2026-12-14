import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for the measured Hessian sublevel at moving-cap contact. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology MeasureTheory LeanInformationAudit
open scoped ENNReal
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap AllPathWeakGap WeightedCappedLimit
open JointDirectionReduction QuarticDepthInfima
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume

open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
  (signature actual zeroReadout dependence)

open private angleDirection from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 → ∀ η > 0,
    let A := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := A*D/(A+D)
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    let H (p : ℝ × ℝ) (sample : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,sample.1,sample.2)
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ β > 0, ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
      ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
        let x := scaledDepth p.1 y.1
        let μ := (movingGradient rho (p,x)).2
        let s := x.2-x.1
        let samples (ε : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
          {u | u.1 ∈ depthTriangle 1 ∧ H p (u.1,angleDirection y.2 u.2) < Q p + ε*p.1^2}
        let angles := Ioc (-(Real.pi/2)) (3*Real.pi/2)
        let sampleMeasure := (volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict angles)
        0 ≤ μ ∧ 0 ≤ s ∧ μ*s = 0 ∧ ∀ ε ∈ Ioo 0 β,
          let w := Real.sqrt (ε/a)
          let reference := ENNReal.ofReal (4*p.1^3 * (w*ε/(Real.sqrt (A+D)*Real.sqrt G))) *
            NNReal.pi * ∫⁻ v in Ioi (-s/w), ENNReal.ofReal (1-v^2-(μ*w/ε)*v)
          ENNReal.ofReal (1-η) * reference ≤ sampleMeasure (samples ε) ∧
          sampleMeasure (samples ε) ≤ ENNReal.ofReal (1+η) * reference

private theorem normalized_integral_le (multiplier σ : ℝ) (hmultiplier : 0 ≤ multiplier)
    (hComp : multiplier*σ = 0) :
    (∫⁻ v in Ioi (-σ), ENNReal.ofReal (1-v^2-multiplier*v)) ≤ 2 := by
  rw [← lintegral_indicator measurableSet_Ioi]
  calc
    _ ≤ ∫⁻ v : ℝ, (Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞)) v := by
      apply lintegral_mono
      intro v
      by_cases hv : v ∈ Ioi (-σ)
      · have hLin : 0 ≤ multiplier*v := by
          rcases mul_eq_zero.mp hComp with h | h
          · simp [h]
          · exact mul_nonneg hmultiplier (by simpa [h] using (show -σ < v from hv).le)
        rw [indicator_of_mem hv]
        by_cases hI : v ∈ Ioo (-1 : ℝ) 1
        · rw [indicator_of_mem hI, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by linarith [sq_nonneg v])
        · rw [indicator_of_notMem hI, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
          simp only [mem_Ioo, not_and_or, not_lt] at hI
          have hsquare : 1 ≤ v^2 := by
            rcases hI with h | h
            · nlinarith only [mul_nonneg (show 0 ≤ -1-v by linarith) (show 0 ≤ 1-v by linarith)]
            · nlinarith only [mul_nonneg (show 0 ≤ v-1 by linarith) (show 0 ≤ v+1 by linarith)]
          linarith
      · rw [indicator_of_notMem hv]
        exact zero_le
    _ = 2 := by
      rw [lintegral_indicator measurableSet_Ioo, setLIntegral_one, Real.volume_Ioo]
      norm_num

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  let A := 5*anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let a := A*D/(A+D)
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
  let G := jointSeparation rho (0,k,k)
  obtain ⟨hρ,hBaseA,_,hD,hk,_⟩ := moving_stationary_branch hRoot (k := k) rfl
  have hA : 0 < A := by dsimp [A]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hG : 0 < G := by
    obtain ⟨_,_,hg,_⟩ := moving_joint_profile_extension (w := k) (q := k) hρ hk.ne'
    simpa [G, movingCap] using hg
  obtain ⟨β,hβ,hLoc⟩ := law hRoot 1 zero_lt_one
  have hp : Tendsto (fun t : ℝ => (t,k)) (𝓝[>] 0) (𝓝 (0,k)) :=
    (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have htPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hAttain⟩ := (htPos.and (hp.eventually hLoc)).exists
  obtain ⟨y,hy,hyQ,hμ,hs,hComp,hVol⟩ := hAttain ht
  let x := scaledDepth t y.1
  let μ := (movingGradient rho ((t,k),x)).2
  let s := x.2-x.1
  let angles := Ioc (-(Real.pi/2)) (3*Real.pi/2)
  let ν := (volume : Measure (ℝ × ℝ)).prod ((volume : Measure ℝ).restrict angles)
  let denom := Real.sqrt (A+D)*Real.sqrt G
  have hd : 0 < denom := mul_pos (Real.sqrt_pos.mpr (add_pos hA hD)) (Real.sqrt_pos.mpr hG)
  let C := 4*t^3/denom
  have hC : 0 < C := by dsimp [C]; positivity
  let ε := min (β/2) (min a (1/(128*C)))
  have hε : 0 < ε := lt_min (half_pos hβ) (lt_min ha (by positivity))
  have hεβ : ε < β := (min_le_left _ _).trans_lt (half_lt_self hβ)
  have hεa : ε ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hεC : ε ≤ 1/(128*C) := (min_le_right _ _).trans (min_le_right _ _)
  let w := Real.sqrt (ε/a)
  have hw : 0 < w := Real.sqrt_pos.mpr (div_pos hε ha)
  have hw1 : w ≤ 1 := by
    simpa [w] using Real.sqrt_le_sqrt ((div_le_one ha).2 hεa)
  have hJ := normalized_integral_le (μ*w/ε) (s/w)
    (div_nonneg (mul_nonneg hμ hw.le) hε.le) (by
      change μ*s = 0 at hComp
      calc
        _ = μ*s/ε := by field_simp [hw.ne',hε.ne']
        _ = 0 := by rw [hComp,zero_div])
  have hCoeff : 4*t^3*(w*ε/denom) ≤ 1/128 := calc
    _ = w*(ε*C) := by dsimp [C]; ring
    _ ≤ ε*C := by simpa using mul_le_mul_of_nonneg_right hw1 (mul_nonneg hε.le hC.le)
    _ ≤ (1/(128*C))*C := mul_le_mul_of_nonneg_right hεC hC.le
    _ = _ := by field_simp [hC.ne']
  have hQ : sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections) = 0 := hyQ.symm
  let rect := Ioo (0 : ℝ) (1/4) ×ˢ Ioo (1/2 : ℝ) (3/4)
  have hRect : rect ⊆ depthTriangle 1 := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    exact ⟨hu.1, by linarith [hu.2,hv.1], by linarith [hv.2]⟩
  have hPi : ENNReal.ofReal Real.pi = (NNReal.pi : ℝ≥0∞) := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have hLower : ν (rect ×ˢ angles) = ENNReal.ofReal (1/8) * NNReal.pi := by
    simp only [ν, rect, angles, Measure.prod_prod, Measure.volume_eq_prod,
      Measure.restrict_apply measurableSet_Ioc, inter_self, Real.volume_Ioo, Real.volume_Ioc]
    rw [show 3*Real.pi/2 - -(Real.pi/2) = 2*Real.pi by ring,
      ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), hPi]
    norm_num
    rw [← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/4 : ℝ)), ← mul_assoc,
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/4 : ℝ)*(1/4))]
    norm_num
  have hUpper := (hVol ε ⟨hε,hεβ⟩).2
  change ν {u : (ℝ × ℝ) × ℝ | u.1 ∈ depthTriangle 1 ∧
    0 < sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections) + ε*t^2} ≤ _ at hUpper
  rw [hQ,zero_add] at hUpper
  have hSubset : rect ×ˢ angles ⊆ {u : (ℝ × ℝ) × ℝ |
      u.1 ∈ depthTriangle 1 ∧ 0 < ε*t^2} :=
    fun _ hu => ⟨hRect hu.1, mul_pos hε (sq_pos_of_pos ht)⟩
  have hBound : ENNReal.ofReal (1/8) * NNReal.pi ≤
      ENNReal.ofReal (1+1) * (ENNReal.ofReal (4*t^3*(w*ε/denom)) * NNReal.pi *
        (∫⁻ v in Ioi (-s/w), ENNReal.ofReal (1-v^2-(μ*w/ε)*v))) :=
    hLower.ge.trans ((measure_mono hSubset).trans hUpper)
  have hSmall : ENNReal.ofReal (1/8) * NNReal.pi ≤
      ENNReal.ofReal (1+1) * (ENNReal.ofReal (1/128) * NNReal.pi * 2) := hBound.trans (by
        gcongr
        simpa only [neg_div] using hJ)
  have hArithmetic : ENNReal.ofReal (1+1) * (ENNReal.ofReal (1/128) * NNReal.pi * 2) =
      ENNReal.ofReal (1/32) * NNReal.pi := by
    calc
      _ = (ENNReal.ofReal (1+1) * ENNReal.ofReal (1/128) * ENNReal.ofReal 2) * NNReal.pi := by
        rw [ENNReal.ofReal_ofNat]; ac_rfl
      _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1+1 : ℝ)),
        ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1+1 : ℝ)*(1/128))]; norm_num
  rw [hArithmetic] at hSmall
  rw [← hPi, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/8 : ℝ)),
    ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/32 : ℝ))] at hSmall
  have hBad := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hSmall
  linarith [Real.pi_pos]


noncomputable def movingContactSublevelVolumeFamily :
    Registration arena (type_of% @moving_cap_sublevel_volume) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@moving_cap_sublevel_volume, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence


set_option linter.style.longLine false in
noncomputable def movingContactSublevelVolumeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_cap_sublevel_volume) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume.moving_cap_sublevel_volume.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume.movingContactSublevelVolumeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨movingContactSublevelVolumeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume
