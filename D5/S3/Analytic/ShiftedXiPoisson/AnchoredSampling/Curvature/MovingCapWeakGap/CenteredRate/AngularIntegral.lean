/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/CenteredRate/AngularIntegral
   generality: I
   mirror-B: none(waiver:shared-proof-helper-documented-by-its-consumers)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Uniform exact-slice comparison across the energy and feasibility cuts. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRateIntegral
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.CenteredRate.EnergyBand

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.CenteredRate.AngularIntegral

noncomputable section

open Set Filter MeasureTheory Topology
open scoped ENNReal Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction QuarticDepthInfima
open SignedDirectionGain WeightedCappedLimit MovingCapWeakGap
open ContactBranchActiveLimit ContactBranchDisagreementCoefficient ContactBranchDisagreementVolume
open ContactBranchJointGeometry ContactBranchJointLimit ContactBranchSmallExcess
open ContactBranchUniformProfile ContactBranchVariableGeometry
open ContactCapCurvature ContactCurve ContactDeficit ContactJointDirection ContactMultiplier
open ContactOptimizerInvariantLaw ContactProfile ContactRegularity ContactSignedDensity
open ContactSlope ContactSublevelVolume ReflectedQuadraticSlice
open ContactBranchActiveRateGeometry


open ContactBranchActiveRateIntegral CenteredRate.EnergyBand

private theorem centered_cut_band_measure {R b ε : ℝ} (hε : 0 ≤ ε) :
    (volume : Measure (ℝ × ℝ)) {p | |p.1-p.2-b| ≤ ε ∧ |p.2| ≤ R} =
      ENNReal.ofReal (4*R*ε) := by
  let V : Measure ℝ := volume
  let W : Measure (ℝ × ℝ) := V.prod V
  let f (p : ℝ × ℝ) := (p.1-p.2,p.2)
  have hSwap : MeasurePreserving Prod.swap W W := Measure.measurePreserving_swap
  have hShear : MeasurePreserving (fun p : ℝ × ℝ => (p.1,p.2-p.1)) W W :=
    MeasurePreserving.skew_product (g := fun z x => x-z) (MeasurePreserving.id V)
      (by fun_prop) (Filter.Eventually.of_forall fun z => map_sub_right_eq_self V z)
  have hf : MeasurePreserving f W W := hSwap.comp (hShear.comp hSwap)
  let S := Metric.closedBall b ε ×ˢ Metric.closedBall (0 : ℝ) R
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet.prod
    Metric.isClosed_closedBall.measurableSet
  have hPre : f ⁻¹' S = {p | |p.1-p.2-b| ≤ ε ∧ |p.2| ≤ R} := by
    ext p
    simp only [mem_preimage,S,mem_prod,Metric.mem_closedBall,Real.dist_eq,f,sub_zero,mem_ofPred_eq]
  change W _ = _
  rw [← hPre, ← Measure.map_apply hf.measurable hS, hf.map_eq]
  change (V.prod V) S = _
  rw [Measure.prod_prod,Real.volume_closedBall,Real.volume_closedBall,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*ε)]
  congr 1
  ring

private theorem centered_cut_agrees {R L b η : ℝ} (hR : 0 ≤ R) (hη : 0 ≤ η)
    (hη' : η ≤ 1/2) (hb : |b-max 0 L| ≤ η*max 0 L)
    {p : ℝ × ℝ} (hp : ‖p‖ ≤ R) (hBand : 4*R*η < |p.1-p.2-max 0 L|) :
    (p.1-p.2 ≤ b ↔ p.1-p.2 ≤ max 0 L) := by
  let c := max 0 L
  have hc : 0 ≤ c := le_max_left _ _
  have h1 : |p.1| ≤ R := (norm_fst_le p).trans hp
  have h2 : |p.2| ≤ R := (norm_snd_le p).trans hp
  change |b-c| ≤ η*c at hb
  change 4*R*η < |p.1-p.2-c| at hBand
  change _ ↔ p.1-p.2 ≤ c
  by_cases h : c ≤ 4*R
  · have hDiff : |b-c| ≤ 4*R*η := hb.trans (by
      rw [mul_comm (4*R) η]
      exact mul_le_mul_of_nonneg_left h hη)
    rcases lt_or_ge (p.1-p.2) c with hh | hh
    · rw [abs_of_neg (sub_neg.mpr hh)] at hBand
      have hb' := (abs_le.mp hDiff).1
      exact iff_of_true (by linarith only [hBand,hb']) hh.le
    · rw [abs_of_nonneg (sub_nonneg.mpr hh)] at hBand
      have hb' := (abs_le.mp hDiff).2
      have hWidth : 0 ≤ 4*R*η := by positivity
      exact iff_of_false (by linarith only [hBand,hb']) (by linarith only [hBand,hWidth])
  · have hLo := (abs_le.mp hb).1
    have hHalf := mul_le_mul_of_nonneg_right hη' hc
    have hBound : p.1-p.2 ≤ 2*R := by linarith only [(abs_le.mp h1).2,(abs_le.mp h2).1]
    have hLarge := lt_of_not_ge h
    exact iff_of_true (by linarith only [hLo,hHalf,hBound,hLarge])
      (by linarith only [hBound,hLarge,hR])

/-- The bounded centered chart gives a linear angular volume error across both moving cuts. -/
theorem centered_reference_angular_volume {rho k R K : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hkDef : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hR : 0 ≤ R) (hK : 0 ≤ K) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    let G := jointSeparation rho (0,k,k)
    max (√(1/H)) (√(1/D)) ≤ R →
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ {t w s L : ℝ} {x : ℝ × ℝ},
      0 < t → 0 < s → t+s+|w-k| < δ →
      ‖x-(k,k)‖ ≤ K*(t+s+|w-k|) →
      |(x.2-x.1)/s-max 0 L| ≤ K*(t+s+|w-k|)*max 0 L →
      capAt rho (t,w) ∈ Ioo 0 1 → 0 < 1-t*w →
      let g := movingGradient rho ((t,w),x)
      g.1+g.2 = 0 → g.2*(x.2-x.1) = 0 →
      |g.2/s-2*a*max 0 (-L)| ≤ K*(t+s+|w-k|) →
      let dir := movingJointDirection rho (capAt rho (t,w)) w (t,x)
      let E := branchDisagreementEvent rho w (s^2) dir t
      (depths (t,x),dir) ∈ cappedUnitDirections →
      contactHessian rho (t,w) (depths (t,x),dir) = contactInfimum rho (t,w) →
      (∀ p b, (s • p+x,b) ∈ E → ‖p‖ ≤ R) →
      |(volume E).toReal/(t*s^3)-contactProfileMass H D k G L| ≤ C*(t+s+|w-k|) := by
  classical
  intro H D a G hModelR
  obtain ⟨hρ,hA,_,hD,hk,_⟩ := moving_stationary_branch hRoot hkDef
  change 0 < D at hD
  have hH : 0 < H := by dsimp [H]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hG : 0 < G := by
    obtain ⟨_,_,hg,_⟩ := moving_joint_profile_extension (w := k) (q := k) hρ hk.ne'
    simpa [G,movingCap] using hg
  obtain ⟨C₁,δ₁,hC₁,hδ₁,hRates⟩ := depth_chart_coefficients (K := 1+K) (Kμ := K*(2*R))
    hRoot hkDef hR (by positivity) (by positivity)
  obtain ⟨R₂,hR₂,hGeo⟩ := Metric.eventually_nhds_iff_ball.mp (variable_depth_geometry hρ hk)
  let A := 1+K+R
  let M := |2*D*k| * R
  let B := M+1
  let κ := 1+2*B^2/G
  let C₂ := C₁+K+1
  let m := min (1/2) (min (G/16) (1/κ))
  have hA : 0 < A := by dsimp [A]; linarith only [hK,hR]
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hC₂ : 0 < C₂ := by dsimp [C₂]; linarith only [hC₁,hK]
  have hm : 0 < m := lt_min (by norm_num) (lt_min (by positivity) (one_div_pos.mpr hκ))
  let box := Metric.closedBall (0 : ℝ × ℝ) R
  have hBox : MeasurableSet box := Metric.isClosed_closedBall.measurableSet
  have hBoxFin : volume box < ⊤ := (isCompact_closedBall (0 : ℝ × ℝ) R).measure_lt_top
  let E₀ := (3*Real.pi/(√H*√D))*κ+16*R^2
  let D₀ := 4*B*(2/(G/2)^2+2*B^2/(G/2)^3)+8/G+8*M/G^2
  let C₃ := D₀*(volume box).toReal+(16*B/G+4*M/G)*E₀
  refine ⟨C₃*C₂,min δ₁ (min 1 (min (R₂/A) (m/C₂))),by dsimp [C₃,D₀,E₀]; positivity,
    lt_min hδ₁ (lt_min zero_lt_one (lt_min (div_pos hR₂ hA) (div_pos hm hC₂))),?_⟩
  intro t w s L x ht hs hδ hx hFace hCap hDen g hStat hComp hμ dir E hDir hOpt hSupp
  let r := t+s+|w-k|
  let η := C₂*r
  have hr : 0 < r := by dsimp [r]; positivity
  have htR : t ≤ r := by dsimp [r]; linarith only [hs,abs_nonneg (w-k)]
  have hsR : s ≤ r := by dsimp [r]; linarith only [ht,abs_nonneg (w-k)]
  have hwR : |w-k| ≤ r := by dsimp [r]; linarith only [ht,hs]
  have hrδ := hδ.trans_le (min_le_left _ _)
  have hr₁ : r ≤ 1 := hδ.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht₁ := htR.trans hr₁
  have hs₁ := hsR.trans hr₁
  have hRA : A*r < R₂ := by
    rw [mul_comm]
    exact (lt_div_iff₀ hA).mp (hδ.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hηm : η ≤ m := by
    rw [show η = r*C₂ by dsimp [η]; ring]
    exact (le_div_iff₀ hC₂).mp (hδ.le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hη : 0 < η := mul_pos hC₂ hr
  have hηHalf : η ≤ 1/2 := hηm.trans (min_le_left _ _)
  have hηG : η ≤ G/16 := hηm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκη : κ*η ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hκ).mp (hηm.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have htη : t^2 ≤ η := by
    have ht₂ : t^2 ≤ t := by simpa only [pow_two] using mul_le_of_le_one_right ht.le ht₁
    exact ht₂.trans (htR.trans (le_mul_of_one_le_left hr.le (by dsimp [C₂]; linarith)))
  let Z (p : ℝ × ℝ) := s • p+x
  let β := (x.2-x.1)/s
  let b := max 0 L
  let u := 2*a*max 0 (-L)
  let F (p : ℝ × ℝ) := H*p.1^2+D*p.2^2+u*(p.2-p.1)
  let mix₀ (p : ℝ × ℝ) := 2*D*k*p.2
  let actual : Set (ℝ × ℝ) := {p | p.1-p.2 ≤ β}
  let model : Set (ℝ × ℝ) := {p | p.1-p.2 ≤ b}
  let energyBand : Set (ℝ × ℝ) := {p | |F p-1| ≤ κ*η}
  let cutBand : Set (ℝ × ℝ) := {p | |p.1-p.2-b| ≤ 4*R*η ∧ |p.2| ≤ R}
  let margin (p : ℝ × ℝ) := s^2-normalizedReferenceExcess rho w (t,x,Z p)
  let sep (p : ℝ × ℝ) := rotatedSeparation rho w (t,x,Z p)
  let mix (p : ℝ × ℝ) := scaledRotatedMixed rho w (t,x,Z p)
  let S (p : ℝ × ℝ) := (volume : Measure ℝ) (Prod.mk (Z p) ⁻¹' E)
  let f (p : ℝ × ℝ) := (S p).toReal/(t*s)
  let f₀ (p : ℝ × ℝ) := if p ∈ model ∧ F p < 1 then 4*|mix₀ p|/G else 0
  have hβ : |β-b| ≤ η*b := hFace.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by dsimp [C₂]; linarith) hr.le) (le_max_left _ _))
  have hOrd (p : ℝ × ℝ) : (Z p).1 ≤ (Z p).2 ↔ p ∈ actual := by
    change s*p.1+x.1 ≤ s*p.2+x.2 ↔ p.1-p.2 ≤ (x.2-x.1)/s
    rw [le_div_iff₀ hs]
    constructor <;> intro h <;> linarith
  have hN (p : ℝ × ℝ) : p ∈ box ↔ ‖p‖ ≤ R := by simp [box,Metric.mem_closedBall]
  have hGeo' (z : ℝ × ℝ) (hz : ‖z-(k,k)‖ ≤ (K+R)*r) :
      0 < z.1 ∧ t*(z.1+z.2) < 1 ∧ 0 < capSep rho (t,w,z) := by
    apply hGeo (t,w,z)
    rw [Metric.mem_ball,dist_eq_norm]
    change ‖(t-0,w-k,z-(k,k))‖ < R₂
    rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_pos ht]
    have hAR : r ≤ A*r := le_mul_of_one_le_left hr.le (by dsimp [A]; linarith)
    have hZR : ‖z-(k,k)‖ ≤ A*r := hz.trans
      (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) hr.le)
    exact (max_le (htR.trans hAR) (max_le (hwR.trans hAR) hZR)).trans_lt hRA
  have hMix₀ (p : ℝ × ℝ) (hp : p ∈ box) : |mix₀ p| ≤ M := by
    dsimp [mix₀,M]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((norm_snd_le p).trans ((hN p).mp hp)) (abs_nonneg _)
  have hQ (p : ℝ × ℝ) (hp : p ∈ actual ∨ p ∈ model) : H*p.1^2+D*p.2^2 ≤ F p := by
    suffices h : 0 ≤ u*(p.2-p.1) by exact le_add_of_nonneg_right h
    by_cases hL' : 0 ≤ L
    · simp [u,max_eq_left (neg_nonpos.mpr hL')]
    · have hb₀ : b = 0 := max_eq_left (le_of_not_ge hL')
      have hβ₀ : β = 0 := by
        rw [hb₀,sub_zero,mul_zero,abs_nonpos_iff] at hβ
        exact hβ
      have hp' : p.1-p.2 ≤ 0 :=
        hp.elim (fun h => hβ₀ ▸ (show p.1-p.2 ≤ β from h))
          (fun h => hb₀ ▸ (show p.1-p.2 ≤ b from h))
      exact mul_nonneg (by dsimp [u]; positivity) (by linarith)
  have hData : ∀ p ∈ box, p ∈ actual →
      Prod.mk (Z p) ⁻¹' E = quadraticSliceDisagreement (margin p) (sep p) (mix p) t ∧
      G/2 ≤ sep p ∧ |margin p/s^2-(1-F p)| ≤ η ∧ |mix p/s-mix₀ p| ≤ η ∧ |sep p-G| ≤ η ∧
      |mix₀ p| ≤ M ∧ |mix p| ≤ B*s ∧ margin p ≤ 2*s^2 := by
    intro p hp hp'
    have hpR := (hN p).mp hp
    have hxGeo := hGeo' x (hx.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hR) hr.le))
    have hzGeo : 0 < (Z p).1 ∧ t*((Z p).1+(Z p).2) < 1 ∧ 0 < capSep rho (t,w,Z p) := by
      apply hGeo'
      have hz : Z p-(k,k) = (x-(k,k))+s • p := by dsimp [Z]; abel
      rw [hz,add_mul]
      apply (norm_add_le ..).trans (add_le_add hx ?_)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs, mul_comm R]
      exact mul_le_mul hsR hpR (norm_nonneg _) hr.le
    have hOrder := (hOrd p).mpr hp'
    have hFeas := depthTriangle_of_scaled ht hzGeo.1 hOrder hzGeo.2.1
    have hF := raw_slice_matches_quadratic (ε := s^2) hρ hRoot ht hCap hDen
      hxGeo.1 hzGeo.1 hDir.1 hFeas hxGeo.2.2 hzGeo.2.2
    dsimp only at hF
    rw [hOpt] at hF
    have hSlice : Prod.mk (Z p) ⁻¹' E = quadraticSliceDisagreement (margin p) (sep p) (mix p) t := hF
    have hΔ : |p.2-p.1| ≤ 2*R := by
      have h := (abs_sub_le p.2 0 p.1).trans (add_le_add
        (by simpa only [sub_zero,Real.norm_eq_abs] using (norm_snd_le p).trans hpR)
        (by simpa only [zero_sub,abs_neg,Real.norm_eq_abs] using (norm_fst_le p).trans hpR))
      linarith only [h]
    have hLin : |g.2*(p.2-p.1)/s-u*(p.2-p.1)| ≤ K*(2*R)*r := by
      rw [show g.2*(p.2-p.1)/s-u*(p.2-p.1) = (g.2/s-u)*(p.2-p.1) by ring,abs_mul]
      exact (mul_le_mul hμ hΔ (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hPart := hRates ht hs htR hsR hrδ (hwR.trans
      (le_mul_of_one_le_left hr.le (by linarith only [hK])))
      (hx.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hr.le))
      hpR hStat hComp hLin
    have hRate : C₁*r ≤ η := mul_le_mul_of_nonneg_right (by dsimp [C₂]; linarith) hr.le
    have htE : |margin p/s^2-(1-F p)| ≤ η := hPart.1.trans hRate
    have htM : |mix p/s-mix₀ p| ≤ η := hPart.2.1.trans hRate
    have htS : |sep p-G| ≤ η := hPart.2.2.trans hRate
    have hSep : G/2 ≤ sep p := by linarith only [(abs_le.mp htS).1,hηG,hG]
    have hMix : |mix p| ≤ B*s := by
      have h := (abs_sub_le (mix p/s) (mix₀ p) 0).trans
        (add_le_add htM (by simpa only [sub_zero] using hMix₀ p hp))
      have h' : |mix p/s| ≤ B := by
        rw [sub_zero] at h
        dsimp [B]
        linarith only [h,hηHalf]
      rwa [abs_div,abs_of_pos hs,div_le_iff₀ hs] at h'
    have hE₀ : 0 ≤ F p := (by positivity : 0 ≤ H*p.1^2+D*p.2^2).trans (hQ p (Or.inl hp'))
    have hMargin : margin p ≤ 2*s^2 := (div_le_iff₀ (sq_pos_of_pos hs)).mp
      (by linarith only [(abs_le.mp htE).2,hE₀,hηHalf])
    exact ⟨hSlice,hSep,htE,htM,htS,hMix₀ p hp,hMix,hMargin⟩
  have hEmpty (p : ℝ × ℝ) (hp : p ∉ actual) : Prod.mk (Z p) ⁻¹' E = ∅ :=
    infeasible_depth_slice_empty ht (fun h => hp ((hOrd p).mp h.2))
  let gate := contactSamples (contactHessian rho (t,w)) dir (contactInfimum rho (t,w)+s^2*t^2)
  have hGate : MeasurableSet gate := contactSamples_measurable rho _ (t,w) dir
    ⟨hCap.1.le,hCap.2.le⟩
  have hPlus := measure_branch_gate t (show Measurable fun b : ℝ => Real.arcsin (t*b) by fun_prop) hGate
  have hMinus := measure_branch_gate t
    (show Measurable fun b : ℝ => Real.pi-Real.arcsin (t*b) by fun_prop) hGate
  have hE : MeasurableSet E := (hPlus.diff hMinus).union (hMinus.diff hPlus)
  have hZ : Measurable Z := by dsimp [Z]; fun_prop
  obtain ⟨hf,hZero,hFinite⟩ := slices_on_bounded_support ht hs hZ hE hSupp
    (by
      intro p hp
      by_cases hp' : p ∈ actual
      · obtain ⟨hF,hd,_,_,_,_,hc,_⟩ := hData p ((hN p).mpr hp) hp'
        obtain ⟨hFin,hBn⟩ := normalized_slice_uniform_bound (a := margin p) ht hs hG hd hc
        exact ⟨by simpa only [← hF] using hFin, by simpa only [← hF] using hBn⟩
      · simp [hEmpty p hp',div_nonneg (by positivity : 0 ≤ 16*B) hG.le])
  have hInt : (volume E).toReal/(t*s^3) = ∫ p, f p := by
    apply normalized_volume_eq_integral hE _ ht hs x
    refine Eventually.of_forall fun z => ?_
    let p := s⁻¹ • (z-x)
    have he : Z p = z := by
      dsimp only [Z,p]
      rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul,sub_add_cancel]
    simpa only [he] using hFinite p
  have hModelSet : MeasurableSet model :=
    measurableSet_le (by fun_prop) measurable_const
  have hModelB (p : ℝ × ℝ) (hp : p ∈ model ∧ F p < 1) : p ∈ box := by
    have hE' := (hQ p (Or.inr hp.1)).trans_lt hp.2
    have h₁ : p.1^2 < 1/H := (lt_div_iff₀ hH).mpr (by
      nlinarith only [hE',mul_nonneg hD.le (sq_nonneg p.2)])
    have h₂ : p.2^2 < 1/D := (lt_div_iff₀ hD).mpr (by
      nlinarith only [hE',mul_nonneg hH.le (sq_nonneg p.1)])
    apply (hN p).mpr
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    have h₁' : |p.1| < √(1/H) := (Real.lt_sqrt (abs_nonneg _)).mpr (by simpa only [sq_abs] using h₁)
    have h₂' : |p.2| < √(1/D) := (Real.lt_sqrt (abs_nonneg _)).mpr (by simpa only [sq_abs] using h₂)
    exact (max_le_max h₁'.le h₂'.le).trans hModelR
  have hf₀ : Integrable f₀ volume := by
    have hBase : Integrable (box.indicator (fun _ => 4*M/G)) volume :=
      (integrableOn_const hBoxFin.ne).integrable_indicator hBox
    have hFM : Measurable F := by unfold F; fun_prop
    have hm : Measurable f₀ := by
      unfold f₀
      exact Measurable.ite (hModelSet.inter (measurableSet_lt hFM measurable_const))
        (by unfold mix₀; fun_prop) measurable_const
    apply hBase.mono' hm.aestronglyMeasurable
    refine Eventually.of_forall fun p => ?_
    by_cases hp : p ∈ model ∧ F p < 1
    · have hp' := hModelB p hp
      rw [show f₀ p = 4*|mix₀ p|/G from ite_eq_left hp,indicator_of_mem hp',Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      gcongr
      exact hMix₀ p hp'
    · rw [show f₀ p = 0 from ite_eq_right hp,norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) _
  have hProfile : contactProfileMass H D k G L = ∫ p, f₀ p := by
    unfold contactProfileMass contactProfileIntegral
    rw [← integral_const_mul]
    congr 1
    funext p
    change (8*D*k/G)*(if p ∈ model ∧ F p < 1 then |p.2| else 0) = f₀ p
    unfold f₀
    split_ifs
    · rw [show mix₀ p = (2*D*k)*p.2 from rfl, abs_mul,
        abs_of_nonneg (show 0 ≤ 2*D*k by positivity)]
      ring
    · exact mul_zero _
  have hEnergyM : MeasurableSet energyBand := measurableSet_le (by dsimp [F]; fun_prop) measurable_const
  have hCutM : MeasurableSet cutBand := by
    change MeasurableSet ({p : ℝ × ℝ | |p.1-p.2-b| ≤ 4*R*η} ∩ {p : ℝ × ℝ | |p.2| ≤ R})
    exact (measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const)
  have hBand : volume (energyBand ∪ cutBand) ≤ ENNReal.ofReal (E₀*η) := by
    have he := tilted_ellipse_band_measure hH hD u (κ*η) (mul_pos hκ hη) hκη
    have hc := centered_cut_band_measure (b := b) (R := R) (show 0 ≤ 4*R*η by positivity)
    apply (measure_union_le _ _).trans
    rw [show volume cutBand = _ from hc]
    refine (add_le_add he le_rfl).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp [E₀]
    ring
  have hBandFin := hBand.trans_lt ENNReal.ofReal_lt_top
  have hBandR : (volume (energyBand ∪ cutBand)).toReal ≤ E₀*η := by
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ E₀*η by dsimp [E₀]; positivity)]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top hBand
  have hAgree : ∀ p ∈ box, p ∉ energyBand ∪ cutBand →
      (p ∈ actual ↔ p ∈ model) ∧ (p ∈ actual → κ*η < |F p-1|) := by
    intro p hp hOut
    have hp₂ : |p.2| ≤ R := (norm_snd_le p).trans ((hN p).mp hp)
    exact ⟨centered_cut_agrees hR hη.le hηHalf hβ ((hN p).mp hp)
      (lt_of_not_ge (fun hh => hOut (Or.inr ⟨hh,hp₂⟩))),
      fun _ => lt_of_not_ge (fun hh => hOut (Or.inl hh))⟩
  have hCmp := compare_slices_with_two_cuts (A := 2) (actual := actual) (model := model) (E := F)
    hG ht hs ht₁ hs₁ htη (by linarith only [hηG]) (by norm_num) hB hM hBox
    (hEnergyM.union hCutM) hBoxFin hBandFin hf hf₀
    (fun p hp => by
      change f p = f₀ p
      exact (hZero p hp).trans (ite_eq_right (fun he => hp (hModelB p he))).symm)
    (fun p _ hp => by change f p = 0; simp [f,S,hEmpty p hp]) (fun p hp _ => hMix₀ p hp)
    (fun p hp hp' => by
      obtain ⟨h,hRest⟩ := hData p hp hp'
      exact ⟨by change f p = _; simp only [f,S,h],hRest⟩)
    hAgree
  rw [hInt,hProfile]
  refine hCmp.trans ?_
  have hBound : 0 ≤ 16*B/G+4*M/G := by positivity
  calc
    _ ≤ D₀*η*(volume box).toReal+(16*B/G+4*M/G)*(E₀*η) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hBandR hBound) _
    _ = _ := by dsimp [C₃,η]; ring

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.CenteredRate.AngularIntegral
