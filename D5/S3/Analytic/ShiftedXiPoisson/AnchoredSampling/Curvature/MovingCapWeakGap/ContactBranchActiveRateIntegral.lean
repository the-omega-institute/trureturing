/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchActiveRateIntegral
   generality: I
   mirror-B: none(waiver:shared-proof-helper-documented-by-its-consumers)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Integrated comparison of exact angular slices using the energy threshold band. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveLimit
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRateGeometry
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementCoefficient
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointLimit
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchUniformProfile
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCapCurvature
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCurve
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRateIntegral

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

private theorem strip_width {B a ell x z₁ z₂ eta : ℝ} (ha : 0 < a)
    (hz₁ : 0 ≤ z₁) (hz : z₁ ≤ z₂)
    (h₁ : |B*x^2+2*a*z₁+a*(z₁/ell)^2-1| ≤ eta)
    (h₂ : |B*x^2+2*a*z₂+a*(z₂/ell)^2-1| ≤ eta) :
    z₂-z₁ ≤ eta/a := by
  have hsq : a*(z₁/ell)^2 ≤ a*(z₂/ell)^2 := by
    simpa only [div_pow, ← mul_div_assoc] using
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hz₁ hz 2) ha.le) (sq_nonneg ell)
  rw [le_div_iff₀ ha]
  linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).2, hsq]

private theorem strip_area {B a ell eta : ℝ} (hB : 0 < B) (ha : 0 < a) (hη : 0 ≤ eta)
    (hη₁ : eta ≤ 1) :
    (volume.prod volume) {p : ℝ × ℝ |
      0 ≤ p.2 ∧ |B*p.1^2+2*a*p.2+a*(p.2/ell)^2-1| ≤ eta}
      ≤ ENNReal.ofReal (eta/a) * ENNReal.ofReal (2*√(2/B)) := by
  let S : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ |B*p.1^2+2*a*p.2+a*(p.2/ell)^2-1| ≤ eta}
  let R := √(2/B)
  have hS : MeasurableSet S := by
    apply MeasurableSet.inter
    · exact measurableSet_le measurable_const measurable_snd
    · change MeasurableSet {p : ℝ × ℝ | |B*p.1^2+2*a*p.2+a*(p.2/ell)^2-1| ≤ eta}
      have hcont : Continuous (fun p : ℝ × ℝ => |B*p.1^2+2*a*p.2+a*(p.2/ell)^2-1|) := by
        fun_prop
      exact measurableSet_le hcont.measurable measurable_const
  have hbox (p : ℝ × ℝ) (hp : p ∈ S) : p.1 ∈ Icc (-R) R ∧ p.2 ∈ Icc 0 (1/a) := by
    have hE := (abs_le.mp hp.2).2
    have hx : p.1^2 ≤ 2/B := by
      rw [le_div_iff₀ hB]
      nlinarith only [hE,hη₁,mul_nonneg ha.le hp.1,mul_nonneg ha.le (sq_nonneg (p.2/ell))]
    have hR : |p.1| ≤ R := (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr (by rwa [sq_abs])
    refine ⟨abs_le.mp hR, hp.1, ?_⟩
    rw [le_div_iff₀ ha]
    nlinarith only [hE,hη₁,mul_nonneg hB.le (sq_nonneg p.1),mul_nonneg ha.le (sq_nonneg (p.2/ell))]
  rw [show {p : ℝ × ℝ | _} = S by rfl, Measure.prod_apply hS]
  calc
    _ ≤ ∫⁻ x : ℝ, (Icc (-R) R).indicator (fun _ => ENNReal.ofReal (eta/a)) x := by
      apply lintegral_mono
      intro x
      let F := (Prod.mk x) ⁻¹' S
      change volume F ≤ _
      by_cases hn : F.Nonempty
      · obtain ⟨z, hz⟩ := hn
        rw [indicator_of_mem (hbox (x,z) hz).1]
        have hb : BddBelow F := ⟨0, fun y hy => (hbox (x,y) hy).2.1⟩
        have hsub : F ⊆ Icc (sInf F) (sInf F+eta/a) := by
          intro y hy
          refine ⟨csInf_le hb hy, ?_⟩
          apply sub_le_iff_le_add.mp
          apply le_csInf ⟨z,hz⟩
          intro v hv
          by_cases h : v ≤ y
          · exact (by
              have := strip_width (B := B) (a := a) (ell := ell) (x := x) ha
                (hbox (x,v) hv).2.1 h hv.2 hy.2
              linarith only [this] : y-eta/a ≤ v)
          · have hηa := div_nonneg hη ha.le
            linarith only [lt_of_not_ge h,hηa]
        have hmeasure := measure_mono (μ := (volume : Measure ℝ)) hsub
        rwa [Real.volume_Icc, add_sub_cancel_left] at hmeasure
      · rw [show F = ∅ from Set.not_nonempty_iff_eq_empty.mp hn, measure_empty]
        exact bot_le
    _ = _ := by
      rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
      congr 2
      ring

private theorem actual_strip_area {H D ell eta : ℝ} (hH : 0 < H) (hD : 0 < D) (hη : 0 ≤ eta) (hη₁ : eta ≤ 1) :
    let a := H*D/(H+D)
    (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ |
      0 ≤ p.2 ∧ |H*p.1^2+D*(p.1+p.2/ell)^2+2*a*p.2-1| ≤ eta}
      ≤ ENNReal.ofReal (eta/a) * ENNReal.ofReal (2*√(2/(H+D))) := by
  intro a
  let V : Measure ℝ := volume
  let W : Measure (ℝ × ℝ) := V.prod V
  let m := D/(H+D)
  let transform (p : ℝ × ℝ) := (p.1+m*(p.2/ell),p.2)
  have hV : ∀ c : ℝ, V.map (fun x => x+c) = V := map_add_right_eq_self V
  have hSwap : MeasurePreserving Prod.swap W W := Measure.measurePreserving_swap
  have hShear : MeasurePreserving (fun p : ℝ × ℝ => (p.1,p.2+m*(p.1/ell))) W W :=
    MeasurePreserving.skew_product (g := fun z x => x+m*(z/ell)) (MeasurePreserving.id V)
      (by fun_prop) (Filter.Eventually.of_forall fun z => hV _)
  have hTrans : MeasurePreserving transform W W := hSwap.comp (hShear.comp hSwap)
  let S : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ |(H+D)*p.1^2+2*a*p.2+a*(p.2/ell)^2-1| ≤ eta}
  have hS : MeasurableSet S := by
    apply MeasurableSet.inter
    · exact measurableSet_le measurable_const measurable_snd
    · change MeasurableSet {p : ℝ × ℝ | |(H+D)*p.1^2+2*a*p.2+a*(p.2/ell)^2-1| ≤ eta}
      exact measurableSet_le (by fun_prop) measurable_const
  have hEnergy (u z : ℝ) : (H+D)*(u+m*(z/ell))^2+2*a*z+a*(z/ell)^2 =
      H*u^2+D*(u+z/ell)^2+2*a*z := by
    dsimp [m,a]
    field_simp [(add_pos hH hD).ne']
    ring
  have hPre : transform ⁻¹' S = {p : ℝ × ℝ |
      0 ≤ p.2 ∧ |H*p.1^2+D*(p.1+p.2/ell)^2+2*a*p.2-1| ≤ eta} := by
    ext p
    change (0 ≤ p.2 ∧ |(H+D)*(p.1+m*(p.2/ell))^2+2*a*p.2+a*(p.2/ell)^2-1| ≤ eta) ↔ _
    rw [hEnergy]
    rfl
  rw [← hPre]
  change W (transform ⁻¹' S) ≤ _
  rw [← Measure.map_apply hTrans.measurable hS, hTrans.map_eq]
  exact strip_area (add_pos hH hD) (by dsimp [a]; positivity) hη hη₁

private theorem strip_comparison {μ : Measure (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} {box strip : Set (ℝ × ℝ)}
    {r B : ℝ} (hBox : MeasurableSet box) (hStrip : MeasurableSet strip)
    (hBoxFin : μ box < ⊤) (hStripFin : μ strip < ⊤)
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hf : Integrable f μ) (hg : Integrable g μ)
    (hZero : ∀ p ∉ box, f p = g p)
    (hFar : ∀ p ∈ box, p ∉ strip → |f p-g p| ≤ r)
    (hNear : ∀ p ∈ box, p ∈ strip → |f p-g p| ≤ B) :
    |(∫ p, f p ∂μ)-(∫ p, g p ∂μ)| ≤ r*(μ box).toReal+B*(μ strip).toReal := by
  let e := fun p => f p-g p
  have he : Integrable e μ := hf.sub hg
  have hRepr : (∫ p, e p ∂μ) = ∫ p in box, e p ∂μ := by
    rw [← integral_indicator hBox]
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp : p ∈ box
    · rw [indicator_of_mem hp]
    · rw [indicator_of_notMem hp]
      exact sub_eq_zero.mpr (hZero p hp)
  have hSplit : (∫ p in box, e p ∂μ) =
      (∫ p in box \ strip, e p ∂μ) + ∫ p in box ∩ strip, e p ∂μ := by
    have hd : Disjoint (box \ strip) (box ∩ strip) := by
      refine Set.disjoint_left.mpr ?_
      exact fun p hp hq => hp.2 hq.2
    have hU : box \ strip ∪ (box ∩ strip) = box := by
      ext p
      simp only [mem_union,Set.mem_sdiff,mem_inter_iff]
      tauto
    rw [← setIntegral_union hd (hBox.inter hStrip) he.integrableOn he.integrableOn, hU]
  have hFarFin : μ (box \ strip) < ⊤ := (measure_mono sdiff_subset).trans_lt hBoxFin
  have hNearFin : μ (box ∩ strip) < ⊤ := (measure_mono inter_subset_right).trans_lt hStripFin
  rw [← integral_sub hf hg]
  change |(∫ p, e p ∂μ)| ≤ _
  rw [hRepr,hSplit]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · have hb := norm_setIntegral_le_of_norm_le_const (f := e) hFarFin
      (fun p hp => by simpa only [Real.norm_eq_abs, e] using hFar p hp.1 hp.2)
    have hm : (μ (box \ strip)).toReal ≤ (μ box).toReal :=
      ENNReal.toReal_mono hBoxFin.ne (measure_mono sdiff_subset)
    rw [Real.norm_eq_abs] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hm hr)
  · have hb := norm_setIntegral_le_of_norm_le_const (f := e) hNearFin
      (fun p hp => by simpa only [Real.norm_eq_abs, e] using hNear p hp.1 hp.2)
    have hm : (μ (box ∩ strip)).toReal ≤ (μ strip).toReal :=
      ENNReal.toReal_mono hStripFin.ne (measure_mono inter_subset_right)
    rw [Real.norm_eq_abs] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hm hB)

private theorem positive_slice_rate {a d c t s : ℝ}
    (ha : 0 < a) (hd : 0 < d) (ht : 0 < t) (hs : 0 < s)
    (hK : 0 ≤ d*a+t^2*c^2-t^2*a^2)
    (hBound : t^2*((2*d*a+4*t^2*c^2)/(d^2+4*t^4*c^2)) < 1)
    (hRat : 0 ≤ 1-2*a*t^2/(√(d^2+4*t^4*c^2)+d)) :
    |(volume (quadraticSliceDisagreement a d c t)).toReal/(t*s) - 4*|c|/(d*s)| ≤
      (4*|c|/s)*(a*t^2/d^2+2*t^4*c^2/d^3) := by
  let U := √(d^2+4*t^4*c^2)
  let u := 2*a*t^2/(U+d)
  let v := √(1-u)
  let m := 4*|c|/s
  have hU : d ≤ U := by
    calc
      d = √(d^2) := (Real.sqrt_sq hd.le).symm
      _ ≤ U := Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hUp := hd.trans_le hU
  have hm : 0 ≤ m := by unfold m; positivity
  have hu : 0 ≤ u := by unfold u; positivity
  change 0 ≤ 1-u at hRat
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hv1 : v ≤ 1 := by
    unfold v
    rw [Real.sqrt_le_iff]
    exact ⟨zero_le_one, by linarith only [hu]⟩
  have hroot : v^2 = 1-u := Real.sq_sqrt hRat
  have hpart : 1-v ≤ u := by
    have h := mul_le_mul_of_nonneg_left hv1 hv
    nlinarith only [h,hroot]
  have hId : (U-d)*(U+d) = 4*t^4*c^2 := by
    have hSq : U^2 = d^2+4*t^4*c^2 := Real.sq_sqrt (by positivity)
    nlinarith only [hSq]
  have hU2 : 2*d ≤ U+d := by linarith only [hU]
  have hdiff : U-d ≤ 2*t^4*c^2/d := by
    apply (le_div_iff₀ hd).mpr
    have hp := mul_le_mul_of_nonneg_left hU2 (sub_nonneg.mpr hU)
    nlinarith only [hp,hId]
  have hub : u ≤ a*t^2/d := by
    calc
      u ≤ (2*a*t^2)/(2*d) := by
        unfold u
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hU2
      _ = _ := by field_simp [hd.ne']
  have hwidth := explicit_width ha hd ht hK hBound hRat
  rw [← div_div,hwidth]
  rw [show 4*|c|/U*v/s = m*(v/U) by unfold m; ring,
    show 4*|c|/(d*s) = m*(1/d) by unfold m; ring, ← mul_sub, abs_mul,
    abs_of_nonneg hm]
  apply mul_le_mul_of_nonneg_left _ hm
  have hVU : v/U ≤ 1/d := by
    calc
      v/U ≤ 1/U := div_le_div_of_nonneg_right hv1 hUp.le
      _ ≤ 1/d := one_div_le_one_div_of_le hd hU
  rw [abs_of_nonpos (sub_nonpos.mpr hVU), neg_sub]
  calc
    1/d-v/U = (1-v)/U + (U-d)/(U*d) := by field_simp [hd.ne',hUp.ne']; ring
    _ ≤ u/d+(U-d)/d^2 := by
      apply add_le_add
      · calc
          (1-v)/U ≤ u/U := div_le_div_of_nonneg_right hpart hUp.le
          _ ≤ u/d := div_le_div_of_nonneg_left hu hd hU
      · apply div_le_div_of_nonneg_left (sub_nonneg.mpr hU) (sq_pos_of_pos hd)
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right hU hd.le
    _ ≤ (a*t^2/d)/d+(2*t^4*c^2/d)/d^2 :=
      add_le_add (div_le_div_of_nonneg_right hub hd.le)
        (div_le_div_of_nonneg_right hdiff (sq_nonneg d))
    _ = _ := by rw [div_div,div_div]; ring

private theorem positive_slice_rate_small {a d c t s : ℝ} (ha : 0 < a) (hd : 0 < d) (ht : 0 < t) (hs : 0 < s)
    (haSmall : 4*t^2*a ≤ d) :
    |(volume (quadraticSliceDisagreement a d c t)).toReal/(t*s) - 4*|c|/(d*s)| ≤
      (4*|c|/s)*(a*t^2/d^2+2*t^4*c^2/d^3) := by
  apply positive_slice_rate ha hd ht hs
  · have h : t^2*a ≤ d := by linarith only [haSmall, mul_nonneg (sq_nonneg t) ha.le]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) ha.le, mul_nonneg (sq_nonneg t) (sq_nonneg c)]
  · rw [show t^2*((2*d*a+4*t^2*c^2)/(d^2+4*t^4*c^2)) =
        (2*d*(t^2*a)+4*t^4*c^2)/(d^2+4*t^4*c^2) by ring]
    apply (div_lt_one (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left haSmall hd.le, sq_pos_of_pos hd]
  · have hU : d ≤ √(d^2+4*t^4*c^2) :=
      calc
        d = √(d^2) := (Real.sqrt_sq hd.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
    have h : 2*a*t^2 ≤ √(d^2+4*t^4*c^2)+d := by
      linarith only [haSmall,hU,hd,mul_nonneg (sq_nonneg t) ha.le]
    exact sub_nonneg.mpr ((div_le_one (by positivity)).2 h)

private theorem negative_slice_empty {a d c t : ℝ} (hd : 0 < d) (ht : 0 ≤ t)
    (h : a ≤ -(t^2*c^2/d)) :
    quadraticSliceDisagreement a d c t = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro b hb
  have hBoth := both_quadratic_ge_negative_margin (b := b) hd ht h
  simp only [quadraticSliceDisagreement,mem_union,Set.mem_sdiff,mem_ofPred_eq] at hb
  exact hb.elim (fun h => hBoth.1.not_gt h.1.2) (fun h => hBoth.2.not_gt h.1.2)

private theorem slice_ratio_error {c m d G s M η : ℝ} (hG : 0 < G) (hs : 0 < s) (hd : G/2 ≤ d)
    (hM : |m| ≤ M) (hMix : |c/s-m| ≤ η) (hSep : |d-G| ≤ η) :
    |4*|c|/(d*s)-4*|m|/G| ≤ (8/G+8*M/G^2)*η := by
  have hdPos := (half_pos hG).trans_le hd
  have hMixAbs : abs (abs c / abs s - abs m) ≤ η := by
    rw [← abs_div]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans hMix
  have hRewrite : 4*|c|/(d*s)-4*|m|/G =
      4*(|c/s|-|m|)/d+4 * |m| * (G-d)/(d*G) := by
    rw [abs_div,abs_of_pos hs]
    field_simp [hG.ne',hs.ne',hdPos.ne']
    ring
  have hη : 0 ≤ η := (abs_nonneg _).trans hMix
  have hM0 : 0 ≤ M := (abs_nonneg m).trans hM
  rw [hRewrite]
  apply (abs_add_le ..).trans
  simp only [abs_div, abs_of_pos hdPos, abs_of_pos (mul_pos hdPos hG), abs_mul,
    abs_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4), abs_sub_comm G d]
  calc
    _ ≤ (4*η)/(G/2)+(4*M*η)/(G/2*G) := by
      apply add_le_add
      · calc
          _ ≤ (4*η)/d := by gcongr
          _ ≤ (4*η)/(G/2) := by gcongr
      · calc
          _ ≤ (4*M*η)/(d*G) := by gcongr
          _ ≤ (4*M*η)/(G/2*G) := by gcongr
    _ = _ := by field_simp [hG.ne']; ring

private theorem far_slice_error {a d c t s E m η M B G : ℝ}
    (ht : 0 < t) (hs : 0 < s) (hG : 0 < G) (hd : G/2 ≤ d)
    (hMass : |a/s^2-(1-E)| ≤ η)
    (hMix : |c/s-m| ≤ η) (hSep : |d-G| ≤ η)
    (hM : |m| ≤ M) (hB : |c| ≤ B*s)
    (hCut : 4*t^2*a ≤ d)
    (hFar : η + t^2*B^2/d < |E-1|) :
    |(volume (quadraticSliceDisagreement a d c t)).toReal/(t*s) -
      (if E < 1 then 4*|m|/G else 0)| ≤
      (4*|c|/s)*(max 0 a*t^2/d^2+2*t^4*c^2/d^3)+(8/G+8*M/G^2)*η := by
  have hdPos := (half_pos hG).trans_le hd
  have hη : 0 ≤ η := (abs_nonneg _).trans hMass
  have hNonneg : 0 ≤ t^2*B^2/d := by positivity
  by_cases hE : E < 1
  · rw [ite_eq_left hE]
    have hleft : η < 1-E := by
      rw [abs_of_neg (sub_neg.mpr hE),neg_sub] at hFar
      linarith only [hFar,hNonneg]
    have ha : 0 < a := by
      have hh : 0 < a/s^2 := by linarith only [hleft,(abs_le.mp hMass).1]
      exact (div_pos_iff_of_pos_right (sq_pos_of_pos hs)).mp hh
    rw [max_eq_right ha.le]
    have h1 := positive_slice_rate_small (c := c) ha hdPos ht hs hCut
    have h2 := slice_ratio_error hG hs hd hM hMix hSep
    calc
      _ ≤ |(volume (quadraticSliceDisagreement a d c t)).toReal/(t*s) -
          4*|c|/(d*s)| + |4*|c|/(d*s)-4*|m|/G| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add h1 h2
  · have hE' := le_of_not_gt hE
    rw [abs_of_nonneg (sub_nonneg.mpr hE')] at hFar
    have haDiv : a/s^2 ≤ -(t^2*B^2/d) := by linarith only [hFar,(abs_le.mp hMass).2]
    have ha : a ≤ -(t^2*c^2/d) := by
      have hB0 : 0 ≤ B*s := (abs_nonneg _).trans hB
      have hc2 : c^2 ≤ (B*s)^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hB 2
      have hSq : t^2*c^2/d ≤ t^2*(B*s)^2/d :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc2 (sq_nonneg t)) hdPos.le
      have hTop := (div_le_iff₀ (sq_pos_of_pos hs)).mp haDiv
      apply hTop.trans
      rw [show -(t^2*B^2/d)*s^2 = -(t^2*(B*s)^2/d) by ring]
      exact neg_le_neg hSq
    rw [ite_eq_right hE,negative_slice_empty hdPos ht.le ha]
    simp only [measure_empty, ENNReal.toReal_zero, zero_div, sub_zero, abs_zero]
    have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
    positivity

private theorem uniform_far_slice_error {a d c t s E m η M B A G : ℝ}
    (ht : 0 < t) (hs : 0 < s) (ht₁ : t ≤ 1) (hs₁ : s ≤ 1)
    (hG : 0 < G) (hd : G/2 ≤ d) (hA : 0 ≤ A) (htη : t^2 ≤ η)
    (hMass : |a/s^2-(1-E)| ≤ η)
    (hMix : |c/s-m| ≤ η) (hSep : |d-G| ≤ η)
    (hM : |m| ≤ M) (hB : |c| ≤ B*s)
    (hMargin : a ≤ A*s^2) (hSmall : 8*A*η ≤ G)
    (hFar : (1+2*B^2/G)*η < |E-1|) :
    |(volume (quadraticSliceDisagreement a d c t)).toReal/(t*s) -
      (if E < 1 then 4*|m|/G else 0)| ≤
      (4*B*(A/(G/2)^2+2*B^2/(G/2)^3)+8/G+8*M/G^2)*η := by
  have hdPos := (half_pos hG).trans_le hd
  have hη : 0 ≤ η := (sq_nonneg t).trans htη
  have hB0 : 0 ≤ B := nonneg_of_mul_nonneg_left ((abs_nonneg c).trans hB) hs
  have hs₂ : s^2 ≤ 1 := by nlinarith only [hs.le,hs₁,mul_nonneg hs.le (sub_nonneg.mpr hs₁)]
  have ht₂ : t^2 ≤ 1 := by nlinarith only [ht.le,ht₁,mul_nonneg ht.le (sub_nonneg.mpr ht₁)]
  have htS : t^2*s^2 ≤ η := (mul_le_of_le_one_right (sq_nonneg _) hs₂).trans htη
  have hSq : t^4*s^2 ≤ η := by
    rw [show t^4*s^2 = (t^2*s^2)*t^2 by ring]
    exact (mul_le_of_le_one_right (by positivity) ht₂).trans htS
  have hMax : max 0 a ≤ A*s^2 := max_le (by positivity) hMargin
  have hCut : 4*t^2*a ≤ d := by
    have hh := mul_le_mul_of_nonneg_left hMargin (show 0 ≤ 4*t^2 by positivity)
    have hh₂ := mul_le_mul_of_nonneg_left htS (show 0 ≤ 4*A by positivity)
    nlinarith only [hh,hh₂,hSmall,hd]
  have hFar' : η+t^2*B^2/d < |E-1| := by
    apply lt_of_le_of_lt _ hFar
    have hRat : t^2*B^2/d ≤ η*B^2/(G/2) := by gcongr
    rw [show (1+2*B^2/G)*η = η+η*B^2/(G/2) by field_simp [hG.ne']]
    exact add_le_add_right hRat _
  have hC2 : c^2 ≤ (B*s)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hB 2
  have hWidth := far_slice_error ht hs hG hd hMass hMix hSep hM hB hCut hFar'
  have hNorm : 4*|c|/s ≤ 4*B := by
    rw [div_le_iff₀ hs]
    nlinarith only [hB]
  have hLeft : max 0 a*t^2/d^2 ≤ A*η/(G/2)^2 := by
    calc
      _ ≤ (A*s^2)*t^2/d^2 := by gcongr
      _ = A*(t^2*s^2)/d^2 := by ring
      _ ≤ _ := by gcongr
  have hRight : 2*t^4*c^2/d^3 ≤ 2*B^2*η/(G/2)^3 := by
    calc
      _ ≤ 2*t^4*(B*s)^2/d^3 := by gcongr
      _ = 2*B^2*(t^4*s^2)/d^3 := by ring
      _ ≤ _ := by gcongr
  apply hWidth.trans
  calc
    _ ≤ (4*B)*(A*η/(G/2)^2+2*B^2*η/(G/2)^3)+(8/G+8*M/G^2)*η :=
      add_le_add_left (mul_le_mul hNorm (add_le_add hLeft hRight) (by positivity) (by positivity)) _
    _ = _ := by ring
open Classical in
theorem compare_slices_with_two_cuts {t s η B A G M : ℝ}
    (hG : 0 < G) (ht : 0 < t) (hs : 0 < s) (ht₁ : t ≤ 1) (hs₁ : s ≤ 1)
    (htη : t^2 ≤ η) (hSmall : 8*A*η ≤ G) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M)
    {box band actual model : Set (ℝ × ℝ)}
    (hBox : MeasurableSet box) (hBand : MeasurableSet band)
    (hBoxFin : volume box < ⊤) (hBandFin : volume band < ⊤)
    {f E m margin sep mix : ℝ × ℝ → ℝ} (hf : Integrable f volume) :
    let g (p : ℝ × ℝ) := if p ∈ model ∧ E p < 1 then 4*|m p|/G else 0
    Integrable g volume →
    (∀ p ∉ box, f p = g p) →
    (∀ p ∈ box, p ∉ actual → f p = 0) →
    (∀ p ∈ box, p ∈ model → |m p| ≤ M) →
    (∀ p ∈ box, p ∈ actual →
      f p = (volume (quadraticSliceDisagreement (margin p) (sep p) (mix p) t)).toReal/(t*s) ∧
      G/2 ≤ sep p ∧ |margin p/s^2-(1-E p)| ≤ η ∧ |mix p/s-m p| ≤ η ∧ |sep p-G| ≤ η ∧
      |m p| ≤ M ∧ |mix p| ≤ B*s ∧ margin p ≤ A*s^2) →
    (∀ p ∈ box, p ∉ band → (p ∈ actual ↔ p ∈ model) ∧
      (p ∈ actual → (1+2*B^2/G)*η < |E p-1|)) →
    let C := 4*B*(A/(G/2)^2+2*B^2/(G/2)^3)+8/G+8*M/G^2
    |(∫ p, f p)-(∫ p, g p)| ≤ C*η*(volume box).toReal+(16*B/G+4*M/G)*(volume band).toReal := by
  intro g hg hz hNeg hModel hData hAgree C
  have hη : 0 ≤ η := (sq_nonneg t).trans htη
  have hFar (p : ℝ × ℝ) (hp : p ∈ box) (hout : p ∉ band) : |f p-g p| ≤ C*η := by
    obtain ⟨hc,hEnergy⟩ := hAgree p hp hout
    by_cases hp' : p ∈ actual
    · obtain ⟨hF,hd,hMargin,hMix,hSep,hm,hc',ha⟩ := hData p hp hp'
      have h := uniform_far_slice_error ht hs ht₁ hs₁ hG hd hA htη hMargin hMix hSep
        hm hc' ha hSmall (hEnergy hp')
      simpa [hF,g,hc.mp hp',C] using h
    · rw [hNeg p hp hp']
      have hm : p ∉ model := fun hm => hp' (hc.mpr hm)
      simp [g, hm]
      positivity
  have hNear (p : ℝ × ℝ) (hp : p ∈ box) (_ : p ∈ band) : |f p-g p| ≤ 16*B/G+4*M/G := by
    have hFB : |f p| ≤ 16*B/G := by
      by_cases hp' : p ∈ actual
      · obtain ⟨hF,hd,_,_,_,_,hc,_⟩ := hData p hp hp'
        rw [hF, abs_of_nonneg (by positivity)]
        exact (normalized_slice_uniform_bound (a := margin p) ht hs hG hd hc).2
      · rw [hNeg p hp hp',abs_zero]
        positivity
    have hGB : |g p| ≤ 4*M/G := by
      unfold g
      split
      · rename_i h
        rw [abs_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hModel p hp h.1) (by norm_num)) hG.le
      · simp only [abs_zero]
        positivity
    exact (abs_sub _ _).trans (add_le_add hFB hGB)
  exact strip_comparison hBox hBand hBoxFin hBandFin
    (show 0 ≤ C*η by unfold C; positivity)
    (show 0 ≤ 16*B/G+4*M/G by positivity) hf hg hz hFar hNear

private theorem compare_angular_integrals {H D ell t s η B A G M : ℝ}
    (hH : 0 < H) (hD : 0 < D) (hG : 0 < G)
    (ht : 0 < t) (hs : 0 < s) (ht₁ : t ≤ 1) (hs₁ : s ≤ 1)
    (htη : t^2 ≤ η) (hSmall : 8*A*η ≤ G)
    (hStrip : (1+2*B^2/G)*η ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M)
    {box : Set (ℝ × ℝ)} (hBox : MeasurableSet box) (hBoxFin : volume box < ⊤)
    {f m margin sep mix : ℝ × ℝ → ℝ}
    (hf : Integrable f volume) :
    let a := H*D/(H+D)
    let E (p : ℝ × ℝ) := H*p.1^2+D*(p.1+p.2/ell)^2+2*a*p.2
    let g (p : ℝ × ℝ) := if 0 ≤ p.2 ∧ E p < 1 then 4*|m p|/G else 0
    Integrable g volume →
    (∀ p ∉ box, f p = g p) →
    (∀ p ∈ box, p.2 < 0 → f p = 0) →
    (∀ p ∈ box, 0 ≤ p.2 →
      f p = (volume (quadraticSliceDisagreement (margin p) (sep p) (mix p) t)).toReal/(t*s) ∧
      G/2 ≤ sep p ∧ |margin p/s^2-(1-E p)| ≤ η ∧ |mix p/s-m p| ≤ η ∧ |sep p-G| ≤ η ∧
      |m p| ≤ M ∧ |mix p| ≤ B*s ∧ margin p ≤ A*s^2) →
    let C := 4*B*(A/(G/2)^2+2*B^2/(G/2)^3)+8/G+8*M/G^2
    |(∫ p, f p)-(∫ p, g p)| ≤
      (C*(volume box).toReal+(16*B/G+4*M/G)*((1+2*B^2/G)/a)*(2*√(2/(H+D))))*η := by
  intro a E g hg hz hNeg hDat C
  let width := (1+2*B^2/G)*η
  let strip : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ |E p-1| ≤ width}
  have hη : 0 ≤ η := (sq_nonneg t).trans htη
  have ha : 0 < a := by dsimp [a]; positivity
  have hWidth : 0 ≤ width := by dsimp [width]; positivity
  have hsₘ : MeasurableSet strip := by
    apply MeasurableSet.inter
    · exact measurableSet_le measurable_const measurable_snd
    · change MeasurableSet {p : ℝ × ℝ | |E p-1| ≤ width}
      have hE : Measurable (fun p => |E p-1|) := by unfold E; fun_prop
      exact measurableSet_le hE measurable_const
  have hS : volume strip ≤ ENNReal.ofReal (width/a) * ENNReal.ofReal (2*√(2/(H+D))) :=
    actual_strip_area (ell := ell) hH hD hWidth hStrip
  have hSFin : volume strip < ⊤ :=
    hS.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hStripR : (volume strip).toReal ≤ (width/a)*(2*√(2/(H+D))) := by
    have h := ENNReal.toReal_mono (ne_of_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)) hS
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hWidth ha.le),
      ENNReal.toReal_ofReal (show 0 ≤ 2*√(2/(H+D)) by positivity)] using h
  let cut : Set (ℝ × ℝ) := {p | 0 ≤ p.2}
  have h := compare_slices_with_two_cuts (actual := cut) (model := cut) (E := E)
    hG ht hs ht₁ hs₁ htη hSmall hA hB hM hBox hsₘ hBoxFin hSFin hf hg hz
    (fun p hp h => hNeg p hp (lt_of_not_ge h))
    (fun p hp h => (hDat p hp h).2.2.2.2.2.1) hDat
    (fun _ _ h => ⟨Iff.rfl,fun hp => lt_of_not_ge (fun he => h ⟨hp,he⟩)⟩)
  refine h.trans ?_
  calc
    _ ≤ (C*η)*(volume box).toReal+(16*B/G+4*M/G)*((width/a)*(2*√(2/(H+D)))) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hStripR (by positivity)) _
    _ = _ := by unfold width; ring

private theorem active_model_integral {H D k G ell : ℝ} (hD : 0 ≤ D) (hk : 0 ≤ k) (hl : 0 < ell) :
    let a := H*D/(H+D)
    ell*contactProfileMass H D k G (-ell) =
      ∫ p : ℝ × ℝ, if 0 ≤ p.2 ∧ H*p.1^2+D*(p.1+p.2/ell)^2+2*a*p.2<1
        then 4*|(2*D*k)*(p.1+p.2/ell)|/G else 0 := by
  intro a
  let f (p : ℝ × ℝ) := if 0 ≤ p.2 ∧ H*p.1^2+D*(p.1+p.2/ell)^2+2*a*p.2<1
    then |p.1+p.2/ell| else 0
  unfold contactProfileMass contactProfileIntegral
  simp only [neg_neg,max_eq_right hl.le,max_eq_left (neg_nonpos.mpr hl.le),sub_nonpos]
  rw [mul_left_comm ell, weighted_profile_change_of_variables hl]
  change (8*D*k/G)*(∫ p, f p) = _
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  dsimp only [f]
  split_ifs
  · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*D*k)]
    ring
  · ring

private theorem active_model_integrable {H D a ell K G : ℝ} (hH : 0 < H) (hD : 0 < D) (ha : 0 < a)
    (hl : 1 ≤ ell) :
    let R := max (Real.sqrt (1/H)) (1/(2*a))
    let f (p : ℝ × ℝ) := if 0 ≤ p.2 ∧ H*p.1^2+D*(p.1+p.2/ell)^2+2*a*p.2<1
      then 4*|K*(p.1+p.2/ell)|/G else 0
    Integrable f volume ∧ ∀ p, R ≤ ‖p‖ → f p = 0 := by
  intro R f
  let A : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ H*p.1^2+D*(p.1+p.2/ell)^2+2*a*p.2<1}
  have hA : MeasurableSet A := by
    apply MeasurableSet.inter
    · exact measurableSet_le measurable_const measurable_snd
    · change MeasurableSet {p : ℝ × ℝ | H*p.1^2+D*(p.1+p.2/ell)^2+2*a*p.2<1}
      exact measurableSet_lt (by fun_prop) measurable_const
  have hSupp (p : ℝ × ℝ) (hp : p ∈ A) : ‖p‖ < R := by
    have hH' : H*p.1^2 < 1 := by
      linarith only [hp.2,mul_nonneg hD.le (sq_nonneg (p.1+p.2/ell)),mul_nonneg (show 0 ≤ 2*a by positivity) hp.1]
    have ha' : 2*a*p.2 < 1 := by
      linarith only [hp.2,mul_nonneg hD.le (sq_nonneg (p.1+p.2/ell)),mul_nonneg hH.le (sq_nonneg p.1)]
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff,abs_of_nonneg hp.1]
    apply And.intro
    · apply lt_of_lt_of_le _ (le_max_left _ _)
      rw [Real.lt_sqrt (abs_nonneg _),sq_abs,lt_div_iff₀ hH]
      simpa only [mul_comm] using hH'
    · apply lt_of_lt_of_le _ (le_max_right _ _)
      rw [lt_div_iff₀ (show 0 < 2*a by positivity)]
      simpa only [mul_comm] using ha'
  have h0 (p : ℝ × ℝ) (hp : R ≤ ‖p‖) : f p = 0 :=
    ite_eq_right (fun h => hp.not_gt (hSupp p h))
  refine ⟨?_,h0⟩
  let box := Metric.ball (0 : ℝ × ℝ) R
  let C := 8 * |K| * R / |G|
  have hBox : MeasurableSet box := Metric.isOpen_ball.measurableSet
  have hFin : volume box ≠ ⊤ := measure_ball_ne_top
  have hI : Integrable (box.indicator (fun _ => C)) volume :=
    (integrableOn_const hFin).integrable_indicator hBox
  have hF : Measurable f := Measurable.ite hA (by fun_prop) measurable_const
  apply hI.mono' hF.aestronglyMeasurable
  refine Eventually.of_forall fun p => ?_
  by_cases hp : p ∈ A
  · have hpR := hSupp p hp
    have hp' : p ∈ box := by simpa [box,Metric.mem_ball] using hpR
    rw [indicator_of_mem hp',show f p = 4*|K*(p.1+p.2/ell)|/G from ite_eq_left hp,
      Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),abs_mul]
    simp only [abs_mul,abs_abs]
    have hP₁ : |p.1| ≤ R := (norm_fst_le p).trans hpR.le
    have hP₂ : |p.2| ≤ R := (norm_snd_le p).trans hpR.le
    have hL := zero_lt_one.trans_le hl
    have hQ : |p.2/ell| ≤ R := by
      rw [abs_div,abs_of_pos hL]
      exact (div_le_self (abs_nonneg _) hl).trans hP₂
    have hQP := (abs_add_le p.1 (p.2/ell)).trans (add_le_add hP₁ hQ)
    calc
      _ ≤ 4 * (|K| * (R+R)) / |G| :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hQP (abs_nonneg K)) (by norm_num)) (abs_nonneg _)
      _ = _ := by unfold C; ring
  · have hEq : f p = 0 := ite_eq_right hp
    rw [hEq,norm_zero]
    apply indicator_nonneg
    intro p' _
    unfold C
    have hR : 0 ≤ R := (Real.sqrt_nonneg _).trans (le_max_left _ _)
    positivity

theorem slices_on_bounded_support {t s R B : ℝ}
    (ht : 0 < t) (hs : 0 < s) {Z : (ℝ × ℝ) → ℝ × ℝ} (hChart : Measurable Z)
    {E : Set ((ℝ × ℝ) × ℝ)} (hE : MeasurableSet E)
    (hSupp : ∀ p b, (Z p,b) ∈ E → ‖p‖ ≤ R) :
    let box := Metric.closedBall (0 : ℝ × ℝ) R
    let S (p : ℝ × ℝ) := (volume : Measure ℝ) (Prod.mk (Z p) ⁻¹' E)
    let f (p : ℝ × ℝ) := (S p).toReal/(t*s)
    (∀ p, ‖p‖ ≤ R → S p < ⊤ ∧ f p ≤ B) →
    Integrable f volume ∧
    (∀ p ∉ box, f p = 0) ∧
    (∀ p, S p < ⊤) := by
  intro box S f hBnd
  have hbiff (p : ℝ × ℝ) : p ∈ box ↔ ‖p‖ ≤ R := by simp [box,Metric.mem_closedBall]
  have hEmpty (p : ℝ × ℝ) (hp : p ∉ box) :
      Prod.mk (Z p) ⁻¹' E = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro b hb
    exact hp ((hbiff p).2 (hSupp p b hb))
  have hZero (p : ℝ × ℝ) (hp : p ∉ box) : f p = 0 := by
    simp [f,S,hEmpty p hp]
  have hAll (p : ℝ × ℝ) : S p < ⊤ := by
    by_cases hp : p ∈ box
    · exact (hBnd p ((hbiff p).1 hp)).1
    · simp [S,hEmpty p hp]
  have hMeas : Measurable f := by
    have hSection : Measurable (fun z : ℝ × ℝ => (volume : Measure ℝ) (Prod.mk z ⁻¹' E)) :=
      measurable_measure_prodMk_left hE
    exact (hSection.comp hChart).ennreal_toReal.div_const _
  have hBox : MeasurableSet box := (Metric.isClosed_closedBall : IsClosed box).measurableSet
  have hBoxFin : volume box ≠ ⊤ := (isCompact_closedBall (0 : ℝ × ℝ) R).measure_lt_top.ne
  have hId : Integrable (box.indicator (fun _ => B)) volume :=
    (integrableOn_const hBoxFin).integrable_indicator hBox
  refine ⟨hId.mono' hMeas.aestronglyMeasurable ?_, hZero, hAll⟩
  refine Eventually.of_forall fun p => ?_
  by_cases hp : p ∈ box
  · rw [indicator_of_mem hp,Real.norm_eq_abs,abs_of_nonneg (by unfold f; positivity)]
    exact (hBnd p ((hbiff p).1 hp)).2
  · simp [hZero p hp, indicator_of_notMem hp]

private theorem active_integral_on_support {t s d R B : ℝ}
    (ht : 0 < t) (hs : 0 < s) (hd : 0 < d) (x : ℝ × ℝ)
    {E : Set ((ℝ × ℝ) × ℝ)} (hE : MeasurableSet E)
    (hSupp : ∀ p b, (activeDepthChart x s d p,b) ∈ E → ‖p‖ ≤ R) :
    let box := Metric.closedBall (0 : ℝ × ℝ) R
    let S (p : ℝ × ℝ) := (volume : Measure ℝ) (Prod.mk (activeDepthChart x s d p) ⁻¹' E)
    let f (p : ℝ × ℝ) := (S p).toReal/(t*s)
    (∀ p, ‖p‖ ≤ R → S p < ⊤ ∧ f p ≤ B) →
    Integrable f volume ∧
    (∀ p ∉ box, f p = 0) ∧
    d*(volume E).toReal/(t*s^4) = ∫ p, f p := by
  intro box S f hBnd
  have hChart : Measurable (activeDepthChart x s d) := by unfold activeDepthChart; fun_prop
  obtain ⟨hInt,hZero,hAll⟩ := slices_on_bounded_support ht hs hChart hE hSupp hBnd
  refine ⟨hInt,hZero,?_⟩
  apply active_volume_eq_integral hE _ ht hs hd
  refine Eventually.of_forall fun z => ?_
  let p : ℝ × ℝ := ((z.1-x.1)/s,(z.2-x.2-(z.1-x.1))*d/s^2)
  have hEq : activeDepthChart x s d p = z := by
    apply Prod.ext <;> dsimp [activeDepthChart,p] <;>
      field_simp [hs.ne',hd.ne'] <;> ring
  have h := hAll p
  change (volume : Measure ℝ) (Prod.mk (activeDepthChart x s d p) ⁻¹' E) < ⊤ at h
  rwa [hEq] at h

/-- The actual angular volume and its profile integral differ by a uniform linear error after active-side rescaling. -/
theorem actual_reference_angular_volume {rho k R K : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hkDef : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hR : 0 ≤ R) (hK : 0 ≤ K) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    let G := jointSeparation rho (0,k,k)
    max (Real.sqrt (1/H)) (1/(2*a)) ≤ R →
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ {t w s d : ℝ} {x : ℝ × ℝ},
      0 < t → 0 < s → 0 < d → s ≤ d → t+d+s < δ →
      |w-k| ≤ K*(t+d+s) → ‖x-(k,k)‖ ≤ K*(t+d+s) → x.1 = x.2 →
      capAt rho (t,w) ∈ Ioo 0 1 → 0 < 1-t*w →
      let μ := (movingGradient rho ((t,w),x)).2
      (movingGradient rho ((t,w),x)).1+μ = 0 →
      |μ/d-2*a| ≤ K*(t+d+s) →
      let dir := movingJointDirection rho (capAt rho (t,w)) w (t,x)
      let E := branchDisagreementEvent rho w (s^2) dir t
      (depths (t,x),dir) ∈ cappedUnitDirections →
      contactHessian rho (t,w) (depths (t,x),dir) = contactInfimum rho (t,w) →
      (∀ p b, (activeDepthChart x s d p,b) ∈ E → ‖p‖ ≤ R) →
      |d*(volume E).toReal/(t*s^4)-(d/s)*contactProfileMass H D k G (-(d/s))| ≤ C*(t+d+s) := by
  intro H D a G hModelR
  obtain ⟨hRho,hA,_,hD,hk,_⟩ := moving_stationary_branch hRoot hkDef
  change 0 < D at hD
  have hH : 0 < H := by unfold H; positivity
  have ha : 0 < a := by unfold a; positivity
  have hG : 0 < G := by
    obtain ⟨_,_,hP,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hP
  obtain ⟨C₁,δ₁,hC₁,hδ₁,hRates⟩ := chart_coefficients hRoot hkDef hR hK
  obtain ⟨R₂,hR₂,hGeo⟩ := Metric.eventually_nhds_iff_ball.mp (variable_depth_geometry hRho hk)
  let L := 1+K+2*R
  have hL : 0 < L := by unfold L; linarith only [hK,hR]
  let M := |2*D*k| * (2*R)
  let B := M+1
  let κ := 1+2*B^2/G
  have hM : 0 ≤ M := by unfold M; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hκ : 0 < κ := by unfold κ; positivity
  let C₂ := C₁+1
  have hC₂ : 0 < C₂ := by unfold C₂; positivity
  let r₂ := min (G/16) (min 1 (1/κ))
  have hr₂ : 0 < r₂ := lt_min (by positivity) (lt_min zero_lt_one (one_div_pos.2 hκ))
  let box := Metric.closedBall (0 : ℝ × ℝ) R
  have hBox : MeasurableSet box := (Metric.isClosed_closedBall : IsClosed box).measurableSet
  have hBoxFin : volume box < ⊤ := (isCompact_closedBall (0 : ℝ × ℝ) R).measure_lt_top
  let C₃ := 4*B*(2/(G/2)^2+2*B^2/(G/2)^3)+8/G+8*M/G^2
  let C₄ := (C₃*(volume box).toReal+(16*B/G+4*M/G)*(κ/a)*(2*√(2/(H+D))))
  have hC₄ : 0 ≤ C₄ := by unfold C₄ C₃; positivity
  refine ⟨C₄*C₂,min δ₁ (min 1 (min (R₂/L) (r₂/C₂))),
    by positivity, lt_min hδ₁ (lt_min zero_lt_one (lt_min (div_pos hR₂ hL) (div_pos hr₂ hC₂))),?_⟩
  intro t w s d x ht hs hd hsd hδ hw hx hxEq hCap hDen μ hStat hMu dir E hDir hOpt hSupp
  let r := t+d+s
  have hr : 0 ≤ r := by unfold r; positivity
  let η := C₂*r
  have hδ₁' : r < δ₁ := hδ.trans_le (min_le_left _ _)
  have hRsmall : L*r < R₂ := by
    rw [mul_comm]
    exact (lt_div_iff₀ hL).1 (hδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hηr : η ≤ r₂ := by
    unfold η
    rw [mul_comm]
    apply le_of_lt
    exact (lt_div_iff₀ hC₂).1
      (hδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hη₁ : η ≤ 1 := hηr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηG : η ≤ G/16 := hηr.trans (min_le_left _ _)
  have hηκ : κ*η ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hκ).1 (hηr.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have htR : t ≤ r := by unfold r; linarith only [hd,hs]
  have hsR : s ≤ r := by unfold r; linarith only [hd,ht]
  have hr₁ : r ≤ 1 := hδ.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht₁ := htR.trans hr₁
  have hs₁ := hsR.trans hr₁
  have htη : t^2 ≤ η := by
    calc
      t^2 ≤ t := by nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht₁)]
      _ ≤ r := htR
      _ ≤ η := by unfold η C₂; nlinarith only [mul_nonneg hC₁ hr]
  let ell := d/s
  have hEll : 1 ≤ ell := (le_div_iff₀ hs).2 (by simpa using hsd)
  have hInv (b : ℝ) : s/d*b = b/ell := by unfold ell; field_simp [hs.ne',hd.ne']
  let Z := activeDepthChart x s d
  let F (p : ℝ × ℝ) := H*p.1^2+D*(p.1+p.2/ell)^2+2*a*p.2
  let m (p : ℝ × ℝ) := (2*D*k)*(p.1+p.2/ell)
  let margin (p : ℝ × ℝ) := s^2-normalizedReferenceExcess rho w (t,x,Z p)
  let sep (p : ℝ × ℝ) := rotatedSeparation rho w (t,x,Z p)
  let mix (p : ℝ × ℝ) := scaledRotatedMixed rho w (t,x,Z p)
  let S (p : ℝ × ℝ) := (volume : Measure ℝ) (Prod.mk (Z p) ⁻¹' E)
  let f (p : ℝ × ℝ) := (S p).toReal/(t*s)
  let g (p : ℝ × ℝ) := if 0 ≤ p.2 ∧ F p < 1 then 4*|m p|/G else 0
  have hbiff (p : ℝ × ℝ) : p ∈ box ↔ ‖p‖ ≤ R := by simp [box,Metric.mem_closedBall]
  have hGeoAt (z : ℝ × ℝ) (hz : ‖(((t,w),z) : (ℝ × ℝ) × (ℝ × ℝ))-((0,k),(k,k))‖ ≤ L*r) :
      0 < z.1 ∧ t*(z.1+z.2) < 1 ∧ 0 < capSep rho (t,w,z) := by
    apply hGeo (t,w,z)
    rw [Metric.mem_ball,dist_eq_norm]
    change ‖(t-0,w-k,z-(k,k))‖ < R₂
    rw [Prod.norm_def,Prod.norm_def]
    change ‖((t-0,w-k),z-(k,k))‖ ≤ _ at hz
    rw [Prod.norm_def,Prod.norm_def] at hz
    obtain ⟨hu,hv⟩ := max_le_iff.mp hz
    obtain ⟨ht',hw'⟩ := max_le_iff.mp hu
    exact (max_le ht' (max_le hw' hv)).trans_lt hRsmall
  have hSlice (p : ℝ × ℝ) (hp : p ∈ box) (hp₂ : 0 ≤ p.2) :
      Prod.mk (Z p) ⁻¹' E = quadraticSliceDisagreement (margin p) (sep p) (mix p) t := by
    have hp' := (hbiff p).1 hp
    obtain ⟨_,_,hxB,hzB,_⟩ := chart_proximity ht.le hs hd hsd hR hK hr htR hsR hw hx hp'
    have hxGeo := hGeoAt x hxB
    have hzGeo := hGeoAt (Z p) hzB
    have hzFeas := depthTriangle_of_scaled ht hzGeo.1 ((active_chart_order hxEq hs hd p).mpr hp₂) hzGeo.2.1
    have hEq := raw_slice_matches_quadratic (ε := s^2) hRho hRoot ht hCap hDen
      hxGeo.1 hzGeo.1 hDir.1 hzFeas hxGeo.2.2 hzGeo.2.2
    dsimp only at hEq
    rw [hOpt] at hEq
    exact hEq
  have hData : ∀ p ∈ box, 0 ≤ p.2 →
      f p = (volume (quadraticSliceDisagreement (margin p) (sep p) (mix p) t)).toReal/(t*s) ∧
      G/2 ≤ sep p ∧ |margin p/s^2-(1-F p)| ≤ η ∧ |mix p/s-m p| ≤ η ∧ |sep p-G| ≤ η ∧
      |m p| ≤ M ∧ |mix p| ≤ B*s ∧ margin p ≤ 2*s^2 := by
    intro p hp hp₂
    have hp' := (hbiff p).1 hp
    have hFc : f p = (volume (quadraticSliceDisagreement (margin p) (sep p) (mix p) t)).toReal/(t*s) := by
      unfold f S
      rw [hSlice p hp hp₂]
    have hRates' := hRates ht hs hd hsd hδ₁' hw hx hp' hxEq hStat hMu
    dsimp only at hRates'
    rw [hInv p.2] at hRates'
    have hrC : C₁*r ≤ η := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr
    have hFm : |margin p/s^2-(1-F p)| ≤ η := hRates'.1.trans hrC
    have hMi : |mix p/s-m p| ≤ η := hRates'.2.1.trans hrC
    have hSe : |sep p-G| ≤ η := hRates'.2.2.trans hrC
    have hG' : G/2 ≤ sep p := by linarith only [(abs_le.mp hSe).1,hηG,hG]
    have hm : |m p| ≤ M := by
      have hq := chart_scaled_shift hs hd hsd hp'
      have hh := (norm_snd_le ((p.1,p.1+s/d*p.2):ℝ × ℝ)).trans hq
      change |p.1+s/d*p.2| ≤ 2*R at hh
      rw [hInv] at hh
      unfold m M
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
    have hMix : |mix p| ≤ B*s := by
      have h := (abs_abs_sub_abs_le_abs_sub _ _).trans hMi
      have h' : |mix p/s| ≤ B := by
        unfold B
        linarith only [(abs_le.mp h).2, hm,hη₁]
      rwa [abs_div,abs_of_pos hs,div_le_iff₀ hs] at h'
    have hNonneg : 0 ≤ F p := by unfold F; positivity
    have hMargin : margin p ≤ 2*s^2 :=
      (div_le_iff₀ (sq_pos_of_pos hs)).1 (by linarith only [(abs_le.mp hFm).2,hNonneg,hη₁])
    exact ⟨hFc,hG',hFm,hMi,hSe,hm,hMix,hMargin⟩
  have hNeg : ∀ p ∈ box, p.2 < 0 → f p = 0 := by
    intro p _ hp
    have hEmpty := infeasible_depth_slice_empty (rho := rho) (k := w) (d := dir)
      (ε := s^2) (z := Z p) ht (fun h => hp.not_ge ((active_chart_order hxEq hs hd p).mp h.2))
    change Prod.mk (Z p) ⁻¹' E = ∅ at hEmpty
    simp [f,S,hEmpty]
  let gate := contactSamples (contactHessian rho (t,w)) dir (contactInfimum rho (t,w)+s^2*t^2)
  have hGate : MeasurableSet gate := contactSamples_measurable rho _ (t,w) dir
    ⟨hCap.1.le,hCap.2.le⟩
  have hPlus := measure_branch_gate t (show Measurable fun b : ℝ => Real.arcsin (t*b) by fun_prop) hGate
  have hMinus := measure_branch_gate t
    (show Measurable fun b : ℝ => Real.pi-Real.arcsin (t*b) by fun_prop) hGate
  have hEvent : MeasurableSet E := (hPlus.diff hMinus).union (hMinus.diff hPlus)
  obtain ⟨hf,hZero,hInt⟩ := active_integral_on_support (B := 16*B/G) ht hs hd x hEvent hSupp (by
    intro p hp
    by_cases hp₂ : 0 ≤ p.2
    · obtain ⟨hF,hD,_,_,_,_,hM,_⟩ := hData p ((hbiff p).2 hp) hp₂
      obtain ⟨hFinite,hBound⟩ := normalized_slice_uniform_bound (a := margin p) ht hs hG hD hM
      refine ⟨?_,?_⟩
      · change S p < ⊤
        unfold S
        rwa [hSlice p ((hbiff p).2 hp) hp₂]
      · change f p ≤ _
        rw [hF]
        exact hBound
    · have hEmpty := infeasible_depth_slice_empty (rho := rho) (k := w) (d := dir)
        (ε := s^2) (z := Z p) ht (fun h => hp₂ ((active_chart_order hxEq hs hd p).mp h.2))
      change Prod.mk (Z p) ⁻¹' E = ∅ at hEmpty
      change S p < ⊤ ∧ f p ≤ _
      simp [S,f,hEmpty,div_nonneg (by positivity : 0 ≤ 16*B) hG.le])
  obtain ⟨hg,hMode⟩ := active_model_integrable (K := 2*D*k) (G := G) hH hD ha hEll
  have hBoth : ∀ p ∉ box, f p = g p := by
    intro p hp
    have hf0 : f p = 0 := hZero p hp
    have hg0 : g p = 0 := hMode p (hModelR.trans (le_of_not_ge fun h => hp ((hbiff p).2 h)))
    rw [hf0,hg0]
  have hVol := compare_angular_integrals (ell := ell) hH hD hG ht hs ht₁ hs₁ htη
    (show 8*2*η ≤ G by linarith only [hηG]) hηκ (by norm_num) hB hM hBox hBoxFin hf hg hBoth hNeg hData
  have hProfile := active_model_integral (H := H) (G := G) hD.le hk.le (zero_lt_one.trans_le hEll)
  change ell*contactProfileMass H D k G (-ell) = ∫ p, g p at hProfile
  rw [hInt,hProfile]
  exact hVol.trans_eq (by unfold η; ring)

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveRateIntegral
