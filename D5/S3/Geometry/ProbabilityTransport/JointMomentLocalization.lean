/- GID: D5/S3/Geometry/ProbabilityTransport/JointMomentLocalization
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointMomentLocalization
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Ordered support points with a strict interpolation defect give signed errors preserving two moments. -/

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Support

/-! # Strict two-moment witnesses near three support points -/

namespace CostTransport.JointMomentLocalization

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private def probabilityBump (Q : Measure ℝ) (U : Set ℝ) : ℝ → ℝ :=
  U.indicator (fun _ => (Q.real U)⁻¹)

private theorem probabilityBump_properties (Q : Measure ℝ) [IsFiniteMeasure Q]
    {U : Set ℝ} (hU : MeasurableSet U) (hMass : 0 < Q U) :
    Integrable (probabilityBump Q U) Q ∧ (∀ w, 0 ≤ probabilityBump Q U w) ∧
      (∫ w, probabilityBump Q U w ∂Q) = 1 := by
  have hReal : 0 < Q.real U := ENNReal.toReal_pos hMass.ne' (measure_ne_top Q U)
  refine ⟨(integrable_const _).indicator hU, fun w => ?_, ?_⟩
  · by_cases hw : w ∈ U <;> simp [probabilityBump,hw,hReal.le]
  · rw [probabilityBump,integral_indicator_const _ hU]
    change Q.real U * (Q.real U)⁻¹ = 1
    exact mul_inv_cancel₀ hReal.ne'

private theorem bump_mul (Q : Measure ℝ) (U : Set ℝ) (f : ℝ → ℝ) :
    (fun w => probabilityBump Q U w*f w) = U.indicator (fun w => (Q.real U)⁻¹*f w) := by
  ext w
  by_cases hw : w ∈ U <;> simp [probabilityBump,hw]

private theorem probabilityBump_integrable_mul (Q : Measure ℝ)
    {U : Set ℝ} (hU : MeasurableSet U) {f : ℝ → ℝ} (hf : IntegrableOn f U Q) :
    Integrable (fun w => probabilityBump Q U w*f w) Q := by
  rw [bump_mul]
  exact (integrable_indicator_iff hU).mpr (hf.const_mul _)

private theorem probabilityBump_average_close (Q : Measure ℝ) [IsFiniteMeasure Q]
    {U : Set ℝ} (hU : MeasurableSet U) (hMass : 0 < Q U) {f : ℝ → ℝ}
    (hf : IntegrableOn f U Q) {center ε : ℝ} (hF : ∀ w ∈ U, |f w-center| ≤ ε) :
    |(∫ w, probabilityBump Q U w*f w ∂Q) - center| ≤ ε := by
  obtain ⟨hB,hPos,hOne⟩ := probabilityBump_properties Q hU hMass
  have hProd := probabilityBump_integrable_mul Q hU hf
  have hCenter : Integrable (fun w => probabilityBump Q U w * center) Q := hB.mul_const _
  have hIntegral : (∫ w, probabilityBump Q U w * center ∂Q) = center := by
    rw [integral_mul_const,hOne,one_mul]
  rw [← hIntegral, ← integral_sub hProd hCenter]
  refine (abs_integral_le_integral_abs).trans ?_
  have hAbs := (hProd.sub hCenter).abs
  have hBudget := hB.mul_const ε
  have hCompare : ∀ w : ℝ, |probabilityBump Q U w * f w - probabilityBump Q U w * center| ≤
      probabilityBump Q U w * ε := by
    intro w
    rw [← mul_sub,abs_mul,abs_of_nonneg (hPos w)]
    by_cases hw : w ∈ U
    · exact mul_le_mul_of_nonneg_left (hF w hw) (hPos w)
    · simp [probabilityBump,hw]
  refine (integral_mono hAbs hBudget hCompare).trans_eq ?_
  rw [integral_mul_const,hOne,one_mul]

private theorem mix_three (Q : Measure ℝ) (p q r : ℝ → ℝ)
    (hp : Integrable p Q) (hq : Integrable q Q) (hr : Integrable r Q)
    (hp0 : ∀ w, 0 ≤ p w) (hq0 : ∀ w, 0 ≤ q w) (hr0 : ∀ w, 0 ≤ r w)
    (hp1 : (∫ w, p w ∂Q) = 1) (hq1 : (∫ w, q w ∂Q) = 1) (hr1 : (∫ w, r w ∂Q) = 1)
    (a b c : ℝ) :
    let u (w : ℝ) := a*p w + b*q w + c*r w
    Integrable u Q ∧ (∫ w, |u w| ∂Q) ≤ |a|+|b|+|c| := by
  dsimp only
  have hu := ((hp.const_mul a).add (hq.const_mul b)).add (hr.const_mul c)
  have hv := ((hp.const_mul |a|).add (hq.const_mul |b|)).add (hr.const_mul |c|)
  refine ⟨hu, (integral_mono hu.abs hv fun w => ?_).trans_eq ?_⟩
  · simp only [Pi.add_apply]
    calc
      _ ≤ |a*p w+b*q w| + |c*r w| := abs_add_le _ _
      _ ≤ |a*p w|+|b*q w|+|c*r w| := add_le_add_left (abs_add_le _ _) _
      _ = _ := by rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (hp0 w),abs_of_nonneg (hq0 w),
          abs_of_nonneg (hr0 w)]
  · simp only [Pi.add_apply]
    have outer := integral_add ((hp.const_mul |a|).add (hq.const_mul |b|)) (hr.const_mul |c|)
    have inner := integral_add (hp.const_mul |a|) (hq.const_mul |b|)
    simp only [Pi.add_apply] at outer inner
    rw [outer, inner]
    simp [integral_const_mul,hp1,hq1,hr1]

private theorem mix_integral (Q : Measure ℝ) (p q r f : ℝ → ℝ) (a b c : ℝ)
    (hp : Integrable (fun w => p w*f w) Q) (hq : Integrable (fun w => q w*f w) Q)
    (hr : Integrable (fun w => r w*f w) Q) :
    Integrable (fun w => (a*p w+b*q w+c*r w)*f w) Q ∧
      (∫ w, (a*p w+b*q w+c*r w)*f w ∂Q) =
      a*(∫ w, p w*f w ∂Q)+b*(∫ w, q w*f w ∂Q)+c*(∫ w, r w*f w ∂Q) := by
  simp_rw [add_mul, mul_assoc]
  refine ⟨((hp.const_mul a).add (hq.const_mul b)).add (hr.const_mul c), ?_⟩
  have outer := integral_add ((hp.const_mul a).add (hq.const_mul b)) (hr.const_mul c)
  have inner := integral_add (hp.const_mul a) (hq.const_mul b)
  simp only [Pi.add_apply] at outer inner
  rw [outer, inner]
  simp [integral_const_mul]

private theorem nearby_means (Q : Measure ℝ) [IsFiniteMeasure Q] {x : ℝ} (hx : x ∈ Q.support)
    (F : ℝ → ℝ) (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ → ℝ, Integrable p Q ∧ (∀ w, 0 ≤ p w) ∧ (∫ w, p w ∂Q) = 1 ∧
      Integrable (fun w => p w*w) Q ∧ Integrable (fun w => p w*F w) Q ∧
      |(∫ w, p w*w ∂Q) - x| < ε ∧ |(∫ w, p w*F w ∂Q) - F x| < ε := by
  have he : 0 < ε/2 := half_pos hε
  obtain ⟨r, hr, hc⟩ := Metric.continuousAt_iff.mp hF.continuousAt (ε/2) he
  let U := Metric.ball x (min r (ε/2))
  have hOpen : IsOpen U := Metric.isOpen_ball
  have hMem : x ∈ U := Metric.mem_ball_self (lt_min hr he)
  have hMass : 0 < Q U := (Measure.mem_support_iff_forall x).mp hx U (hOpen.mem_nhds hMem)
  have hBound (w : ℝ) (hw : w ∈ U) : |w-x| ≤ ε/2 ∧ |F w-F x| ≤ ε/2 := by
    have hdist := Metric.mem_ball.mp hw
    have hw' := hdist.trans_le (min_le_right r (ε/2))
    have hF' := hc (hdist.trans_le (min_le_left r (ε/2)))
    exact ⟨by simpa only [Real.dist_eq] using hw'.le, by simpa only [Real.dist_eq] using hF'.le⟩
  have hI (f : ℝ → ℝ) (hf : Continuous f) (hB : ∀ w ∈ U, |f w-f x| ≤ ε/2) :
      IntegrableOn f U Q := by
    refine Integrable.of_bound hf.aestronglyMeasurable (|f x| + ε/2) ?_
    filter_upwards [ae_restrict_mem hOpen.measurableSet] with w hw
    rw [Real.norm_eq_abs]
    calc
      |f w| = |(f w-f x)+f x| := by ring_nf
      _ ≤ |f w-f x|+|f x| := abs_add_le _ _
      _ ≤ |f x|+ε/2 := by linarith [hB w hw]
  have hwI := hI id continuous_id (fun w hw => (hBound w hw).1)
  have hFI := hI F hF (fun w hw => (hBound w hw).2)
  have hU := hOpen.measurableSet
  obtain ⟨hp,hp0,hp1⟩ := probabilityBump_properties Q hU hMass
  refine ⟨probabilityBump Q U,hp,hp0,hp1,probabilityBump_integrable_mul Q hU hwI,
    probabilityBump_integrable_mul Q hU hFI,?_,?_⟩
  · exact (probabilityBump_average_close Q hU hMass hwI (fun w hw => (hBound w hw).1)).trans_lt (half_lt_self hε)
  · exact (probabilityBump_average_close Q hU hMass hFI (fun w hw => (hBound w hw).2)).trans_lt (half_lt_self hε)

private theorem realize_prepared (Q : Measure ℝ) (F p q r : ℝ → ℝ)
    (hp : Integrable p Q) (hq : Integrable q Q) (hr : Integrable r Q)
    (hp0 : ∀ w, 0 ≤ p w) (hq0 : ∀ w, 0 ≤ q w) (hr0 : ∀ w, 0 ≤ r w)
    (hp1 : (∫ w, p w ∂Q) = 1) (hq1 : (∫ w, q w ∂Q) = 1) (hr1 : (∫ w, r w ∂Q) = 1)
    (hpW : Integrable (fun w => p w*w) Q) (hqW : Integrable (fun w => q w*w) Q)
    (hrW : Integrable (fun w => r w*w) Q)
    (hpF : Integrable (fun w => p w*F w) Q) (hqF : Integrable (fun w => q w*F w) Q)
    (hrF : Integrable (fun w => r w*F w) Q) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let x := ∫ w, p w*w ∂Q
    let y := ∫ w, q w*w ∂Q
    let z := ∫ w, r w*w ∂Q
    let X := ∫ w, p w*F w ∂Q
    let Y := ∫ w, q w*F w ∂Q
    let Z := ∫ w, r w*F w ∂Q
    x < y → y < z →
      ∃ u : ℝ → ℝ, Integrable u Q ∧ Integrable (fun w => u w*w) Q ∧
        Integrable (fun w => u w*F w) Q ∧
        (∫ w, u w ∂Q) = 0 ∧ (∫ w, u w*w ∂Q) = 0 ∧
        (∫ w, |u w| ∂Q) ≤ ρ ∧
        (∫ w, u w*F w ∂Q) = ρ * (|(z-y)*X - (z-x)*Y + (y-x)*Z| / (2*(z-x))) := by
  intro x y z X Y Z hxy hyz
  have hxz := hxy.trans hyz
  have hden : 0 < 2*(z-x) := mul_pos (by norm_num) (sub_pos.mpr hxz)
  let k := ρ/(2*(z-x))
  let a := k*(z-y)
  let b := -k*(z-x)
  let c := k*(y-x)
  let v (w : ℝ) := a*p w+b*q w+c*r w
  have hk : 0 ≤ k := div_nonneg hρ hden.le
  have hkρ : k*(2*(z-x)) = ρ := div_mul_cancel₀ _ hden.ne'
  obtain ⟨hvi,hCost⟩ := mix_three Q p q r hp hq hr hp0 hq0 hr0 hp1 hq1 hr1 a b c
  obtain ⟨hvW,hvWcalc⟩ := mix_integral Q p q r id a b c hpW hqW hrW
  obtain ⟨hvF,hvFcalc⟩ := mix_integral Q p q r F a b c hpF hqF hrF
  have h0calc := (mix_integral Q p q r (fun _ => 1) a b c (by simpa using hp)
    (by simpa using hq) (by simpa using hr)).2
  have h0 : (∫ w, v w ∂Q) = 0 := by
    simp only [mul_one,hp1,hq1,hr1] at h0calc
    change (∫ w, v w ∂Q) = a+b+c at h0calc
    rw [h0calc]
    dsimp [a,b,c]
    ring
  have h1 : (∫ w, v w*w ∂Q) = 0 := by
    change (∫ w, v w*w ∂Q) = a*x+b*y+c*z at hvWcalc
    rw [hvWcalc]
    dsimp [a,b,c]
    ring
  have hvCost : (∫ w, |v w| ∂Q) ≤ ρ := by
    refine hCost.trans_eq ?_
    dsimp only [a,b,c]
    rw [abs_of_nonneg (mul_nonneg hk (sub_nonneg.mpr hyz.le)),
      abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (sub_nonneg.mpr hxz.le)),
      abs_of_nonneg (mul_nonneg hk (sub_nonneg.mpr hxy.le)), ← hkρ]
    ring
  let D := (z-y)*X - (z-x)*Y + (y-x)*Z
  have hE : (∫ w, v w*F w ∂Q) = k*D := by
    change (∫ w, v w*F w ∂Q) = a*X+b*Y+c*Z at hvFcalc
    rw [hvFcalc]
    dsimp [a,b,c,D]
    ring
  change ∃ u : ℝ → ℝ, _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ (∫ w, u w*F w ∂Q) = ρ*(|D|/(2*(z-x)))
  by_cases hD : 0 ≤ D
  · refine ⟨v,hvi,hvW,hvF,h0,h1,hvCost,?_⟩
    rw [hE,abs_of_nonneg hD]
    dsimp [k]
    ring
  · refine ⟨fun w => -v w,hvi.neg,?_,?_,?_,?_,?_,?_⟩
    · convert hvW.neg using 1
      ext w
      simp [v]
      ring
    · convert hvF.neg using 1
      ext w
      simp [v]
      ring
    · simp [integral_neg,h0]
    · simp [neg_mul,integral_neg,h1]
    · simpa only [abs_neg] using hvCost
    · simp only [neg_mul,integral_neg, hE, abs_of_nonpos (le_of_not_ge hD)]
      dsimp [k]
      ring

/-- A strict three-point defect at ordered support points yields a budget-feasible error with
both moments zero and with pairing greater than the prescribed comparison. -/
theorem exists_two_moment_pairing_gt (Q : Measure ℝ) [IsFiniteMeasure Q] (F : ℝ → ℝ)
    (hF : Continuous F) {x y z d ρ : ℝ} (hx : x ∈ Q.support) (hy : y ∈ Q.support)
    (hz : z ∈ Q.support) (hxy : x < y) (hyz : y < z) (hρ : 0 < ρ)
    (hD : 2*d*(z-x) < |(z-y)*F x - (z-x)*F y + (y-x)*F z|) :
    ∃ u : ℝ → ℝ, Integrable u Q ∧ Integrable (fun w => u w*w) Q ∧
      Integrable (fun w => u w*F w) Q ∧
      (∫ w, u w ∂Q) = 0 ∧ (∫ w, u w*w ∂Q) = 0 ∧
      (∫ w, |u w| ∂Q) ≤ ρ ∧ ρ*d < ∫ w, u w*F w ∂Q := by
  let good : Set (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) := {a |
    a.1 < a.2.1 ∧ a.2.1 < a.2.2.1 ∧
    2*d*(a.2.2.1-a.1) <
      |(a.2.2.1-a.2.1)*a.2.2.2.1 - (a.2.2.1-a.1)*a.2.2.2.2.1 +
        (a.2.1-a.1)*a.2.2.2.2.2|}
  have hOpen : IsOpen good := by
    let first (a : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) := a.1
    let second (a : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) := a.2.1
    let third (a : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) := a.2.2.1
    let threshold (a : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) := 2*d*(a.2.2.1-a.1)
    let defect (a : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
      |(a.2.2.1-a.2.1)*a.2.2.2.1 - (a.2.2.1-a.1)*a.2.2.2.2.1 +
        (a.2.1-a.1)*a.2.2.2.2.2|
    have hf : Continuous first := by dsimp [first]; fun_prop
    have hs : Continuous second := by dsimp [second]; fun_prop
    have ht : Continuous third := by dsimp [third]; fun_prop
    have hl : Continuous threshold := by dsimp [threshold]; fun_prop
    have hr : Continuous defect := by dsimp [defect]; fun_prop
    exact (isOpen_lt hf hs).inter ((isOpen_lt hs ht).inter (isOpen_lt hl hr))
  have hgood : (x,y,z,F x,F y,F z) ∈ good := ⟨hxy,hyz,hD⟩
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp hOpen _ hgood
  obtain ⟨p,hp,hp0,hp1,hpW,hpF,hpx,hpX⟩ := nearby_means Q hx F hF hε
  obtain ⟨q,hq,hq0,hq1,hqW,hqF,hqy,hqY⟩ := nearby_means Q hy F hF hε
  obtain ⟨r,hr,hr0,hr1,hrW,hrF,hrz,hrZ⟩ := nearby_means Q hz F hF hε
  let a := ∫ w, p w*w ∂Q
  let b := ∫ w, q w*w ∂Q
  let c := ∫ w, r w*w ∂Q
  let A := ∫ w, p w*F w ∂Q
  let B := ∫ w, q w*F w ∂Q
  let C := ∫ w, r w*F w ∂Q
  have hclose : (a,b,c,A,B,C) ∈ Metric.ball (x,y,z,F x,F y,F z) ε := by
    simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff]
    exact ⟨hpx,hqy,hrz,hpX,hqY,hrZ⟩
  obtain ⟨hab,hbc,hDef⟩ := hBall hclose
  obtain ⟨u,hu,huW,huF,hu0,hu1,hCost,hLoss⟩ :=
    realize_prepared Q F p q r hp hq hr hp0 hq0 hr0 hp1 hq1 hr1
      hpW hqW hrW hpF hqF hrF hρ.le hab hbc
  refine ⟨u,hu,huW,huF,hu0,hu1,hCost,?_⟩
  change 2*d*(c-a) < |(c-b)*A-(c-a)*B+(b-a)*C| at hDef
  rw [hLoss]
  apply mul_lt_mul_of_pos_left _ hρ
  apply (lt_div_iff₀ (mul_pos (by norm_num) (sub_pos.mpr (hab.trans hbc)))).mpr
  linarith only [hDef]

end

end CostTransport.JointMomentLocalization
