/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileActiveCubic
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileActiveCubic
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Cubic correction to the tilted endpoint of the weighted contact profile. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchUniformProfile
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set
open scoped Topology Interval

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
open ContactBranchUniformProfile ContactBranchSmallExcess

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileActiveCubic

noncomputable section

/-- The positive root of the quadratic support condition, written without cancellation. -/
def activeSupportEdge (a l : ℝ) : ℝ :=
  1 / (a * (√(l^2 + 1/a) + l))

theorem activeSupportEdge_pos {a l : ℝ} (ha : 0 < a) (hl : 0 < l) :
    0 < activeSupportEdge a l := by
  unfold activeSupportEdge
  positivity

theorem activeSupportEdge_equation {a l : ℝ} (ha : 0 < a) (hl : 0 < l) :
    a * (activeSupportEdge a l)^2 + 2*a*l*activeSupportEdge a l = 1 := by
  let s := √(l^2 + 1/a)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = l^2 + 1/a := Real.sq_sqrt (by positivity)
  have hden : 0 < s+l := add_pos_of_nonneg_of_pos hs hl
  have hr : activeSupportEdge a l = s-l := by
    change 1/(a*(s+l)) = s-l
    apply (div_eq_iff (mul_pos ha hden).ne').2
    calc
      1 = a * (1/a) := by field_simp [ha.ne']
      _ = a*(s^2-l^2) := by rw [hs2]; ring
      _ = (s-l)*(a*(s+l)) := by ring
  rw [hr]
  calc
    a * (s-l)^2 + 2*a*l*(s-l) = a*(s^2-l^2) := by ring
    _ = a*(1/a) := by rw [hs2]; ring
    _ = 1 := by field_simp [ha.ne']

theorem tendsto_mul_activeSupportEdge {a : ℝ} (ha : 0 < a) :
    Tendsto (fun l : ℝ => l * activeSupportEdge a l) atTop (𝓝 (1/(2*a))) := by
  have hi : Tendsto (fun l : ℝ => 1/l) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have hinput := (((hi.pow 2).const_mul (1/a)).const_add 1)
  have hsqrt : Tendsto (fun l : ℝ => √(1 + 1/a*(1/l)^2)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp hinput)
  have hden := (hsqrt.add_const 1).const_mul a
  have hconst : a*(1+1) = 2*a := by ring
  rw [hconst] at hden
  have hlim := (tendsto_const_nhds (x := (1:ℝ))).div hden (by positivity : (2*a) ≠ 0)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
  have hs : √(l^2 + 1/a) = l * √(1 + 1/a*(1/l)^2) := by
    rw [← Real.sqrt_sq hl.le, ← Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl.le]
    congr 1
    field_simp [hl.ne', ha.ne']
  change 1/(a*(√(1 + 1/a*(1/l)^2)+1)) = l*(1/(a*(√(l^2+1/a)+l)))
  rw [hs]
  have hfactor : 0 < √(1 + 1/a*(1/l)^2)+1 :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
  rw [show l*√(1 + 1/a*(1/l)^2)+l =
    l*(√(1 + 1/a*(1/l)^2)+1) by ring, ← mul_assoc]
  have hleft : l * (1 / (a*l*(√(1 + 1/a*(1/l)^2)+1))) =
      1/(a*(√(1 + 1/a*(1/l)^2)+1)) := by
    field_simp [ha.ne',hl.ne',hfactor.ne']
  exact hleft.symm

/-- The core polynomial after subtracting the leading term at the support root. -/
theorem active_core_sub_leading {a B l m Q : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hl : 0 < l) (hroot : a*Q^2+2*a*l*Q = 1) :
    Q/B-a*l*Q^2/B+(m^2-a/B)*Q^3/3-1/(4*a*B*l) =
      (m^2/3+a/(6*B))*Q^3-Q^2/(4*B*l) := by
  have harea : Q/B-a*l*Q^2/B+(m^2-a/B)*Q^3/3 =
      Q/(2*B)+(m^2/3+a/(6*B))*Q^3 := by
    field_simp [hB.ne']
    linear_combination -18 * Q * hroot
  have hfirst : Q/(2*B)-1/(4*a*B*l) = -Q^2/(4*B*l) := by
    field_simp [ha.ne', hB.ne', hl.ne']
    nlinarith only [hroot]
  rw [harea, add_sub_right_comm, hfirst]
  ring

private theorem active_polynomial_cubic {a B m : ℝ} (ha : 0 < a) (hB : 0 < B) :
    Tendsto (fun l : ℝ =>
      let Q := activeSupportEdge a l
      l^3 * (Q/B-a*l*Q^2/B+(m^2-a/B)*Q^3/3-1/(4*a*B*l)))
      atTop (𝓝 ((m^2-a/B)/(24*a^3))) := by
  have hq := tendsto_mul_activeSupportEdge ha
  have hlim := ((hq.pow 3).const_mul (m^2/3+a/(6*B))).sub
    ((hq.pow 2).const_mul (1/(4*B)))
  have hconst :
      (m^2/3+a/(6*B))*(1/(2*a))^3 - (1/(4*B))*(1/(2*a))^2 =
        (m^2-a/B)/(24*a^3) := by
    field_simp [ha.ne', hB.ne']
    ring
  rw [hconst] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
  let Q := activeSupportEdge a l
  have hroot : a*Q^2 + 2*a*l*Q = 1 := activeSupportEdge_equation ha hl
  change (m^2/3+a/(6*B))*(l*Q)^3 - (1/(4*B))*(l*Q)^2 =
    l^3*(Q/B-a*l*Q^2/B+(m^2-a/B)*Q^3/3-1/(4*a*B*l))
  rw [active_core_sub_leading ha hB hl hroot]
  field_simp [hB.ne', hl.ne']

/-- On sections separated from the upper support endpoint, the clipping loss vanishes. -/
theorem active_clip_eq_zero_of_le {a B l m Q q : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hl : 0 < l) (hm : 0 ≤ m)
    (hq : 0 ≤ q) (hroot : a*Q^2+2*a*l*Q = 1)
    (hgap : B*(m*Q)^2/(2*a*l) ≤ Q-q) :
    (max 0 (m*q-√((1-a*q^2-2*a*l*q)/B)))^2 = 0 := by
  have hwidth : 0 ≤ B*(m*Q)^2/(2*a*l) := by positivity
  have hqQ : q ≤ Q := sub_nonneg.mp (hwidth.trans hgap)
  have hq2 : q^2 ≤ Q^2 := pow_le_pow_left₀ hq hqQ 2
  have hmult := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ 2*a*l)
  rw [show (2*a*l)*(B*(m*Q)^2/(2*a*l)) = B*(m*Q)^2 by
    field_simp [ha.ne',hl.ne']
  ] at hmult
  have hquad := mul_le_mul_of_nonneg_left hq2 ha.le
  have hnorm : (m*Q)^2 ≤ (1-a*q^2-2*a*l*q)/B := by
    apply (le_div_iff₀ hB).2
    linarith only [hmult,hquad,hroot]
  have hrQ : m*Q ≤ √((1-a*q^2-2*a*l*q)/B) :=
    (Real.le_sqrt (mul_nonneg hm (hq.trans hqQ)) ((sq_nonneg _).trans hnorm)).2 hnorm
  have hqr := (mul_le_mul_of_nonneg_left hqQ hm).trans hrQ
  simp [max_eq_left (sub_nonpos.mpr hqr)]

/-- The clipping loss is confined to a terminal interval of width proportional to Q²/l. -/
private theorem active_thin_tail_bound {a B l m Q : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hl : 0 < l) (hm : 0 ≤ m) (hQ : 0 ≤ Q)
    (hQroot : a*Q^2+2*a*l*Q = 1) :
    let r q := √((1-a*q^2-2*a*l*q)/B)
    let loss q := (max 0 (m*q-r q))^2
    0 ≤ (∫ q in 0..Q, loss q) ∧
      (∫ q in 0..Q, loss q) ≤ (m*Q)^2 * (B*(m*Q)^2/(2*a*l)) := by
  let r (q : ℝ) := √((1-a*q^2-2*a*l*q)/B)
  let loss (q : ℝ) := (max 0 (m*q-r q))^2
  let width := B*(m*Q)^2/(2*a*l)
  let T := max 0 (Q-width)
  have hwidth : 0 ≤ width := by dsimp [width]; positivity
  have hT : 0 ≤ T := le_max_left _ _
  have hTQ : T ≤ Q := max_le hQ (sub_le_self _ hwidth)
  have hQT : Q-T ≤ width := by
    linarith only [le_max_right 0 (Q-width)]
  have hcont : Continuous loss := by
    change Continuous (fun q : ℝ => (max 0 (m*q-√((1-a*q^2-2*a*l*q)/B)))^2)
    fun_prop
  change 0 ≤ (∫ q in 0..Q, loss q) ∧
    (∫ q in 0..Q, loss q) ≤ (m*Q)^2 * width
  constructor
  · exact intervalIntegral.integral_nonneg hQ fun q _ => sq_nonneg _
  have hzero : (∫ q in 0..T, loss q) = 0 := by
    conv_rhs => rw [← intervalIntegral.integral_zero (a := 0) (b := T) (μ := volume)]
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hT] at hq
    by_cases hTzero : Q ≤ width
    · have hTdef : T = 0 := max_eq_left (sub_nonpos.mpr hTzero)
      have hq0 : q = 0 := le_antisymm (hTdef ▸ hq.2) hq.1
      simp [loss, hq0, show 0 ≤ r 0 from Real.sqrt_nonneg _]
    · have hTdef : T = Q - width := max_eq_right (sub_nonneg.mpr (le_of_not_ge hTzero))
      have hgap : width ≤ Q-q := by
        linarith only [hTdef ▸ hq.2]
      exact active_clip_eq_zero_of_le ha hB hl hm hq.1 hQroot hgap
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 T) (hcont.intervalIntegrable T Q), hzero, zero_add]
  calc
    (∫ q in T..Q, loss q) ≤ ∫ _ in T..Q, (m*Q)^2 := by
      apply intervalIntegral.integral_mono_on hTQ (hcont.intervalIntegrable T Q)
        (continuous_const.intervalIntegrable T Q)
      intro q hq
      have htop : max 0 (m*q-r q) ≤ m*Q := by
        refine max_le (mul_nonneg hm hQ) ?_
        calc
          m*q-r q ≤ m*q := sub_le_self _ (Real.sqrt_nonneg _)
          _ ≤ m*Q := mul_le_mul_of_nonneg_left hq.2 hm
      exact pow_le_pow_left₀ (le_max_left _ _) htop 2
    _ = (Q-T)*(m*Q)^2 := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ (m*Q)^2 * width := by
      rw [mul_comm (Q-T)]
      exact mul_le_mul_of_nonneg_left hQT (sq_nonneg _)

private theorem tendsto_active_thin_tail_zero {a B m : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hm : 0 ≤ m) :
    Tendsto (fun l : ℝ =>
      l^3*(∫ q in 0..activeSupportEdge a l, (max 0 (m*q-√((1-a*q^2-2*a*l*q)/B)))^2))
      atTop (𝓝 0) := by
  have hupper := (((tendsto_mul_activeSupportEdge ha).pow 4).const_mul (B*m^4/(2*a))).mul
    ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2)
  rw [show (0:ℝ)^2 = 0 by norm_num, mul_zero] at hupper
  apply squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
    obtain ⟨h0,_⟩ := active_thin_tail_bound ha hB hl hm (activeSupportEdge_pos ha hl).le
      (activeSupportEdge_equation ha hl)
    exact mul_nonneg (by positivity) h0
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
    let Q := activeSupportEdge a l
    obtain ⟨_,h1⟩ := active_thin_tail_bound ha hB hl hm (activeSupportEdge_pos ha hl).le
      (activeSupportEdge_equation ha hl)
    change l^3*(∫ q in 0..Q, (max 0 (m*q-√((1-a*q^2-2*a*l*q)/B)))^2) ≤
      (B*m^4/(2*a))*(l*Q)^4*l⁻¹^2
    calc
      _ ≤ l^3*((m*Q)^2 * (B*(m*Q)^2/(2*a*l))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by field_simp [ha.ne',hl.ne']

theorem active_core_integral (a B l m Q : ℝ) (hB : B ≠ 0) :
    (∫ q in 0..Q, (1-a*q^2-2*a*l*q)/B+(m*q)^2) =
      Q/B - a*l*Q^2/B+(m^2-a/B)*Q^3/3 := by
  let f (q : ℝ) := 1/B + (-2*a*l/B)*q
  let g (q : ℝ) := (m^2-a/B)*q^2
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  calc
    (∫ q in 0..Q, (1-a*q^2-2*a*l*q)/B+(m*q)^2) =
        (∫ q in 0..Q, f q + g q) := by
      apply intervalIntegral.integral_congr
      intro q _
      dsimp [f, g]
      field_simp [hB]
      ring
    _ = (∫ q in 0..Q, f q) + (∫ q in 0..Q, g q) :=
      intervalIntegral.integral_add (hf.intervalIntegrable 0 Q) (hg.intervalIntegrable 0 Q)
    _ = _ := by
      have hid : Continuous (fun q : ℝ => (-2*a*l/B)*q) := by fun_prop
      have hconst : Continuous (fun _ : ℝ => 1/B) := continuous_const
      change (∫ q : ℝ in 0..Q, 1/B+(-2*a*l/B)*q) +
        (∫ q : ℝ in 0..Q, (m^2-a/B)*q^2) = _
      rw [intervalIntegral.integral_add (hconst.intervalIntegrable 0 Q)
        (hid.intervalIntegrable 0 Q), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_id, integral_pow]
      simp only [sub_zero, smul_eq_mul, Nat.cast_ofNat]
      ring

private theorem active_section_cubic {a B m : ℝ} (ha : 0 < a) (hB : 0 < B) (hm : 0 ≤ m) :
    Tendsto (fun l : ℝ =>
      let Q := activeSupportEdge a l
      l^3 * ((∫ q in 0..Q, (1-a*q^2-2*a*l*q)/B+(m*q)^2 -
        (max 0 (m*q-√((1-a*q^2-2*a*l*q)/B)))^2) - 1/(4*a*B*l)))
      atTop (𝓝 ((m^2-a/B)/(24*a^3))) := by
  have hmain := active_polynomial_cubic (m := m) ha hB
  have htail := tendsto_active_thin_tail_zero ha hB hm
  have h := hmain.sub htail
  rw [sub_zero] at h
  apply h.congr'
  refine Eventually.of_forall fun l => ?_
  let Q := activeSupportEdge a l
  have hmainCont : Continuous (fun q : ℝ => (1-a*q^2-2*a*l*q)/B+(m*q)^2) := by fun_prop
  have htailCont : Continuous (fun q : ℝ => (max 0 (m*q-√((1-a*q^2-2*a*l*q)/B)))^2) := by
    fun_prop
  change l^3*(Q/B-a*l*Q^2/B+(m^2-a/B)*Q^3/3-1/(4*a*B*l)) -
      l^3*(∫ q in 0..Q, (max 0 (m*q-√((1-a*q^2-2*a*l*q)/B)))^2) =
      l^3*((∫ q in 0..Q, (1-a*q^2-2*a*l*q)/B+(m*q)^2 -
        (max 0 (m*q-√((1-a*q^2-2*a*l*q)/B)))^2)-1/(4*a*B*l))
  rw [intervalIntegral.integral_sub (hmainCont.intervalIntegrable 0 Q)
    (htailCont.intervalIntegrable 0 Q), active_core_integral a B l m Q hB.ne']
  ring


private theorem integral_translated_coordinate (t u v : ℝ) :
    (∫ x in u..v, x+t) = (v^2-u^2)/2 + (v-u)*t := by
  calc
    (∫ x in u..v, x+t) = (∫ x : ℝ in u..v, x) + (∫ _ in u..v, t) :=
      intervalIntegral.integral_add (f := fun x : ℝ => x) (g := fun _ => t)
        (continuous_id.intervalIntegrable u v) (continuous_const.intervalIntegrable u v)
    _ = _ := by rw [integral_id, intervalIntegral.integral_const, smul_eq_mul]

private theorem integral_abs_translated_section {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (∫ x in -r..r, |x+t|) = r^2+t^2-(max 0 (t-r))^2 := by
  by_cases htr : t ≤ r
  · have h₁ : -r ≤ -t := neg_le_neg htr
    have h₂ : -t ≤ r := (neg_nonpos.mpr ht).trans hr
    have hcont : Continuous (fun x : ℝ => |x+t|) := (continuous_id.add continuous_const).abs
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-r) (-t)) (hcont.intervalIntegrable (-t) r)]
    have hleft : (∫ x in -r.. -t, |x+t|) = -(∫ x in -r.. -t, x+t) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun x hx =>
        abs_of_nonpos (by have := (uIcc_of_le h₁ ▸ hx).2; linarith only [this])
    have hright : (∫ x in -t..r, |x+t|) = ∫ x in -t..r, x+t :=
      intervalIntegral.integral_congr fun x hx =>
        abs_of_nonneg (by have := (uIcc_of_le h₂ ▸ hx).1; linarith only [this])
    rw [hleft,hright,integral_translated_coordinate,integral_translated_coordinate,
      max_eq_left (sub_nonpos.mpr htr)]
    ring
  · have hrt : r ≤ t := le_of_not_ge htr
    have h : (∫ x in -r..r, |x+t|) = ∫ x in -r..r, x+t :=
      intervalIntegral.integral_congr fun x hx =>
        abs_of_nonneg (by
          have hlow := (uIcc_of_le (neg_le_self hr) ▸ hx).1
          linarith only [hlow,hrt])
    rw [h,integral_translated_coordinate,max_eq_right (sub_nonneg.mpr hrt)]
    ring

/-- Shear the tilted ellipse and integrate the shifted absolute value on each section. -/
theorem active_profile_sections {H D k G l : ℝ} (hH : 0 < H) (hD : 0 < D)
    (hl : 0 < l) :
    let B := H+D
    let a := H*D/B
    let m := H/B
    let Q := activeSupportEdge a l
    contactProfileMass H D k G (-l) = (8*D*k/G)*
      (∫ q in 0..Q, (1-a*q^2-2*a*l*q)/B+(m*q)^2 -
        (max 0 (m*q-√((1-a*q^2-2*a*l*q)/B)))^2) := by
  intro B a m Q
  have hB : 0 < B := add_pos hH hD
  have ha : 0 < a := by change 0 < H*D/B; positivity
  have hm : 0 ≤ m := div_nonneg hH.le hB.le
  have hQ := (activeSupportEdge_pos ha hl).le
  have hroot : a*Q^2+2*a*l*Q = 1 := activeSupportEdge_equation ha hl
  let F (p : ℝ × ℝ) :=
    if p.1 ≤ p.2 ∧ H*p.1^2+D*p.2^2+2*a*l*(p.2-p.1)<1 then |p.2| else 0
  let S (p : ℝ × ℝ) := (p.1,p.1+p.2)
  have hF : Measurable F := by
    have hEnergy : Measurable (fun p : ℝ × ℝ => H*p.1^2+D*p.2^2+2*a*l*(p.2-p.1)) := by fun_prop
    exact Measurable.ite ((measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_lt hEnergy measurable_const)) (by fun_prop) measurable_const
  have hFI : Integrable F volume := by
    apply (weighted_ellipse_integral hH hD).1.mono' hF.aestronglyMeasurable
    refine Eventually.of_forall fun p => ?_
    by_cases hp : p.1 ≤ p.2 ∧ H*p.1^2+D*p.2^2+2*a*l*(p.2-p.1)<1
    · have hnonneg : 0 ≤ 2*a*l*(p.2-p.1) := by
        exact mul_nonneg (by positivity) (sub_nonneg.mpr hp.1)
      have he : H*p.1^2 + D*p.2^2 < 1 := by linarith only [hp.2, hnonneg]
      simp [F,hp,he]
    · simp only [F,hp,ite_false,norm_zero]
      split <;> positivity
  have hPres : MeasurePreserving S (volume : Measure (ℝ × ℝ)) volume :=
    measurePreserving_prod_add (volume : Measure ℝ) (volume : Measure ℝ)
  have hmap := integral_map_of_stronglyMeasurable (μ := (volume : Measure (ℝ × ℝ))) hPres.measurable hF.stronglyMeasurable
  rw [hPres.map_eq] at hmap
  have hSI : Integrable (F ∘ S) volume := hPres.integrable_comp_of_integrable hFI
  have hMass : contactProfileMass H D k G (-l) = (8*D*k/G)*(∫ p, F p) := by
    change (8*D*k/G) * (∫ p : ℝ × ℝ,
      if p.1-p.2 ≤ max 0 (-l) ∧ H*p.1^2+D*p.2^2+2*a*max 0 (-(-l))*(p.2-p.1)<1
        then |p.2| else 0) = _
    simp only [F,neg_neg,max_eq_left (neg_nonpos.mpr hl.le),max_eq_right hl.le,sub_nonpos]
  rw [hMass,hmap]
  congr 1
  change (∫ p, (F ∘ S) p ∂(volume : Measure ℝ).prod volume) = _
  rw [integral_prod_symm (F ∘ S) hSI, intervalIntegral.integral_of_le hQ,
    ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  let shift := D/B*q
  let R := (1-a*q^2-2*a*l*q)/B
  let r := √R
  have hSquare (u : ℝ) : H*u^2+D*(u+q)^2+2*a*l*q = B*(u+shift)^2+a*q^2+2*a*l*q := by
    dsimp [B,a,shift]
    field_simp [(add_pos hH hD).ne']
    ring
  have hWeight (u : ℝ) : u+q = u+shift+m*q := by
    dsimp [shift,m,B]
    field_simp [(add_pos hH hD).ne']
    ring
  have hGap : 1-a*q^2-2*a*l*q = (Q-q)*(a*(Q+q)+2*a*l) := by
    linear_combination -hroot
  have hPosFactor (hq : 0 ≤ q) : 0 < a*(Q+q)+2*a*l :=
    add_pos_of_nonneg_of_pos (mul_nonneg ha.le (add_nonneg hQ hq)) (by positivity)
  change (∫ u : ℝ, F (S (u,q))) = _
  have hSection (u : ℝ) : F (S (u,q)) =
      if 0 ≤ q ∧ (u+shift)^2 < R then |u+shift+m*q| else 0 := by
    change (if u ≤ u+q ∧ H*u^2+D*(u+q)^2+2*a*l*(u+q-u)<1 then |u+q| else 0) = _
    have he : H*u^2+D*(u+q)^2+2*a*l*(u+q-u)<1 ↔ (u+shift)^2 < R := by
      rw [add_sub_cancel_left, hSquare]
      change _ ↔ _ < (1-a*q^2-2*a*l*q)/B
      rw [lt_div_iff₀ hB]
      constructor <;> intro h <;> linarith only [h]
    simp only [le_add_iff_nonneg_right, he]
    rw [hWeight]
  simp_rw [hSection]
  by_cases hq : q ∈ Icc 0 Q
  · have hR : 0 ≤ R := by
      change 0 ≤ (1-a*q^2-2*a*l*q)/B
      rw [hGap]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hq.2) (hPosFactor hq.1).le) hB.le
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r^2 = R := Real.sq_sqrt hR
    have hIn (u : ℝ) : (u+shift)^2 < R ↔ u ∈ Ioo (-r-shift) (r-shift) := by
      rw [← hr2,sq_lt_sq,abs_of_nonneg hr0,abs_lt]
      exact ⟨fun h => ⟨by linarith only [h.1],by linarith only [h.2]⟩,
        fun h => ⟨by have := h.1; linarith only [this],by have := h.2; linarith only [this]⟩⟩
    rw [indicator_of_mem (show q ∈ Icc 0 (activeSupportEdge a l) from hq)]
    simp only [hq.1,true_and,hIn]
    have hind : (fun u : ℝ => if u ∈ Ioo (-r-shift) (r-shift) then |u+shift+m*q| else 0) =
        (Ioo (-r-shift) (r-shift)).indicator (fun u => |u+shift+m*q|) := by
      classical
      ext u
      by_cases hu : u ∈ Ioo (-r-shift) (r-shift) <;> simp [hu]
    rw [hind, integral_indicator measurableSet_Ioo]
    have hor : -r-shift ≤ r-shift := by linarith only [hr0]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hor]
    have hTranslate := intervalIntegral.integral_comp_add_right
      (f := fun u : ℝ => |u + m*q|) (a := -r-shift) (b := r-shift) shift
    simp only [sub_add_cancel] at hTranslate
    rw [hTranslate,integral_abs_translated_section hr0 (mul_nonneg hm hq.1),hr2]
  · rw [indicator_of_notMem (show q ∉ Icc 0 (activeSupportEdge a l) from hq)]
    have hout (u : ℝ) : ¬ (0 ≤ q ∧ (u+shift)^2 < R) := by
      rintro ⟨hq0,hu⟩
      have hqgt : Q < q := lt_of_not_ge fun h => hq ⟨hq0,h⟩
      have hneg : R < 0 := by
        change (1-a*q^2-2*a*l*q)/B < 0
        rw [hGap]
        exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hqgt) (hPosFactor hq0)) hB
      exact hneg.not_ge ((sq_nonneg _).trans hu.le)
    simp [hout]

/-- The cubic correction to the active endpoint of the weighted contact profile. -/
theorem contact_profile_active_cubic {H D k G : ℝ}
    (hH : 0 < H) (hD : 0 < D) (hG : 0 < G) :
    Tendsto (fun l : ℝ => l^3 * (contactProfileMass H D k G (-l) - 2*k/(G*H*l)))
      atTop (𝓝 (k*(H+D)*(H-D)/(3*G*H^2*D^2))) := by
  let B := H+D
  let a := H*D/B
  let m := H/B
  have hB : 0 < B := add_pos hH hD
  have ha : 0 < a := by change 0 < H*D/B; positivity
  have hm : 0 ≤ m := div_nonneg hH.le hB.le
  have hlim := (active_section_cubic ha hB hm).const_mul (8*D*k/G)
  have hconst : (8*D*k/G)*((m^2-a/B)/(24*a^3)) = k*(H+D)*(H-D)/(3*G*H^2*D^2) := by
    dsimp [m,a,B]
    field_simp [hH.ne',hD.ne',hG.ne',(add_pos hH hD).ne']
    ring
  rw [hconst] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
  rw [active_profile_sections hH hD hl]
  have hlead : (8*D*k/G)*(1/(4*a*B*l)) = 2*k/(G*H*l) := by
    dsimp [a,B]
    field_simp [hH.ne',hD.ne',hG.ne',hl.ne',(add_pos hH hD).ne']
    ring
  dsimp only
  rw [← hlead]
  ring

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileActiveCubic
