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
private def activeSupportEdge (a l : ℝ) : ℝ :=
  1 / (a * (√(l^2 + 1/a) + l))

private theorem activeSupportEdge_pos {a l : ℝ} (ha : 0 < a) (hl : 0 < l) :
    0 < activeSupportEdge a l := by
  unfold activeSupportEdge
  positivity

private theorem activeSupportEdge_equation {a l : ℝ} (ha : 0 < a) (hl : 0 < l) :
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

private theorem tendsto_mul_activeSupportEdge {a : ℝ} (ha : 0 < a) :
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
  have harea : Q/B-a*l*Q^2/B+(m^2-a/B)*Q^3/3 =
      Q/(2*B)+(m^2/3+a/(6*B))*Q^3 := by
    field_simp [hB.ne']
    linear_combination -18 * Q * hroot
  have hfirst : Q/(2*B)-1/(4*a*B*l) = -Q^2/(4*B*l) := by
    field_simp [ha.ne', hB.ne', hl.ne']
    nlinarith only [hroot]
  rw [harea, add_sub_right_comm, hfirst]
  field_simp [hB.ne', hl.ne']
  ring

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
    have hqQ := hq.2.trans hTQ
    by_cases hTzero : Q ≤ width
    · have hTdef : T = 0 := max_eq_left (sub_nonpos.mpr hTzero)
      have hq0 : q = 0 := le_antisymm (hTdef ▸ hq.2) hq.1
      simp [loss, hq0, show 0 ≤ r 0 from Real.sqrt_nonneg _]
    · have hTdef : T = Q - width := max_eq_right (sub_nonneg.mpr (le_of_not_ge hTzero))
      have hgap : width ≤ Q-q := by
        linarith only [hTdef ▸ hq.2]
      have hq2 : q^2 ≤ Q^2 := pow_le_pow_left₀ hq.1 hqQ 2
      have hpoly : B*(m*Q)^2 ≤ 1-a*q^2-2*a*l*q := by
        have hmult := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ 2*a*l)
        have hw : (2*a*l)*width = B*(m*Q)^2 := by
          dsimp [width]
          field_simp [ha.ne', hl.ne']
        rw [hw] at hmult
        have hquad := mul_le_mul_of_nonneg_left hq2 ha.le
        linarith only [hmult, hquad, hQroot]
      have hnorm : (m*Q)^2 ≤ (1-a*q^2-2*a*l*q)/B :=
        (le_div_iff₀ hB).2 (by simpa [mul_comm] using hpoly)
      have hrQ : m*Q ≤ r q := by
        apply (Real.le_sqrt (mul_nonneg hm hQ) (le_trans (sq_nonneg _) hnorm)).2
        exact hnorm
      have hqr : m*q ≤ r q := (mul_le_mul_of_nonneg_left hqQ hm).trans hrQ
      simp [loss, max_eq_left (sub_nonpos.mpr hqr)]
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

private theorem active_core_integral (a B l m Q : ℝ) (hB : B ≠ 0) :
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
private theorem active_profile_sections {H D k G l : ℝ} (hH : 0 < H) (hD : 0 < D)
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

private theorem active_polynomial_quintic {a B m : ℝ} (ha : 0 < a) (hB : 0 < B) :
    Tendsto (fun l : ℝ =>
      let Q := activeSupportEdge a l
      l^5 * (Q/B-a*l*Q^2/B+(m^2-a/B)*Q^3/3
        -1/(4*a*B*l) - (m^2-a/B)/(24*a^3*l^3)))
      atTop (𝓝 (1/(64*B*a^3)-m^2/(32*a^4))) := by
  let u := 1/(2*a)
  let c := m^2/3+a/(6*B)
  let x := fun l => l*activeSupportEdge a l
  have hx : Tendsto x atTop (𝓝 u) := tendsto_mul_activeSupportEdge ha
  have hlim := ((((hx.pow 2).mul (hx.add_const u)).const_mul (1/(8*B))).sub
    (((hx.pow 2).mul (((hx.pow 2).add (hx.mul_const u)).add_const (u^2))).const_mul (c/2)))
  have hcoeff :
      1/(8*B)*(u^2*(u+u)) - c/2*(u^2*(u^2+u*u+u^2)) =
        1/(64*B*a^3)-m^2/(32*a^4) := by
    dsimp [u,c]
    field_simp [ha.ne',hB.ne']
    ring
  rw [hcoeff] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
  let Q := activeSupportEdge a l
  have hroot : a*Q^2+2*a*l*Q = 1 := activeSupportEdge_equation ha hl
  have hxalg : l^2*(x l-u) = -(x l)^2/2 := by
    dsimp [x,u]
    change l^2*(l*Q-1/(2*a)) = -(l*Q)^2/2
    field_simp [ha.ne']
    linear_combination hroot
  have harea : Q/B-a*l*Q^2/B+(m^2-a/B)*Q^3/3 = Q/(2*B)+c*Q^3 := by
    dsimp [c]
    field_simp [hB.ne']
    linear_combination -18 * Q * hroot
  have hcubic : c*u^3-u^2/(4*B) = (m^2-a/B)/(24*a^3) := by
    dsimp [c,u]
    field_simp [ha.ne',hB.ne']
    ring
  have hscaled :
      l^5*(Q/(2*B)+c*Q^3-1/(4*a*B*l) - (m^2-a/B)/(24*a^3*l^3)) =
      l^2*(c*((x l)^3-u^3)-((x l)^2-u^2)/(4*B)) := by
    have hfirst : Q/(2*B)-1/(4*a*B*l) = -Q^2/(4*B*l) := by
      field_simp [ha.ne',hB.ne',hl.ne']
      nlinarith only [hroot]
    rw [add_sub_right_comm, hfirst]
    rw [show (m^2-a/B)/(24*a^3*l^3) = ((m^2-a/B)/(24*a^3))/l^3 by ring, ← hcubic]
    dsimp [x]
    field_simp [hB.ne',hl.ne']
    ring
  change 1/(8*B)*((x l)^2*(x l+u)) - c/2*((x l)^2*((x l)^2+x l*u+u^2)) =
    l^5*(Q/B-a*l*Q^2/B+(m^2-a/B)*Q^3/3-1/(4*a*B*l)-(m^2-a/B)/(24*a^3*l^3))
  rw [harea,hscaled]
  calc
    _ = -(c*((x l)^2+x l*u+u^2)-(x l+u)/(4*B))*((x l)^2/2) := by ring
    _ = (c*((x l)^2+x l*u+u^2)-(x l+u)/(4*B))*(l^2*(x l-u)) := by rw [hxalg]; ring
    _ = _ := by ring

private theorem tendsto_scaled_clip_kernel {a B m z : ℝ} (ha : 0 < a) :
    Tendsto (fun l : ℝ =>
      let s := l⁻¹
      let y := l * activeSupportEdge a l
      (max 0 (m*(y-z*s^2)-√(z*(2*a+a*(2*y*s^2-z*s^4))/B)))^2)
      atTop (𝓝 ((max 0 (m/(2*a)-√(z*(2*a)/B)))^2)) := by
  let u := 1/(2*a)
  have hqs : Tendsto (fun l : ℝ => (l*activeSupportEdge a l,l⁻¹)) atTop (𝓝 (u,0)) :=
    (tendsto_mul_activeSupportEdge ha).prodMk_nhds tendsto_inv_atTop_zero
  let f (p : ℝ × ℝ) :=
    (max 0 (m*(p.1-z*p.2^2)-√(z*(2*a+a*(2*p.1*p.2^2-z*p.2^4))/B)))^2
  have hf : Continuous f := by unfold f; fun_prop
  have h := hf.continuousAt.tendsto.comp hqs
  change Tendsto (fun l : ℝ => f (l*activeSupportEdge a l,l⁻¹)) atTop (𝓝 (f (u,0))) at h
  have htarget : f (u,0) = (max 0 (m/(2*a)-√(z*(2*a)/B)))^2 := by
    simp [f,u,div_eq_mul_inv]
  rw [htarget] at h
  exact h

private theorem integral_square_sqrt_gap {u : ℝ} (hu : 0 < u) :
    (∫ x in (0:ℝ)..u^2, (u-√x)^2) = u^4/6 := by
  let f (x : ℝ) := u^2-2*u*√x
  have hfc : Continuous f := by unfold f; fun_prop
  have hc : Continuous (fun x : ℝ => 2*u*√x) := by fun_prop
  have hconst : Continuous (fun _ : ℝ => u^2) := continuous_const
  have hid : Continuous (fun x : ℝ => x) := continuous_id
  have h0 : (∫ x in (0:ℝ)..u^2, (u-√x)^2) =
      ∫ x in (0:ℝ)..u^2, f x+x := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx0 := (uIcc_of_le (sq_nonneg u) ▸ hx).1
    dsimp [f]
    linear_combination Real.sq_sqrt hx0
  have hSqrt : (∫ x in (0:ℝ)..u^2, √x) = 2*u^3/3 := by
    simp_rw [Real.sqrt_eq_rpow]
    rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 1/2))]
    have hr : (u^2)^((1:ℝ)/2+1) = u^3 := by
      rw [Real.rpow_add_one (pow_ne_zero _ hu.ne'), ← Real.sqrt_eq_rpow, Real.sqrt_sq hu.le]
      ring
    rw [hr, Real.zero_rpow (by norm_num : (1:ℝ)/2+1 ≠ 0)]
    ring
  rw [h0, intervalIntegral.integral_add (hfc.intervalIntegrable 0 (u^2))
    (hid.intervalIntegrable 0 (u^2)), integral_id]
  change (∫ x in (0:ℝ)..u^2, u^2-2*u*√x)+( ((u^2)^2-0^2)/2 ) = _
  rw [intervalIntegral.integral_sub (hconst.intervalIntegrable 0 (u^2))
    (hc.intervalIntegrable 0 (u^2)), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, hSqrt, smul_eq_mul]
  ring

private theorem active_quintic_limit_moment {u c : ℝ} (hu : 0 < u) (hc : 0 < c) :
    (∫ x in (0:ℝ)..u^2/c, (max 0 (u-√(c*x)))^2) = u^4/(6*c) := by
  have h0 : 0 ≤ u^2/c := div_nonneg (sq_nonneg u) hc.le
  have hf : (∫ x in (0:ℝ)..u^2/c, (max 0 (u-√(c*x)))^2) =
      ∫ x in (0:ℝ)..u^2/c, (u-√(c*x))^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le h0] at hx
    have hcx : c*x ≤ u^2 := by
      simpa only [mul_comm] using (le_div_iff₀ hc).1 hx.2
    have hs : √(c*x) ≤ u := (Real.sqrt_le_left hu.le).2 hcx
    simp only [max_eq_right (sub_nonneg.mpr hs)]
  rw [hf]
  have h := intervalIntegral.integral_comp_mul_left (f := fun x : ℝ => (u-√x)^2)
    (a := 0) (b := u^2/c) hc.ne'
  rw [mul_zero, show c*(u^2/c) = u^2 by field_simp [hc.ne'],
    integral_square_sqrt_gap hu, smul_eq_mul] at h
  rw [h]
  ring

private theorem tendsto_scaled_clip_integral {a B m : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hm : 0 < m) :
    let u := 1/(2*a)
    let U := m*u
    let C := 2*a/B
    let T := U^2/C
    Tendsto (fun l : ℝ =>
      let s := l⁻¹
      let y := l*activeSupportEdge a l
      ∫ z in 0..T, (max 0 (m*(y-z*s^2)-√(z*(2*a+a*(2*y*s^2-z*s^4))/B)))^2)
      atTop (𝓝 (U^4/(6*C))) := by
  intro u U C T
  have hu : 0 < u := by dsimp [u]; positivity
  have hU : 0 < U := mul_pos hm hu
  have hC : 0 < C := by dsimp [C]; positivity
  have hT : 0 ≤ T := div_nonneg (sq_nonneg _) hC.le
  let F (l z : ℝ) :=
    let s := l⁻¹
    let y := l*activeSupportEdge a l
    (max 0 (m*(y-z*s^2)-√(z*(2*a+a*(2*y*s^2-z*s^4))/B)))^2
  let G (z : ℝ) := (max 0 (U-√(C*z)))^2
  have hpoint (z : ℝ) : Tendsto (fun l => F l z) atTop (𝓝 (G z)) := by
    simpa only [F,G,U,u,C, mul_one_div, div_mul_eq_mul_div, mul_comm (2*a) z]
      using (tendsto_scaled_clip_kernel (B := B) (m := m) (z := z) ha)
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  have hF : ∀ l, Continuous (F l) := by
    intro l
    unfold F
    dsimp only
    fun_prop
  have hI : Integrable (fun _ : ℝ => U^2) μ := integrableOn_const measure_Ioc_lt_top.ne
  have hDom : ∀ᶠ l : ℝ in atTop, ∀ᵐ z ∂μ, ‖F l z‖ ≤ U^2 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
    have hyu : l*activeSupportEdge a l ≤ u := by
      let Q := activeSupportEdge a l
      have hroot : a*Q^2+2*a*l*Q = 1 := activeSupportEdge_equation ha hl
      apply (le_div_iff₀ (show 0 < 2*a by positivity)).2
      have hnonneg := mul_nonneg ha.le (sq_nonneg Q)
      change l*Q*(2*a) ≤ 1
      nlinarith only [hroot,hnonneg]
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := T))] with z hz
    have hz0 : 0 ≤ z := hz.1.le
    have hinner : m*(l*activeSupportEdge a l-z*l⁻¹^2) -
        √(z*(2*a+a*(2*(l*activeSupportEdge a l)*l⁻¹^2-z*l⁻¹^4))/B) ≤ U := by
      apply (sub_le_self _ (Real.sqrt_nonneg _)).trans
      apply mul_le_mul_of_nonneg_left _ hm.le
      exact (sub_le_self _ (mul_nonneg hz0 (sq_nonneg _))).trans hyu
    dsimp only [F]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_max_left _ _) (max_le hU.le hinner) 2
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (fun _ : ℝ => U^2)
    (Eventually.of_forall fun l => (hF l).aestronglyMeasurable) hDom hI
    (Eventually.of_forall hpoint)
  change Tendsto (fun l => ∫ z in Ioc 0 T, F l z) atTop (𝓝 (∫ z in Ioc 0 T, G z)) at hlim
  have hG : (∫ z in Ioc 0 T, G z) = U^4/(6*C) := by
    rw [← intervalIntegral.integral_of_le hT]
    exact active_quintic_limit_moment hU hC
  rw [hG] at hlim
  change Tendsto (fun l => ∫ z in 0..T, F l z) _ _
  simpa only [intervalIntegral.integral_of_le hT] using hlim

private theorem tendsto_active_thin_tail_quintic {a B m : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hm : 0 < m) :
    Tendsto (fun l : ℝ =>
      l^5*(∫ q in 0..activeSupportEdge a l,
        (max 0 (m*q-√((1-a*q^2-2*a*l*q)/B)))^2))
      atTop (𝓝 (B*m^4/(192*a^5))) := by
  let u := 1/(2*a)
  let U := m*u
  let C := 2*a/B
  let T := U^2/C
  have hu : 0 < u := by dsimp [u]; positivity
  have hU : 0 < U := mul_pos hm hu
  have hC : 0 < C := by dsimp [C]; positivity
  have hT : 0 ≤ T := div_nonneg (sq_nonneg _) hC.le
  have hlim := tendsto_scaled_clip_integral ha hB hm
  have hconst : U^4/(6*C) = B*m^4/(192*a^5) := by
    dsimp [U,u,C]
    field_simp [ha.ne',hB.ne']
    ring
  change Tendsto _ atTop (𝓝 (U^4/(6*C))) at hlim
  rw [hconst] at hlim
  apply hlim.congr'
  have hy := tendsto_mul_activeSupportEdge ha
  have hsmall : Tendsto (fun l : ℝ => T*l⁻¹^2) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul T
  have hhalf : 0 < u/2 := by positivity
  have hhalf' : u/2 < u := by linarith only [hu]
  filter_upwards [eventually_gt_atTop (0:ℝ), hy.eventually_const_lt hhalf',
    hsmall.eventually_lt_const hhalf] with l hl hylo hzhi
  let Q := activeSupportEdge a l
  let A := Q-T/l^3
  let loss (q : ℝ) := (max 0 (m*q-√((1-a*q^2-2*a*l*q)/B)))^2
  have hQ : 0 < Q := activeSupportEdge_pos ha hl
  have hroot : a*Q^2+2*a*l*Q = 1 := activeSupportEdge_equation ha hl
  have hyhi : l*Q ≤ u := by
    apply (le_div_iff₀ (show 0 < 2*a by positivity)).2
    have hnonneg := mul_nonneg ha.le (sq_nonneg Q)
    nlinarith only [hroot,hnonneg]
  have hA : 0 ≤ A := by
    change 0 ≤ Q-T/l^3
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (pow_pos hl 3)).2
    have ht : T*l⁻¹^2 ≤ l*Q := (hzhi.trans hylo).le
    rw [inv_pow, ← div_eq_mul_inv] at ht
    have h := (div_le_iff₀ (pow_pos hl 2)).1 ht
    convert h using 1
    ring
  have hAQ : A ≤ Q := sub_le_self _ (div_nonneg hT (pow_nonneg hl.le 3))
  have henergy (q : ℝ) :
      1-a*q^2-2*a*l*q = (Q-q)*(a*(Q+q)+2*a*l) := by
    linear_combination -hroot
  have hwidth : (m*Q)^2 ≤ (T/l^3)*(2*a*l)/B := by
    have hmul : m*(l*Q) ≤ U := mul_le_mul_of_nonneg_left hyhi hm.le
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ m*(l*Q)) hmul 2
    have hcalc : (T/l^3)*(2*a*l)/B * l^2 = U^2 := by
      dsimp [T,C]
      field_simp [hl.ne',ha.ne',hB.ne']
    apply (le_of_mul_le_mul_right _ (pow_pos hl 2))
    rw [hcalc]
    convert hs using 1
    ring
  have hzero : (∫ q in 0..A, loss q) = 0 := by
    conv_rhs => rw [← intervalIntegral.integral_zero (a := 0) (b := A) (μ := volume)]
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hA] at hq
    have hqQ : q ≤ Q := hq.2.trans hAQ
    have hdiff : T/l^3 ≤ Q-q := by
      have h := hq.2
      change q ≤ Q-T/l^3 at h
      linarith only [h]
    have hsq : (m*Q)^2 ≤ (1-a*q^2-2*a*l*q)/B := by
      rw [henergy]
      apply hwidth.trans
      gcongr
      exact le_add_of_nonneg_left (mul_nonneg ha.le (add_nonneg hQ.le hq.1))
    have hradius : m*Q ≤ √((1-a*q^2-2*a*l*q)/B) :=
      (Real.le_sqrt (by positivity) ((sq_nonneg _).trans hsq)).2 hsq
    have hqrad : m*q ≤ √((1-a*q^2-2*a*l*q)/B) :=
      (mul_le_mul_of_nonneg_left hqQ hm.le).trans hradius
    simp [loss, max_eq_left (sub_nonpos.mpr hqrad)]
  have hcont : Continuous loss := by unfold loss; fun_prop
  have htrunc : (∫ q in 0..Q, loss q) = ∫ q in A..Q, loss q := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 A) (hcont.intervalIntegrable A Q), hzero, zero_add]
  have hsubst : (∫ z in 0..T, loss (Q-z/l^3)) = l^3 * ∫ q in A..Q, loss q := by
    let f (x : ℝ) := loss (Q-x)
    change (∫ z in (0:ℝ)..T, f (z/l^3)) = _
    rw [intervalIntegral.integral_comp_div f (pow_ne_zero _ hl.ne'), zero_div, smul_eq_mul]
    dsimp [f]
    rw [intervalIntegral.integral_comp_sub_left, sub_zero]
  let F (z : ℝ) :=
    (max 0 (m*(l*Q-z*l⁻¹^2)-√(z*(2*a+a*(2*(l*Q)*l⁻¹^2-z*l⁻¹^4))/B)))^2
  have hscaled (z : ℝ) : F z = l^2*loss (Q-z/l^3) := by
    let q := Q-z/l^3
    let R := (1-a*q^2-2*a*l*q)/B
    let R' := z*(2*a+a*(2*(l*Q)*l⁻¹^2-z*l⁻¹^4))/B
    have hq : l*q = l*Q-z*l⁻¹^2 := by
      dsimp [q]
      field_simp [hl.ne']
    have hr : l^2*R = R' := by
      dsimp [R,R']
      rw [henergy]
      dsimp [q]
      field_simp [hl.ne',hB.ne']
      ring
    have hrootScale : √R' = l*√R := by
      rw [← hr, Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl.le]
    change (max 0 (m*(l*Q-z*l⁻¹^2)-√R'))^2 = l^2*(max 0 (m*q-√R))^2
    rw [← hq,hrootScale,show m*(l*q)-l*√R = l*(m*q-√R) by ring]
    have hmax := mul_max_of_nonneg (0:ℝ) (m*q-√R) hl.le
    rw [mul_zero] at hmax
    rw [← hmax,mul_pow]
  change (∫ z in 0..T, F z) = l^5*(∫ q in 0..Q, loss q)
  simp_rw [hscaled]
  rw [intervalIntegral.integral_const_mul,hsubst,htrunc]
  ring

/-- The fifth-order correction to the tilted contact profile. -/
theorem contact_profile_active_quintic {H D k G : ℝ}
    (hH : 0 < H) (hD : 0 < D) (hG : 0 < G) :
    let c3 := k*(H+D)*(H-D)/(3*G*H^2*D^2)
    Tendsto (fun l : ℝ => l^5*(contactProfileMass H D k G (-l)-2*k/(G*H*l)-c3/l^3))
      atTop (𝓝 (k*(H+D)^2*(3*D^2-6*H*D-H^2)/(24*G*H^3*D^4))) := by
  intro c3
  let B := H+D
  let a := H*D/B
  let m := H/B
  let β := 8*D*k/G
  have hB : 0 < B := add_pos hH hD
  have ha : 0 < a := by change 0 < H*D/B; positivity
  have hm : 0 < m := div_pos hH hB
  have hmain := active_polynomial_quintic (m := m) ha hB
  have htail := tendsto_active_thin_tail_quintic ha hB hm
  have hlim := (hmain.sub htail).const_mul β
  have hc5 :
      β*(1/(64*B*a^3)-m^2/(32*a^4)-B*m^4/(192*a^5)) =
        k*(H+D)^2*(3*D^2-6*H*D-H^2)/(24*G*H^3*D^4) := by
    dsimp [β,m,a,B]
    field_simp [hH.ne',hD.ne',hG.ne',(add_pos hH hD).ne']
    ring
  rw [hc5] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
  let Q := activeSupportEdge a l
  let f (q : ℝ) := (1-a*q^2-2*a*l*q)/B+(m*q)^2
  let loss (q : ℝ) := (max 0 (m*q-√((1-a*q^2-2*a*l*q)/B)))^2
  have hlead : β*(1/(4*a*B*l)) = 2*k/(G*H*l) := by
    dsimp [β,a,B]
    field_simp [hH.ne',hD.ne',hG.ne',hl.ne',(add_pos hH hD).ne']
    ring
  have hc3 : β*((m^2-a/B)/(24*a^3)) = c3 := by
    dsimp [β,m,a,B,c3]
    field_simp [hH.ne',hD.ne',hG.ne',(add_pos hH hD).ne']
    ring
  have hF : Continuous f := by unfold f; fun_prop
  have hLoss : Continuous loss := by unfold loss; fun_prop
  have hI : (∫ q in 0..Q, f q) = Q/B-a*l*Q^2/B+(m^2-a/B)*Q^3/3 :=
    active_core_integral a B l m Q hB.ne'
  have hMass : contactProfileMass H D k G (-l) =
      β*((∫ q in 0..Q, f q)-(∫ q in 0..Q, loss q)) := by
    rw [active_profile_sections hH hD hl]
    change β * (∫ q in 0..Q, f q-loss q) = _
    rw [intervalIntegral.integral_sub (hF.intervalIntegrable 0 Q)
      (hLoss.intervalIntegrable 0 Q)]
  change β*(l^5*(Q/B-a*l*Q^2/B+(m^2-a/B)*Q^3/3-1/(4*a*B*l)-
      (m^2-a/B)/(24*a^3*l^3))-l^5*(∫ q in 0..Q, loss q)) =
    l^5*(contactProfileMass H D k G (-l)-2*k/(G*H*l)-c3/l^3)
  rw [hMass, hI, ← hlead, ← hc3]
  ring

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileActiveCubic
