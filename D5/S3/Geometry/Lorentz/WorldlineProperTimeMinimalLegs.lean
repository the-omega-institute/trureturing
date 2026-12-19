/- GID: D5/S3/Geometry/Lorentz/WorldlineProperTimeMinimalLegs
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/WorldlineProperTimeMinimalLegs
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The sharp minimum number of positive-duration legs at fixed velocity moments. -/

import D5.S3.Geometry.Lorentz.WorldlineProperTimeMoments
import Mathlib.Topology.Order.IntermediateValue

/-! Omega original.

# Minimum leg count at prescribed velocity moments -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Lorentz.WorldlineProperTimeMinimalLegs

open WorldlineProperTimeMoments
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A positive-duration causal path with the stated normalized moments and clock. -/
def Realizes (m : E) (s h : ℝ) (p : List (ℝ × E)) : Prop :=
  Causal p ∧ (∀ z ∈ p, 0 < z.1) ∧ weightedSum p id = m ∧
    weightedSum p (fun v => ‖v‖ ^ 2) = s ∧ properTime p = h

/-- The lower endpoint with two positive-duration legs when the variance is positive. -/
def twoLegLower (a s : ℝ) : ℝ :=
  (1 - a) * Real.sqrt ((1 - s) / (1 - 2 * a + s))

/-- A unit direction supports the path if every velocity is a signed multiple of it. -/
def Along (e : E) (p : List (ℝ × E)) : Prop :=
  ∀ z ∈ p, ∃ x : ℝ, z.2 = x • e

/-- Three legs realize the data, and every realizing path has at least three legs. -/
def MinimumThree (m : E) (s h : ℝ) : Prop :=
  (∃ p, p.length = 3 ∧ Realizes m s h p) ∧
    ∀ p, Realizes m s h p → 3 ≤ p.length

private theorem centered_sum (p : List (ℝ × E)) (m : E) :
    weightedSum p (fun v => ‖v - m‖ ^ 2) =
      weightedSum p (fun v => ‖v‖ ^ 2) -
        2 * ⟪weightedSum p id, m⟫ + (p.map Prod.fst).sum * ‖m‖ ^ 2 := by
  induction p with
  | nil => simp [weightedSum]
  | cons z p ih =>
    simp only [weightedSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [norm_sub_sq_real, inner_add_left, real_inner_smul_left, ih]
    simp only [id_eq, smul_eq_mul]
    ring

/-- A singleton gives exactly the zero-variance data. In this class, every realizing
path has velocity equal to the mean on every leg. -/
theorem one_leg_iff (m : E) (s h : ℝ) :
    ((∃ p, p.length = 1 ∧ Realizes m s h p) ↔
      s = ‖m‖ ^ 2 ∧ s ≤ 1 ∧ h = Real.sqrt (1 - s)) ∧
    (s = ‖m‖ ^ 2 → ∀ p, Realizes m s h p → ∀ z ∈ p, z.2 = m) := by
  constructor
  · constructor
    · rintro ⟨p, hp, hreal⟩
      obtain ⟨⟨w, v⟩, rfl⟩ := List.length_eq_one_iff.mp hp
      rcases hreal with ⟨⟨hv, hw⟩, _, hm, hs, hh⟩
      have hw1 : w = 1 := by simpa using hw
      subst w
      have hvm : v = m := by simpa [weightedSum] using hm
      subst v
      have hs' : ‖m‖ ^ 2 = s := by simpa [weightedSum] using hs
      have hm1 := (hv (1, m) (by simp)).2
      refine ⟨hs'.symm, by nlinarith [norm_nonneg m], ?_⟩
      simpa [properTime, weightedSum, clock, hs'] using hh.symm
    · rintro ⟨rfl, hs, rfl⟩
      have hm : ‖m‖ ≤ 1 := by nlinarith [norm_nonneg m]
      exact ⟨[(1, m)], by simp, by simp [Realizes, Causal, properTime, weightedSum, clock, hm]⟩
  · rintro rfl p ⟨hp, hpos, hm, hs, _⟩ z hz
    have hz0 : weightedSum p (fun v => ‖v - m‖ ^ 2) = 0 := by
      rw [centered_sum, hm, hs, hp.2, real_inner_self_eq_norm_sq]
      ring
    have hall : ∀ y ∈ p.map (fun z => z.1 * ‖z.2 - m‖ ^ 2), 0 ≤ y := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
      exact mul_nonneg (hp.1 u hu).1 (sq_nonneg _)
    simp only [weightedSum, smul_eq_mul] at hz0
    have hzero := List.all_zero_of_le_zero_le_of_sum_eq_zero hall hz0
      (List.mem_map.mpr ⟨z, hz, rfl⟩ :
        z.1 * ‖z.2 - m‖ ^ 2 ∈ p.map (fun z => z.1 * ‖z.2 - m‖ ^ 2))
    have hsq := (mul_eq_zero.mp hzero).resolve_left (hpos z hz).ne'
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private theorem signed_endpoint {a s : ℝ} (ha : 0 ≤ a) (hv : a ^ 2 < s) (hs : s ≤ 1) :
    let q := (a - s) / (1 - a)
    a < 1 ∧ -1 ≤ q ∧ q < a ∧ s = a - (1 - a) * q ∧
      twoLegLower a s = ((1 - a) / (1 - q)) * clock q ∧
      twoLegLower a s * clock q = 1 - s := by
  dsimp only
  let q := (a - s) / (1 - a)
  have ha1 : a < 1 := by nlinarith
  have hb := sub_pos.mpr ha1
  have hq0 : -1 ≤ q := (le_div_iff₀ hb).2 (by linarith)
  have hqa : q < a := (div_lt_iff₀ hb).2 (by nlinarith)
  have hq1 := hqa.trans ha1
  have hrel : s = a - (1 - a) * q := by
    dsimp [q]
    rw [mul_div_cancel₀ _ hb.ne']
    ring
  have hden : 1 - 2 * a + s = (1 - a) * (1 - q) := by rw [hrel]; ring
  have hnum : 1 - s = (1 - a) * (1 + q) := by rw [hrel]; ring
  have hd := (sub_pos.mpr hq1).ne'
  have hratio : (1 - s) / (1 - 2 * a + s) = (1 - q ^ 2) / (1 - q) ^ 2 := by
    rw [hnum, hden]
    field_simp [hb.ne', hd]
    ring
  have hq2 : 0 ≤ 1 - q ^ 2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hq1.le) (show 0 ≤ 1 + q by linarith)
    nlinarith
  have hH : twoLegLower a s = (1 - a) / (1 - q) * clock q := by
    rw [twoLegLower, hratio, Real.sqrt_div hq2, Real.sqrt_sq (sub_nonneg.mpr hq1.le)]
    unfold clock
    ring
  refine ⟨ha1, hq0, hqa, hrel, hH, ?_⟩
  change twoLegLower a s * clock q = 1 - s
  rw [hH, mul_assoc, ← pow_two, show clock q ^ 2 = 1 - q ^ 2 from Real.sq_sqrt hq2, hnum]
  field_simp [hd]
  ring

private theorem clock_sq_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    clock x ^ 2 = 1 - x ^ 2 := by
  apply Real.sq_sqrt
  rw [abs_le] at hx
  nlinarith [mul_nonneg (show 0 ≤ 1 + x by linarith) (sub_nonneg.mpr hx.2)]

private theorem ordered_pair_bound {x y : E} {w v s : ℝ}
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hn : w + v = 1) (hxy : ‖x‖ ≤ ‖y‖) (hy : ‖y‖ ≤ 1)
    (hs : w * ‖x‖ ^ 2 + v * ‖y‖ ^ 2 = s) :
    s ≤ ‖w • x + v • y‖ + (1 - ‖w • x + v • y‖) * ‖x‖ := by
  let a := ‖w • x + v • y‖
  have hrev := norm_sub_norm_le (v • y) (-(w • x))
  rw [norm_neg, sub_neg_eq_add, add_comm (v • y), norm_smul, norm_smul,
    Real.norm_of_nonneg hw, Real.norm_of_nonneg hv] at hrev
  have hfactor : s = ‖x‖ * ‖y‖ + (‖y‖ - ‖x‖) * (v * ‖y‖ - w * ‖x‖) := by
    rw [← hs]
    linear_combination (‖x‖ * ‖y‖) * hn
  calc
    s ≤ ‖x‖ * ‖y‖ + (‖y‖ - ‖x‖) * a := by
      rw [hfactor]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hrev (sub_nonneg.mpr hxy)) _
    _ ≤ a + (1 - a) * ‖x‖ := by
      nlinarith [mul_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg (w • x + v • y)))
        (sub_nonneg.mpr hy)]

private theorem pair_clock_bound {x y : E} {w v s : ℝ}
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hn : w + v = 1)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hs : w * ‖x‖ ^ 2 + v * ‖y‖ ^ 2 = s)
    (hvar : ‖w • x + v • y‖ ^ 2 < s) (has : ‖w • x + v • y‖ ≤ s) (hs1 : s ≤ 1) :
    twoLegLower ‖w • x + v • y‖ s ≤ w * clock ‖x‖ + v * clock ‖y‖ := by
  let a := ‖w • x + v • y‖
  let q := (a - s) / (1 - a)
  obtain ⟨ha, hq0, hqa, _, hH, hprod⟩ := signed_endpoint (norm_nonneg _) hvar hs1
  change -1 ≤ q at hq0
  change q < a at hqa
  change twoLegLower a s = (1 - a) / (1 - q) * clock q at hH
  have hb := sub_pos.mpr ha
  have hq : q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr has) hb.le
  have H (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hqu : -q ≤ u) :
      1 - u ^ 2 ≤ clock u * clock q := by
    have hsq := clock_sq_of_abs_le_one (abs_of_nonneg hu ▸ hu1)
    have hqsq := clock_sq_of_abs_le_one (abs_le.mpr ⟨hq0, hq.trans zero_le_one⟩)
    have hle : clock u ≤ clock q := by
      apply Real.sqrt_le_sqrt
      nlinarith [mul_nonneg (sub_nonneg.mpr hqu) (add_nonneg hu (neg_nonneg.mpr hq))]
    rw [← hsq, pow_two]
    exact mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
  have hbnd : -q ≤ ‖x‖ ∧ -q ≤ ‖y‖ := by
    rcases le_total ‖x‖ ‖y‖ with h | h
    · have hk := ordered_pair_bound hw hv hn h hy hs
      change s ≤ a + (1 - a) * ‖x‖ at hk
      have hh : -q ≤ ‖x‖ := by
        rw [show -q = (s - a) / (1 - a) by dsimp [q]; ring]
        exact (div_le_iff₀ hb).2 (by linarith)
      exact ⟨hh, hh.trans h⟩
    · have hrev : v • y + w • x = w • x + v • y := add_comm _ _
      have hk := ordered_pair_bound hv hw (by linarith) h hx (by linarith : _ + _ = s)
      rw [hrev] at hk
      change s ≤ a + (1 - a) * ‖y‖ at hk
      have hh : -q ≤ ‖y‖ := by
        rw [show -q = (s - a) / (1 - a) by dsimp [q]; ring]
        exact (div_le_iff₀ hb).2 (by linarith)
      exact ⟨hh.trans h, hh⟩
  have avg : 1 - s ≤ (w * clock ‖x‖ + v * clock ‖y‖) * clock q := by
    linarith [mul_le_mul_of_nonneg_left (H _ (norm_nonneg _) hx hbnd.1) hw,
      mul_le_mul_of_nonneg_left (H _ (norm_nonneg _) hy hbnd.2) hv]
  rcases lt_or_eq_of_le hq0 with hq' | hq'
  · have hc : 0 < clock q := Real.sqrt_pos.2 (by
      nlinarith [mul_pos (show 0 < 1 + q by linarith) (sub_pos.mpr (hqa.trans ha))])
    apply le_of_mul_le_mul_right _ hc
    change twoLegLower a s * clock q = 1 - s at hprod
    rwa [hprod]
  · rw [hH, ← hq']
    simp [clock, mul_nonneg hw (Real.sqrt_nonneg _), mul_nonneg hv (Real.sqrt_nonneg _),
      add_nonneg]

private theorem two_signed_speeds {a s h : ℝ} (ha : 0 ≤ a) (hv : a ^ 2 < s) (hs : s ≤ 1)
    (hH : twoLegLower a s ≤ h) (hU : h ≤ Real.sqrt (1 - s)) :
    ∃ w x y : ℝ, 0 < w ∧ w < 1 ∧ |x| ≤ 1 ∧ |y| ≤ 1 ∧
      w * x + (1 - w) * y = a ∧ w * x ^ 2 + (1 - w) * y ^ 2 = s ∧
      w * clock x + (1 - w) * clock y = h := by
  let V := s - a ^ 2
  let d := Real.sqrt s
  let q := (a - s) / (1 - a)
  obtain ⟨ha1, hq0, hqa, _, hqclock, _⟩ := signed_endpoint ha hv hs
  change twoLegLower a s = (1 - a) / (1 - q) * clock q at hqclock
  have hV : 0 < V := sub_pos.mpr hv
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = s := Real.sq_sqrt ((sq_nonneg _).trans hv.le)
  have had : a < d := by nlinarith
  have hd1 : d ≤ 1 := by nlinarith
  have hda : 0 < d - a := sub_pos.mpr had
  have hab : d - a ≤ 1 - a := by linarith
  let x (b : ℝ) := a + b
  let y (b : ℝ) := a - V / b
  let w (b : ℝ) := V / (V + b ^ 2)
  let f (b : ℝ) := w b * clock (x b) + (1 - w b) * clock (y b)
  have hden (b : ℝ) : 0 < V + b ^ 2 := by positivity
  have hy₀ : y (d - a) = -d := by
    dsimp [y, V]
    field_simp [hda.ne']
    linear_combination hd2
  have hy₁ : y (1 - a) = q := by
    dsimp [y, V, q]
    field_simp [(sub_pos.mpr ha1).ne']
    ring
  have hw₁ : 1 - w (1 - a) = (1 - a) / (1 - q) := by
    have hfactor : V + (1 - a) ^ 2 = (1 - a) * (1 - q) := by
      dsimp [V, q]
      field_simp [(sub_pos.mpr ha1).ne']
      ring
    have hw' : 1 - w (1 - a) = (1 - a) ^ 2 / (V + (1 - a) ^ 2) := by
      change 1 - V / (V + (1 - a) ^ 2) = _
      apply (eq_div_iff (hden (1 - a)).ne').2
      rw [sub_mul, one_mul, div_mul_cancel₀ _ (hden (1 - a)).ne']
      ring
    rw [hw', hfactor]
    field_simp [(sub_pos.mpr ha1).ne', (sub_pos.mpr (hqa.trans ha1)).ne']
  have hf₀ : f (d - a) = Real.sqrt (1 - s) := by
    have hx₀ : x (d - a) = d := by dsimp [x]; ring
    simp only [f, hx₀, hy₀, clock, neg_sq, hd2]
    ring
  have hf₁ : f (1 - a) = twoLegLower a s := by
    have hx₁ : x (1 - a) = 1 := by dsimp [x]; ring
    dsimp only [f]
    rw [hx₁, hy₁, hw₁, hqclock]
    norm_num [clock]
  have hc : Continuous clock :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  have hwc : Continuous w := continuous_const.div
    (continuous_const.add (continuous_id.pow 2)) (fun b => (hden b).ne')
  have hxc : Continuous x := continuous_const.add continuous_id
  have hyc : ContinuousOn y (Set.Icc (d - a) (1 - a)) :=
    continuousOn_const.sub (continuousOn_const.div continuousOn_id
      (fun _ hb => (hda.trans_le hb.1).ne'))
  have hfc : ContinuousOn f (Set.Icc (d - a) (1 - a)) :=
    (hwc.continuousOn.mul ((hc.comp hxc).continuousOn)).add
      ((continuousOn_const.sub hwc.continuousOn).mul (hc.comp_continuousOn hyc))
  obtain ⟨b, hb, hfb⟩ := intermediate_value_Icc' hab hfc
    (show h ∈ Set.Icc (f (1 - a)) (f (d - a)) by rw [hf₁, hf₀]; exact ⟨hH, hU⟩)
  have hb0 : 0 < b := hda.trans_le hb.1
  have hmono : MonotoneOn y (Set.Ioi 0) := by
    intro b₁ hb₁ b₂ hb₂ hle
    exact sub_le_sub_left (div_le_div_of_nonneg_left hV.le hb₁ hle) _
  have hy0 : -1 ≤ y b := by
    calc
      -1 ≤ -d := by linarith
      _ = y (d - a) := hy₀.symm
      _ ≤ y b := hmono hda hb0 hb.1
  have hy1 : y b ≤ 1 := by
    calc
      y b ≤ y (1 - a) := hmono hb0 (sub_pos.mpr ha1) hb.2
      _ = q := hy₁
      _ ≤ 1 := (hqa.trans ha1).le
  refine ⟨w b, x b, y b, div_pos hV (hden b), ?_, abs_le.mpr ⟨?_, ?_⟩,
    abs_le.mpr ⟨hy0, hy1⟩, ?_, ?_, hfb⟩
  · exact (div_lt_one (hden b)).2 (lt_add_of_pos_right _ (sq_pos_of_pos hb0))
  · dsimp [x]; linarith
  · dsimp [x]; linarith [hb.2]
  · dsimp [w, x, y]
    field_simp [(hden b).ne', hb0.ne']
    ring
  · dsimp [w, x, y]
    field_simp [(hden b).ne', hb0.ne']
    dsimp [V]
    ring

/-- The exact two-leg interval for positive variance. Its necessity applies in any
direction, and its sufficiency uses a single axis supporting the mean. -/
theorem two_leg_range [Nontrivial E] (m : E) (s h : ℝ) (hv : ‖m‖ ^ 2 < s) :
    ((∃ p, p.length = 2 ∧ Realizes m s h p) ↔
      s ≤ 1 ∧ twoLegLower ‖m‖ s ≤ h ∧ h ≤ Real.sqrt (1 - s)) ∧
    ((∃ p, p.length = 2 ∧ Realizes m s h p) →
      ∃ e : E, ‖e‖ = 1 ∧ ‖m‖ • e = m ∧
        ∃ p, p.length = 2 ∧ Realizes m s h p ∧ Along e p) := by
  have forward (hex : ∃ p, p.length = 2 ∧ Realizes m s h p) :
      s ≤ 1 ∧ twoLegLower ‖m‖ s ≤ h ∧ h ≤ Real.sqrt (1 - s) := by
    obtain ⟨p, hlen, hcausal, _, hm, hs, ht⟩ := hex
    have hs1 := ((properTime_moments m s).2.1.mp ⟨p, hcausal, hm, hs⟩).2
    have hb := (properTime_moments m s).2.2.2 p hcausal hm hs
    refine ⟨hs1, ?_, ht ▸ hb.2.1⟩
    by_cases ha : ‖m‖ ≤ s
    · obtain _ | ⟨⟨w, x⟩, tail⟩ := p
      · simp at hlen
      have htail : tail.length = 1 := by simpa using hlen
      obtain ⟨⟨v, y⟩, rfl⟩ := List.length_eq_one_iff.mp htail
      have hx := hcausal.1 (w, x) (by simp)
      have hy := hcausal.1 (v, y) (by simp)
      have hn : w + v = 1 := by simpa using hcausal.2
      simp only [weightedSum, properTime, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, id_eq, smul_eq_mul] at hm hs ht
      have H := pair_clock_bound hx.1 hy.1 hn hx.2 hy.2 hs (hm ▸ hv) (hm ▸ ha) hs1
      simpa [hm, ht] using H
    · simpa [lower, ha, twoLegLower, ht] using hb.1
  have construct (hb : s ≤ 1 ∧ twoLegLower ‖m‖ s ≤ h ∧ h ≤ Real.sqrt (1 - s)) :
      ∃ e : E, ‖e‖ = 1 ∧ ‖m‖ • e = m ∧
        ∃ p, p.length = 2 ∧ Realizes m s h p ∧ Along e p := by
    obtain ⟨e, he, hem⟩ := direction m
    obtain ⟨w, x, y, hw, hw1, hx, hy, hmean, hsq, htime⟩ :=
      two_signed_speeds (norm_nonneg m) hv hb.1 hb.2.1 hb.2.2
    refine ⟨e, he, hem, [(w, x • e), (1 - w, y • e)], rfl, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [Causal, hw.le, sub_nonneg.mpr hw1.le, norm_smul, he, Real.norm_eq_abs, hx, hy]
      · simp [hw, sub_pos.mpr hw1]
      · simpa [weightedSum, smul_smul, ← add_smul, hmean] using hem
      · simpa [weightedSum, norm_smul, he, Real.norm_eq_abs, sq_abs] using hsq
      · simpa [properTime, weightedSum, norm_smul, he, Real.norm_eq_abs, clock, sq_abs] using htime
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨x, rfl⟩
      · exact ⟨y, rfl⟩
  refine ⟨⟨forward, ?_⟩, fun hpath => construct (forward hpath)⟩
  intro hb
  obtain ⟨_, _, _, p, hlen, hp, _⟩ := construct hb
  exact ⟨p, hlen, hp⟩

private theorem below_threshold_parameters {a s h : ℝ} (ha : 0 ≤ a) (hs : s ≤ 1)
    (hl : lower a s ≤ h) (hh : h < twoLegLower a s) :
    a < s ∧ s < 1 ∧ a ^ 2 < s := by
  have hs1 : s < 1 := by
    by_contra! hn
    have heq : s = 1 := le_antisymm hs hn
    simp [lower, twoLegLower, heq] at hl hh
    linarith
  have has : a < s := by
    by_contra! hn
    rcases eq_or_lt_of_le hn with heq | hlt
    · subst a
      have hp : 0 < 1 - s := sub_pos.mpr hs1
      simp [lower, twoLegLower, show 1 - 2 * s + s = 1 - s by ring, hp.ne'] at hl hh
      linarith
    · rw [lower, ite_eq_right hlt.not_ge] at hl
      exact (not_lt_of_ge hl) hh
  have hsq : a ^ 2 ≤ a := by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr (has.trans hs1).le)]
  exact ⟨has, hs1, hsq.trans_lt has⟩

private theorem three_signed_path [Nontrivial E] (m : E) (s h : ℝ)
    (hs : s ≤ 1) (hl : lower ‖m‖ s ≤ h) (hh : h < twoLegLower ‖m‖ s) :
    ∃ e : E, ‖e‖ = 1 ∧ ‖m‖ • e = m ∧
      ∃ t : ℝ, 0 ≤ t ∧ t < (s - ‖m‖) / (1 - ‖m‖) ∧
        let w := (1 - s) / (1 - t ^ 2)
        Realizes m s h
          [(w, (-t) • e), ((1 - w + (‖m‖ + w * t)) / 2, e),
            ((1 - w - (‖m‖ + w * t)) / 2, -e)] := by
  let a := ‖m‖
  let r := (s - a) / (1 - a)
  let q := (a - s) / (1 - a)
  obtain ⟨ha, hs1, hv⟩ := below_threshold_parameters (norm_nonneg m) hs hl hh
  obtain ⟨ha1, _, _, hrel, _, hprod⟩ := signed_endpoint (norm_nonneg m) hv hs
  change a < 1 at ha1
  change s = a - (1 - a) * q at hrel
  change lower a s ≤ h at hl
  change h < twoLegLower a s at hh
  have hq : q = -r := by dsimp [q, r]; ring
  have hr0 : 0 < r := div_pos (sub_pos.mpr ha) (sub_pos.mpr ha1)
  have hr1 : r < 1 := (div_lt_iff₀ (sub_pos.mpr ha1)).2 (by linarith)
  have hrrel : 1 - s = (1 - a) * (1 - r) := by rw [hrel, hq]; ring
  let f (t : ℝ) := (1 - s) / clock t
  have hc (t : ℝ) (ht : t ∈ Set.Icc 0 r) : 0 < clock t := Real.sqrt_pos.2 (by
    nlinarith [mul_pos (show 0 < 1 + t by linarith [ht.1]) (sub_pos.mpr (ht.2.trans_lt hr1))])
  have hccont : Continuous clock :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  have hf : ContinuousOn f (Set.Icc 0 r) :=
    continuousOn_const.div hccont.continuousOn (fun t ht => (hc t ht).ne')
  have hf0 : f 0 = 1 - s := by simp [f, clock]
  have hfr : f r = twoLegLower a s := by
    apply (div_eq_iff (hc r ⟨hr0.le, le_rfl⟩).ne').2
    change twoLegLower a s * clock q = 1 - s at hprod
    rw [hq, show clock (-r) = clock r by simp [clock]] at hprod
    exact hprod.symm
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hr0.le hf
    (show h ∈ Set.Icc (f 0) (f r) by
      rw [hf0, hfr]
      exact ⟨by rwa [lower, ite_eq_left ha.le] at hl, hh.le⟩)
  have htr : t < r := by
    refine lt_of_le_of_ne ht.2 (fun ht' => hh.ne ?_)
    rw [ht', hfr] at hft
    exact hft.symm
  have htd : 0 < 1 - t ^ 2 := by
    have hpos := mul_pos (show 0 < 1 + t by linarith [ht.1]) (sub_pos.mpr (htr.trans hr1))
    nlinarith
  obtain ⟨e, he, hem⟩ := direction m
  let w := (1 - s) / (1 - t ^ 2)
  have hw : 0 < w := div_pos (sub_pos.mpr hs1) htd
  have hwt : w * (1 - t ^ 2) = 1 - s := div_mul_cancel₀ _ htd.ne'
  have hstrict : w * (1 + t) < 1 - a := by
    have hprod := mul_pos (sub_pos.mpr ha1) (sub_pos.mpr htr)
    have hmul : (w * (1 + t)) * (1 - t) < (1 - a) * (1 - t) := by
      calc
        _ = 1 - s := by linear_combination hwt
        _ < _ := by nlinarith
    exact lt_of_mul_lt_mul_right hmul (sub_nonneg.mpr (htr.trans hr1).le)
  let u := (1 - w + (a + w * t)) / 2
  let v := (1 - w - (a + w * t)) / 2
  have hv0 : 0 < v := by dsimp [v]; linarith
  have hu0 : 0 < u := by dsimp [u]; linarith [mul_nonneg hw.le ht.1, norm_nonneg m]
  have hsigned : w * (-t) + u - v = a := by dsimp [u, v]; ring
  have hsecond : w * t ^ 2 + u + v = s := by dsimp [u, v]; linarith
  have hclock : w * clock t = h := by
    have hct := hc t ht
    have hctsq := clock_sq_of_abs_le_one (abs_le.mpr ⟨by linarith [ht.1], (htr.trans hr1).le⟩)
    rw [← hctsq, pow_two, ← mul_assoc] at hwt
    exact ((eq_div_iff hct.ne').2 hwt).trans hft
  refine ⟨e, he, hem, t, ht.1, htr, ?_⟩
  change Realizes m s h [(w, (-t) • e), (u, e), (v, -e)]
  have hn : ‖t • e‖ = t := by simp [norm_smul, he, Real.norm_eq_abs, abs_of_nonneg ht.1]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hwuv : w + (u + v) = 1 := by dsimp [u, v]; ring
    simp [Causal, hn, (htr.trans hr1).le, he, hw.le, hu0.le, hv0.le, hwuv]
  · simp [hw, hu0, hv0]
  · simp only [weightedSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, id_eq, smul_smul, smul_neg, ← sub_eq_add_neg, ← sub_smul, ← add_smul,
      ← add_sub_assoc, hsigned]
    exact hem
  · simpa [weightedSum, hn, he, add_assoc] using hsecond
  · simpa [properTime, weightedSum, hn, he, show clock 1 = 0 by norm_num [clock]] using hclock

/-- The strict clock gap characterizes minimum length three and exactly the data
of the signed-speed family with two opposite null legs and a slower leg. -/
theorem three_legs_below [Nontrivial E] (m : E) (s h : ℝ) :
    let gap := s ≤ 1 ∧ lower ‖m‖ s ≤ h ∧ h < twoLegLower ‖m‖ s
    (gap ↔ MinimumThree m s h) ∧
    (gap ↔ ∃ e : E, ‖e‖ = 1 ∧ ‖m‖ • e = m ∧
      ∃ t : ℝ, 0 ≤ t ∧ t < (s - ‖m‖) / (1 - ‖m‖) ∧
        let w := (1 - s) / (1 - t ^ 2)
        Realizes m s h
          [(w, (-t) • e), ((1 - w + (‖m‖ + w * t)) / 2, e),
            ((1 - w - (‖m‖ + w * t)) / 2, -e)]) ∧
    (gap → ‖m‖ < s ∧ s < 1) := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, ⟨fun ⟨hs, hl, hh⟩ => three_signed_path m s h hs hl hh, ?_⟩, ?_⟩
  · rintro ⟨hs, hl, hh⟩
    obtain ⟨_, _, hv⟩ := below_threshold_parameters (norm_nonneg m) hs hl hh
    obtain ⟨e, _, _, t, _, _, hp⟩ := three_signed_path m s h hs hl hh
    refine ⟨⟨_, rfl, hp⟩, fun p hp => ?_⟩
    by_contra! hlen
    have hcases : p.length = 0 ∨ p.length = 1 ∨ p.length = 2 := by omega
    rcases hcases with hnil | hone | htwo
    · rw [List.length_eq_zero_iff.mp hnil] at hp
      simpa using hp.1.2
    · exact hv.ne' ((one_leg_iff m s h).1.mp ⟨p, hone, hp⟩).1
    · exact hh.not_ge ((two_leg_range m s h hv).1.mp ⟨p, htwo, hp⟩).2.1
  · rintro ⟨⟨p, _, hp⟩, hmin⟩
    obtain ⟨hv, hs⟩ := (properTime_moments m s).2.1.mp ⟨p, hp.1, hp.2.2.1, hp.2.2.2.1⟩
    obtain ⟨hl, hu, _, _⟩ := (properTime_moments m s).2.2.2 p hp.1 hp.2.2.1 hp.2.2.2.1
    rw [hp.2.2.2.2] at hl hu
    have hv' : ‖m‖ ^ 2 < s := by
      refine lt_of_le_of_ne hv (fun heq => ?_)
      have hrigid := (one_leg_iff m s h).2 heq.symm p hp
      have hclock : properTime p = Real.sqrt (1 - s) := by
        unfold properTime weightedSum
        rw [List.map_congr_left (g := fun z : ℝ × E => z.1 * Real.sqrt (1 - s))
          (fun z hz => by simp [hrigid z hz, clock, heq])]
        rw [List.sum_map_mul_right, hp.1.2, one_mul]
      obtain ⟨q, hq, hreal⟩ := (one_leg_iff m s h).1.mpr
        ⟨heq.symm, hs, hp.2.2.2.2.symm.trans hclock⟩
      have hqmin := hmin q hreal
      omega
    refine ⟨hs, hl, lt_of_not_ge (fun hh => ?_)⟩
    obtain ⟨q, hq, hreal⟩ := (two_leg_range m s h hv').1.mpr ⟨hs, hh, hu⟩
    have hqmin := hmin q hreal
    omega
  · rintro ⟨e, he, _, t, ht, htr, hp⟩
    obtain ⟨hv, hs⟩ := (properTime_moments m s).2.1.mp ⟨_, hp.1, hp.2.2.1, hp.2.2.2.1⟩
    have hl := ((properTime_moments m s).2.2.2 _ hp.1 hp.2.2.1 hp.2.2.2.1).1
    rw [hp.2.2.2.2] at hl
    let r := (s - ‖m‖) / (1 - ‖m‖)
    have ha1 : ‖m‖ < 1 := by
      refine lt_of_le_of_ne (by nlinarith [norm_nonneg m]) (fun heq => ?_)
      simp [heq] at htr
      linarith
    have hb := sub_pos.mpr ha1
    have htr' : t < r := htr
    have hr0 : 0 < r := ht.trans_lt htr'
    have hr1 : r ≤ 1 := (div_le_iff₀ hb).2 (by linarith)
    have hw := hp.2.1 _ List.mem_cons_self
    change 0 < (1 - s) / (1 - t ^ 2) at hw
    have hd : 0 < 1 - t ^ 2 := by
      nlinarith [mul_pos (show 0 < 1 + t by linarith) (sub_pos.mpr (htr'.trans_le hr1))]
    have hs1 : s < 1 := by linarith [(div_pos_iff_of_pos_right hd).mp hw]
    have hfv : ‖m‖ ^ 2 < s := by
      have has := (div_pos_iff_of_pos_right hb).mp hr0
      nlinarith [norm_nonneg m, mul_nonneg (norm_nonneg m) hb.le]
    obtain ⟨_, _, _, _, _, hprod⟩ := signed_endpoint (norm_nonneg m) hfv hs
    change twoLegLower ‖m‖ s * clock ((‖m‖ - s) / (1 - ‖m‖)) = 1 - s at hprod
    rw [show (‖m‖ - s) / (1 - ‖m‖) = -r by dsimp [r]; ring,
      show clock (-r) = clock r by simp [clock]] at hprod
    have hclock : (1 - s) / (1 - t ^ 2) * clock t = h := by
      simpa [properTime, weightedSum, norm_smul, he, Real.norm_eq_abs, abs_of_nonneg ht,
        show clock 1 = 0 by norm_num [clock]] using hp.2.2.2.2
    have hct : 0 < clock t := Real.sqrt_pos.2 hd
    have hlt : clock r < clock t := Real.sqrt_lt_sqrt
      (by nlinarith [mul_nonneg (show 0 ≤ 1 + r by linarith) (sub_nonneg.mpr hr1)])
      (by nlinarith [mul_pos (sub_pos.mpr htr') (show 0 < r + t by linarith)])
    have hhc : h * clock t = 1 - s := by
      rw [← hclock, mul_assoc, ← pow_two, show clock t ^ 2 = _ from Real.sq_sqrt hd.le]
      exact div_mul_cancel₀ _ hd.ne'
    have hpos : 0 < h := hclock ▸ mul_pos hw hct
    refine ⟨hs1.le, hl, lt_of_mul_lt_mul_right (a := clock r) ?_ (Real.sqrt_nonneg _)⟩
    rw [hprod, ← hhc]
    exact mul_lt_mul_of_pos_left hlt hpos
  · rintro ⟨hs, hl, hh⟩
    obtain ⟨ha, hs1, _⟩ := below_threshold_parameters (norm_nonneg m) hs hl hh
    exact ⟨ha, hs1⟩

end
end D5.S3.Geometry.Lorentz.WorldlineProperTimeMinimalLegs
