/- GID: D5/S3/Analytic/Interpolation/SeparatedTripleRecovery
   generality: G
   mirror-B: D5/B/S3/Analytic/Interpolation/SeparatedTripleRecovery
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Disjoint triples in a prescribed carrier realize a proper-time recovery lower bound. -/

import D5.S3.Analytic.Interpolation.FirstTransitionStability
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Recovery lower bounds from disjoint triples

The endpoint pair has the same inverse-weighted mass and first moment as
the middle atom. Its survival difference is supported inside the triple,
and its ordinary tail difference supplies a positive weighted area.
-/

open MeasureTheory Set
open scoped BigOperators
open D5.S3.Analytic.Interpolation.FirstTransitionStability

noncomputable section

namespace D5.S3.Analytic.Interpolation.SeparatedTripleRecovery

/-- The inverse-weighted three-atom survival difference with unequal half widths. -/
private def cell (u v w t : ℝ) : ℝ :=
  (w-v) / (w-u) * max (u-t) 0 - max (v-t) 0 + (v-u) / (w-u) * max (w-t) 0

private theorem cell_eq_left {u v w t : ℝ} (huv : u < v) (hvw : v < w) (ht : t ≤ u) :
    cell u v w t = 0 := by
  unfold cell
  rw [max_eq_left (sub_nonneg.mpr ht), max_eq_left (sub_nonneg.mpr (ht.trans huv.le)),
    max_eq_left (sub_nonneg.mpr (ht.trans (huv.trans hvw).le))]
  field_simp [sub_ne_zero.mpr (huv.trans hvw).ne']
  ring

private theorem cell_eq_middle_left {u v w t : ℝ} (huv : u < v) (hvw : v < w)
    (hut : u ≤ t) (htv : t ≤ v) :
    cell u v w t = (w-v) / (w-u) * (t-u) := by
  unfold cell
  rw [max_eq_right (sub_nonpos.mpr hut), max_eq_left (sub_nonneg.mpr htv),
    max_eq_left (sub_nonneg.mpr (htv.trans hvw.le))]
  field_simp [sub_ne_zero.mpr (huv.trans hvw).ne']
  ring

private theorem cell_eq_middle_right {u v w t : ℝ} (huv : u < v) (hvt : v ≤ t) (htw : t ≤ w) :
    cell u v w t = (v-u) / (w-u) * (w-t) := by
  unfold cell
  rw [max_eq_right (sub_nonpos.mpr (huv.le.trans hvt)), max_eq_right (sub_nonpos.mpr hvt),
    max_eq_left (sub_nonneg.mpr htw)]
  ring

private theorem cell_eq_right {u v w t : ℝ} (huv : u < v) (hvw : v < w) (hwt : w ≤ t) :
    cell u v w t = 0 := by
  unfold cell
  rw [max_eq_right (sub_nonpos.mpr ((huv.trans hvw).le.trans hwt)),
    max_eq_right (sub_nonpos.mpr (hvw.le.trans hwt)), max_eq_right (sub_nonpos.mpr hwt)]
  ring

private theorem cell_in_bounds {u v w : ℝ} (huv : u < v) (hvw : v < w) (t : ℝ) :
    0 ≤ cell u v w t ∧ cell u v w t ≤ (w-v) * (v-u) / (w-u) := by
  have hden := sub_pos.mpr (huv.trans hvw)
  have hright : 0 ≤ (w-v) / (w-u) := div_nonneg (sub_nonneg.mpr hvw.le) hden.le
  have hleft : 0 ≤ (v-u) / (w-u) := div_nonneg (sub_nonneg.mpr huv.le) hden.le
  have hpeak : 0 ≤ (w-v) * (v-u) / (w-u) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hvw.le) (sub_nonneg.mpr huv.le)) hden.le
  rcases le_total t u with ht | ht
  · rw [cell_eq_left huv hvw ht]
    exact ⟨le_rfl, hpeak⟩
  rcases le_total t v with hp | hp
  · rw [cell_eq_middle_left huv hvw ht hp]
    refine ⟨mul_nonneg hright (sub_nonneg.mpr ht), ?_⟩
    simpa only [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_left (sub_le_sub_right hp u) hright
  rcases le_total t w with hr | hr
  · rw [cell_eq_middle_right huv hp hr]
    refine ⟨mul_nonneg hleft (sub_nonneg.mpr hr), ?_⟩
    rw [mul_comm (w-v) (v-u)]
    simpa only [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_left (sub_le_sub_left hp w) hleft
  rw [cell_eq_right huv hvw hr]
  exact ⟨le_rfl, hpeak⟩

private theorem cell_peak {u v w : ℝ} (huv : u < v) (hvw : v < w) :
    cell u v w v = (w-v) * (v-u) / (w-u) := by
  rw [cell_eq_middle_left huv hvw huv.le le_rfl, div_mul_eq_mul_div]

private theorem cell_probability_mass {u v w : ℝ} (huv : u < v) (hvw : v < w) :
    (w-v) / (w-u) * u + (v-u) / (w-u) * w = v := by
  field_simp [sub_ne_zero.mpr (huv.trans hvw).ne']
  ring

private def endpointLaw {a b : ℝ} (u v w : Icc a b) : Measure (Icc a b) :=
  ENNReal.ofReal (((w.1-v.1)/(w.1-u.1))*(u.1/v.1)) • Measure.dirac u +
    ENNReal.ofReal (((v.1-u.1)/(w.1-u.1))*(w.1/v.1)) • Measure.dirac w

private theorem endpointLaw_probability {a b : ℝ} (ha : 0 < a) {u v w : Icc a b}
    (huv : u.1 < v.1) (hvw : v.1 < w.1) :
    IsProbabilityMeasure (endpointLaw u v w) := by
  have hu := ha.trans_le u.2.1
  have hv := ha.trans_le v.2.1
  have hw := ha.trans_le w.2.1
  have hden := sub_pos.mpr (huv.trans hvw)
  have hl : 0 ≤ ((w.1-v.1)/(w.1-u.1))*(u.1/v.1) := by positivity
  have hr : 0 ≤ ((v.1-u.1)/(w.1-u.1))*(w.1/v.1) := by positivity
  have hMass := cell_probability_mass huv hvw
  refine ⟨?_⟩
  simp only [endpointLaw, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hl hr, ← ENNReal.ofReal_one]
  congr 1
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, hMass, div_self hv.ne']

private theorem scaled_stop_loss {a b : ℝ} (ha : 0 < a)
    (x : Icc a b) (t : ℝ) : x.1 * max (1 - t/x.1) 0 = max (x.1-t) 0 := by
  have hx := ha.trans_le x.2.1
  rw [mul_max_of_nonneg _ _ hx.le, mul_zero, mul_sub, mul_one,
    mul_div_cancel₀ _ hx.ne']

private theorem survival_sub_eq_cell {a b : ℝ} (ha : 0 < a) {u v w : Icc a b}
    (huv : u.1 < v.1) (hvw : v.1 < w.1) (t : ℝ) :
    survival (endpointLaw u v w) t - survival (Measure.dirac v) t =
      cell u.1 v.1 w.1 t / v.1 := by
  have hu := ha.trans_le u.2.1
  have hv := ha.trans_le v.2.1
  have hw := ha.trans_le w.2.1
  have hden := sub_pos.mpr (huv.trans hvw)
  let A := ((w.1-v.1)/(w.1-u.1))*(u.1/v.1)
  let B := ((v.1-u.1)/(w.1-u.1))*(w.1/v.1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let f (x : Icc a b) := max (1 - t/x.1) 0
  have hX (x : Icc a b) (c : ℝ) :
      Integrable f (ENNReal.ofReal c • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  change (∫ x, f x ∂(ENNReal.ofReal A • Measure.dirac u +
    ENNReal.ofReal B • Measure.dirac w)) - (∫ x, f x ∂Measure.dirac v) = _
  rw [integral_add_measure (hX u A) (hX w B), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac, ENNReal.toReal_ofReal hA,
    ENNReal.toReal_ofReal hB, smul_eq_mul, smul_eq_mul]
  change A * max (1 - t/u.1) 0 + B * max (1 - t/w.1) 0 - max (1 - t/v.1) 0 = _
  apply (eq_div_iff hv.ne').2
  calc
    _ = (w.1-v.1)/(w.1-u.1) * (u.1 * max (1 - t/u.1) 0) +
      (v.1-u.1)/(w.1-u.1) * (w.1 * max (1 - t/w.1) 0) -
      v.1 * max (1 - t/v.1) 0 := by
      dsimp [A, B]
      field_simp [hv.ne', hden.ne']
    _ = _ := by
      rw [scaled_stop_loss ha u, scaled_stop_loss ha v, scaled_stop_loss ha w]
      unfold cell
      ring

private theorem tail_sub_eq_cell_weights {a b : ℝ} (ha : 0 < a) {u v w : Icc a b}
    (huv : u.1 < v.1) (hvw : v.1 < w.1) (t : ℝ) :
    tail (endpointLaw u v w) t - tail (Measure.dirac v) t =
      if t < u.1 then 0
      else if t < v.1 then -(((w.1-v.1)/(w.1-u.1))*(u.1/v.1))
      else if t < w.1 then ((v.1-u.1)/(w.1-u.1))*(w.1/v.1)
      else 0 := by
  let α := ((w.1-v.1)/(w.1-u.1))*(u.1/v.1)
  let β := ((v.1-u.1)/(w.1-u.1))*(w.1/v.1)
  have hu := ha.trans_le u.2.1
  have hw := ha.trans_le w.2.1
  have hv := ha.trans_le v.2.1
  have hden := sub_pos.mpr (huv.trans hvw)
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hMass : α + β = 1 := by
    dsimp [α, β]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, cell_probability_mass huv hvw,
      div_self hv.ne']
  let f (x : Icc a b) := step t x.1
  have hX (x : Icc a b) (c : ℝ) :
      Integrable f (ENNReal.ofReal c • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  change (∫ x, f x ∂(ENNReal.ofReal α • Measure.dirac u +
    ENNReal.ofReal β • Measure.dirac w)) - (∫ x, f x ∂Measure.dirac v) = _
  rw [integral_add_measure (hX u α) (hX w β), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac, ENNReal.toReal_ofReal hα,
    ENNReal.toReal_ofReal hβ, smul_eq_mul, smul_eq_mul]
  change α * step t u.1 + β * step t w.1 - step t v.1 =
    if t < u.1 then 0 else if t < v.1 then -α else if t < w.1 then β else 0
  by_cases ht : t < u.1
  · simp [step, ht, ht.trans huv, ht.trans (huv.trans hvw), hMass]
  by_cases htv : t < v.1
  · simp [step, ht, htv, htv.trans hvw]
    linarith only [hMass]
  by_cases htw : t < w.1
  · simp [step, ht, htv, htw]
  · simp [step, ht, htv, htw]

private theorem cell_tail_area {a b : ℝ} (ha : 0 < a) {u v w : Icc a b}
    (huv : u.1 < v.1) (hvw : v.1 < w.1) :
    (∫ t in Icc u.1 w.1, |tail (endpointLaw u v w) t - tail (Measure.dirac v) t|) =
      (w.1-v.1) * (v.1-u.1) * (u.1+w.1) / ((w.1-u.1)*v.1) := by
  let α := ((w.1-v.1)/(w.1-u.1))*(u.1/v.1)
  let β := ((v.1-u.1)/(w.1-u.1))*(w.1/v.1)
  have hu := ha.trans_le u.2.1
  have hv := ha.trans_le v.2.1
  have hw := ha.trans_le w.2.1
  have hden := sub_pos.mpr (huv.trans hvw)
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  let f (t : ℝ) := |tail (endpointLaw u v w) t - tail (Measure.dirac v) t|
  have hf₁ : EqOn f (fun _ => α) (Ico u.1 v.1) := by
    intro t ht
    unfold f
    rw [tail_sub_eq_cell_weights ha huv hvw, ite_eq_right (not_lt_of_ge ht.1),
      ite_eq_left ht.2, abs_neg, abs_of_nonneg hα]
  have hf₂ : EqOn f (fun _ => β) (Ico v.1 w.1) := by
    intro t ht
    unfold f
    rw [tail_sub_eq_cell_weights ha huv hvw, ite_eq_right (not_lt_of_ge (huv.le.trans ht.1)),
      ite_eq_right (not_lt_of_ge ht.1), ite_eq_left ht.2, abs_of_nonneg hβ]
  have hI₁ : IntegrableOn f (Ico u.1 v.1) := by
    have : IsFiniteMeasure (volume.restrict (Ico u.1 v.1)) := ⟨by simp [Real.volume_Ico]⟩
    refine (integrable_const α).congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico] with t ht
    exact (hf₁ ht).symm
  have hI₂ : IntegrableOn f (Ico v.1 w.1) := by
    have : IsFiniteMeasure (volume.restrict (Ico v.1 w.1)) := ⟨by simp [Real.volume_Ico]⟩
    refine (integrable_const β).congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico] with t ht
    exact (hf₂ ht).symm
  have hsplit : Ico u.1 v.1 ∪ Ico v.1 w.1 = Ico u.1 w.1 :=
    Ico_union_Ico_eq_Ico huv.le hvw.le
  have hdis : Disjoint (Ico u.1 v.1) (Ico v.1 w.1) := by
    refine Set.disjoint_left.mpr ?_
    intro t ht₁ ht₂
    exact (not_lt_of_ge ht₂.1) ht₁.2
  change (∫ t in Icc u.1 w.1, f t) = _
  rw [integral_Icc_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc, ← hsplit,
    setIntegral_union hdis measurableSet_Ico hI₁ hI₂,
    setIntegral_congr_fun measurableSet_Ico hf₁, setIntegral_congr_fun measurableSet_Ico hf₂,
    setIntegral_const, setIntegral_const]
  simp only [smul_eq_mul, Measure.real_def, Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr huv.le), ENNReal.toReal_ofReal (sub_nonneg.mpr hvw.le)]
  dsimp [α, β]
  field_simp [hden.ne', hv.ne']

private theorem cell_bounds_of_width {a b d : ℝ} (ha : 0 < a) (hd : 0 < d)
    {u v w : Icc a b}
    (hl : d / 8 ≤ v.1 - u.1) (hr : d / 8 ≤ w.1 - v.1) (hwid : w.1 - u.1 ≤ d) :
    (∀ t : ℝ, |survival (endpointLaw u v w) t - survival (Measure.dirac v) t| ≤ d / a) ∧
    a * d / (32 * b) ≤
      ∫ t in Icc u.1 w.1, |tail (endpointLaw u v w) t - tail (Measure.dirac v) t| := by
  have huv : u.1 < v.1 := by linarith only [hd, hl]
  have hvw : v.1 < w.1 := by linarith only [hd, hr]
  have hu := ha.trans_le u.2.1
  have hv := ha.trans_le v.2.1
  have hb := hv.trans_le v.2.2
  have hden := sub_pos.mpr (huv.trans hvw)
  have hleft : 0 ≤ v.1 - u.1 := sub_nonneg.mpr huv.le
  have hright : 0 ≤ w.1 - v.1 := sub_nonneg.mpr hvw.le
  constructor
  · intro t
    rw [survival_sub_eq_cell ha huv hvw]
    obtain ⟨hcell, hpeak⟩ := cell_in_bounds huv hvw t
    rw [abs_of_nonneg (div_nonneg hcell hv.le)]
    calc
      _ ≤ ((w.1-v.1) * (v.1-u.1) / (w.1-u.1)) / v.1 :=
        div_le_div_of_nonneg_right hpeak hv.le
      _ ≤ d / v.1 := by
        apply div_le_div_of_nonneg_right _ hv.le
        apply (div_le_iff₀ hden).2
        calc
          _ ≤ d * (v.1-u.1) :=
            mul_le_mul_of_nonneg_right ((sub_le_sub_left huv.le w.1).trans hwid) hleft
          _ ≤ d * (w.1-u.1) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right hvw.le u.1) hd.le
      _ ≤ d / a := div_le_div_of_nonneg_left hd.le ha v.2.1
  · rw [cell_tail_area ha huv hvw]
    have hd64 : d*d/64 ≤ (w.1-v.1)*(v.1-u.1) := by
      have hm := mul_le_mul hr hl (by positivity : 0 ≤ d / 8) hright
      nlinarith only [hm]
    have hA : 2*a ≤ u.1 + w.1 := by linarith only [u.2.1, w.2.1]
    have hB : (w.1-u.1)*v.1 ≤ d*b :=
      mul_le_mul hwid v.2.2 hv.le hd.le
    have hn : 0 ≤ a*d/(32*b) := by positivity
    apply (le_div_iff₀ (mul_pos hden hv)).2
    calc
      _ ≤ (a*d/(32*b))*(d*b) := mul_le_mul_of_nonneg_left hB hn
      _ = (d*d/64)*(2*a) := by field_simp [hb.ne']; norm_num
      _ ≤ _ := mul_le_mul hd64 hA (by positivity) (mul_nonneg hright hleft)

private def finiteMixture {X I : Type*} [MeasurableSpace X]
    (cells : Finset I) (mass : I → ℝ) (q : I → Measure X) : Measure X :=
  ∑ i ∈ cells, ENNReal.ofReal (mass i) • q i

private theorem integral_finiteMixture {X I : Type*} [MeasurableSpace X]
    (cells : Finset I) (mass : I → ℝ) (q : I → Measure X)
    (hm : ∀ i ∈ cells, 0 ≤ mass i) {f : X → ℝ} (hf : ∀ i ∈ cells, Integrable f (q i)) :
    (∫ x, f x ∂finiteMixture cells mass q) = ∑ i ∈ cells, mass i * ∫ x, f x ∂q i := by
  rw [finiteMixture, integral_finsetSum_measure (fun i hi => (hf i hi).smul_measure ENNReal.ofReal_ne_top)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hm i hi)]

private theorem survival_integrable_endpoint {a b : ℝ} (u v w : Icc a b) (t : ℝ) :
    Integrable (fun x => max (1 - t / x.1) 0) (endpointLaw u v w) := by
  unfold endpointLaw
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

private theorem survival_of_disjoint_cells_le {I : Type*} {a b ε : ℝ} (ha : 0 < a) (he : 0 ≤ ε)
    (cells : Finset I) (mass : I → ℝ) (u v w : I → Icc a b)
    (hm : ∀ i ∈ cells, 0 ≤ mass i)
    (hl : ∀ i ∈ cells, (u i).1 < (v i).1)
    (hr : ∀ i ∈ cells, (v i).1 < (w i).1)
    (hsep : (cells : Set I).PairwiseDisjoint (fun i => Ioo (u i).1 (w i).1))
    (hpeak : ∀ i ∈ cells,
      mass i * (((w i).1 - (v i).1) * ((v i).1 - (u i).1) / ((w i).1 - (u i).1) / (v i).1) ≤ ε) :
    ∀ t : ℝ, |survival (finiteMixture cells mass (fun i => endpointLaw (u i) (v i) (w i))) t -
      survival (finiteMixture cells mass (fun i => Measure.dirac (v i))) t| ≤ ε := by
  classical
  intro t
  let f (i : I) :=
    mass i * (survival (endpointLaw (u i) (v i) (w i)) t - survival (Measure.dirac (v i)) t)
  unfold survival
  rw [integral_finiteMixture cells mass _ hm (fun i _ => survival_integrable_endpoint (u i) (v i) (w i) t),
    integral_finiteMixture cells mass _ hm (fun _ _ => integrable_dirac (by simp)),
    ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  change |∑ i ∈ cells, f i| ≤ ε
  have hzero (i : I) (hi : i ∈ cells) (ht : t ∉ Ioo (u i).1 (w i).1) : f i = 0 := by
    unfold f
    rw [survival_sub_eq_cell ha (hl i hi) (hr i hi)]
    simp only [mem_Ioo, not_and_or, not_lt] at ht
    rcases ht with hl' | hr'
    · rw [cell_eq_left (hl i hi) (hr i hi) hl', zero_div, mul_zero]
    · rw [cell_eq_right (hl i hi) (hr i hi) hr', zero_div, mul_zero]
  by_cases hex : ∃ i ∈ cells, t ∈ Ioo (u i).1 (w i).1
  · obtain ⟨i, hi, ht⟩ := hex
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => hzero j hj fun hjt =>
      (Set.disjoint_left.mp (hsep hj hi hji)) hjt ht)]
    unfold f
    rw [survival_sub_eq_cell ha (hl i hi) (hr i hi)]
    obtain ⟨hn, hp⟩ := cell_in_bounds (hl i hi) (hr i hi) t
    have hv := ha.trans_le (v i).2.1
    rw [abs_of_nonneg (mul_nonneg (hm i hi) (div_nonneg hn hv.le))]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp hv.le) (hm i hi)).trans (hpeak i hi)
  · rw [Finset.sum_eq_zero (fun i hi => hzero i hi (fun ht => hex ⟨i, hi, ht⟩)), abs_zero]
    exact he

private theorem integrable_endpoint {a b : ℝ} (u v w : Icc a b) (f : Icc a b → ℝ) :
    Integrable f (endpointLaw u v w) := by
  unfold endpointLaw
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

private theorem tail_supported {a b : ℝ} (ha : 0 < a)
    {u v w : Icc a b} (huv : u.1 < v.1) (hvw : v.1 < w.1)
    (t : ℝ) (ht : t ∉ Ico u.1 w.1) :
    tail (endpointLaw u v w) t - tail (Measure.dirac v) t = 0 := by
  rw [tail_sub_eq_cell_weights ha huv hvw]
  simp only [mem_Ico, not_and_or, not_lt, not_le] at ht
  rcases ht with ht | ht
  · simp [ht]
  · simp [not_lt_of_ge ((huv.trans hvw).le.trans ht), not_lt_of_ge (hvw.le.trans ht),
      not_lt_of_ge ht]

private theorem tail_mixture_difference {I : Type*} {a b : ℝ}
    (cells : Finset I) (mass : I → ℝ) (u v w : I → Icc a b)
    (hm : ∀ i ∈ cells, 0 ≤ mass i) (t : ℝ) :
    tail (finiteMixture cells mass (fun i => endpointLaw (u i) (v i) (w i))) t -
      tail (finiteMixture cells mass (fun i => Measure.dirac (v i))) t =
      ∑ i ∈ cells, mass i * (tail (endpointLaw (u i) (v i) (w i)) t -
        tail (Measure.dirac (v i)) t) := by
  unfold tail
  rw [integral_finiteMixture cells mass _ hm (fun i _ => integrable_endpoint (u i) (v i) (w i) _),
    integral_finiteMixture cells mass _ hm (fun _ _ => integrable_dirac (by simp)),
    ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]

private theorem weighted_tail_of_disjoint_cells {I : Type*} {a b : ℝ} (ha : 0 < a)
    (cells : Finset I) (mass : I → ℝ) (u v w : I → Icc a b) (weight : ℝ → ℝ)
    (hm : ∀ i ∈ cells, 0 ≤ mass i)
    (hl : ∀ i ∈ cells, (u i).1 < (v i).1)
    (hr : ∀ i ∈ cells, (v i).1 < (w i).1)
    (hsep : (cells : Set I).PairwiseDisjoint (fun i => Ico (u i).1 (w i).1))
    (hw : ∀ i ∈ cells, IntegrableOn weight (Ico (u i).1 (w i).1)) :
    IntegrableOn (fun t => |tail (finiteMixture cells mass (fun i => endpointLaw (u i) (v i) (w i))) t -
      tail (finiteMixture cells mass (fun i => Measure.dirac (v i))) t| * weight t) (Icc a b) ∧
    (∫ t in Icc a b, |tail (finiteMixture cells mass (fun i => endpointLaw (u i) (v i) (w i))) t -
      tail (finiteMixture cells mass (fun i => Measure.dirac (v i))) t| * weight t) =
      ∑ i ∈ cells, mass i * (∫ t in Ico (u i).1 (w i).1,
        |tail (endpointLaw (u i) (v i) (w i)) t - tail (Measure.dirac (v i)) t| * weight t) := by
  classical
  let diff (i : I) (t : ℝ) :=
    tail (endpointLaw (u i) (v i) (w i)) t - tail (Measure.dirac (v i)) t
  let f (i : I) (t : ℝ) := mass i * (|diff i t| * weight t)
  let S (i : I) := Ico (u i).1 (w i).1
  have hz (i : I) (hi : i ∈ cells) (t : ℝ) (ht : t ∉ S i) : diff i t = 0 :=
    tail_supported ha (hl i hi) (hr i hi) t ht
  have hPartition (t : ℝ) : |∑ i ∈ cells, mass i * diff i t| * weight t =
      ∑ i ∈ cells, f i t := by
    by_cases hex : ∃ i ∈ cells, t ∈ S i
    · obtain ⟨i, hi, ht⟩ := hex
      have ho (j : I) (hj : j ∈ cells) (hji : j ≠ i) : diff j t = 0 :=
        hz j hj t fun hjt => Set.disjoint_left.mp (hsep hj hi hji) hjt ht
      rw [Finset.sum_eq_single_of_mem i hi (fun j hj hj' => by rw [ho j hj hj', mul_zero]),
        Finset.sum_eq_single_of_mem i hi (fun j hj hj' => by simp [f, ho j hj hj']),
        abs_mul, abs_of_nonneg (hm i hi)]
      exact mul_assoc _ _ _
    · have ho (i : I) (hi : i ∈ cells) : diff i t = 0 :=
        hz i hi t fun ht => hex ⟨i, hi, ht⟩
      rw [Finset.sum_eq_zero (fun i hi => by rw [ho i hi, mul_zero]),
        Finset.sum_eq_zero (fun i hi => by simp [f, ho i hi])]
      simp
  have hS (i : I) : MeasurableSet (S i) := measurableSet_Ico
  have hsubset (i : I) : S i ⊆ Icc a b :=
    fun _ ht => ⟨(u i).2.1.trans ht.1, ht.2.le.trans (w i).2.2⟩
  have hInd (i : I) (hi : i ∈ cells) : (S i).indicator (f i) = f i := by
    funext t
    by_cases ht : t ∈ S i
    · exact indicator_of_mem ht _
    · rw [indicator_of_notMem ht]
      simp [f, hz i hi t ht]
  have hint (i : I) (hi : i ∈ cells) : IntegrableOn (f i) (Icc a b) := by
    have := endpointLaw_probability ha (hl i hi) (hr i hi)
    have hmeas : Measurable (fun t => |diff i t|) :=
      continuous_abs.measurable.comp ((tail_measurable _).sub (tail_measurable _))
    have hLocal : IntegrableOn (f i) (S i) := by
      refine ((hw i hi).abs.const_mul (mass i)).mono'
        ((hmeas.aestronglyMeasurable.mul (hw i hi).aestronglyMeasurable).const_mul _) ?_
      filter_upwards with t
      have htail (μ : Measure (Icc a b)) [IsProbabilityMeasure μ] : tail μ t ≤ 1 := by
        simpa [Measure.real_def] using tail_le μ t
      have hBound : |diff i t| ≤ 1 := by
        dsimp [diff]
        have hLeft := htail (endpointLaw (u i) (v i) (w i))
        have hRight := htail (Measure.dirac (v i))
        have hLeft₀ := tail_nonneg (endpointLaw (u i) (v i) (w i)) t
        have hRight₀ := tail_nonneg (Measure.dirac (v i)) t
        exact abs_le.mpr ⟨by linarith only [hLeft₀, hRight], by linarith only [hRight₀, hLeft]⟩
      dsimp [f]
      rw [abs_mul, abs_mul, abs_of_nonneg (hm i hi), abs_abs]
      simpa only [one_mul] using mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hBound (abs_nonneg (weight t))) (hm i hi)
    have hRestricted : Integrable (f i) ((volume.restrict (Icc a b)).restrict (S i)) := by
      rw [Measure.restrict_restrict (hS i), inter_eq_left.mpr (hsubset i)]
      exact hLocal
    exact hInd i hi ▸ (integrable_indicator_iff (hS i)).2 hRestricted
  have heq (t : ℝ) :
      |tail (finiteMixture cells mass (fun i => endpointLaw (u i) (v i) (w i))) t -
       tail (finiteMixture cells mass (fun i => Measure.dirac (v i))) t| * weight t =
        ∑ i ∈ cells, f i t := by
    rw [tail_mixture_difference cells mass u v w hm]
    exact hPartition t
  refine ⟨(integrable_finsetSum cells hint).congr (Filter.Eventually.of_forall
    fun t => (heq t).symm), ?_⟩
  calc
    _ = ∫ t in Icc a b, ∑ i ∈ cells, f i t :=
      setIntegral_congr_fun measurableSet_Icc fun t _ => heq t
    _ = ∑ i ∈ cells, ∫ t in Icc a b, f i t := integral_finsetSum cells hint
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← hInd i hi, integral_indicator (hS i), Measure.restrict_restrict (hS i),
        inter_eq_left.mpr (hsubset i)]
      exact integral_const_mul _ _

private theorem finiteMixture_univ {I X : Type*} [MeasurableSpace X]
    (s : Finset I) (m : I → ℝ) (q : I → Measure X)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hq : ∀ i ∈ s, q i univ = 1) :
    finiteMixture s m q univ = ENNReal.ofReal (∑ i ∈ s, m i) := by
  rw [finiteMixture, Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg hm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Measure.smul_apply, hq i hi, smul_eq_mul, mul_one]

private def packedLaw {I : Type*} {a b : ℝ}
    (s : Finset I) (m : I → ℝ) (q : I → Measure (Icc a b)) (base : Icc a b) :
    Measure (Icc a b) :=
  ENNReal.ofReal (1 - ∑ i ∈ s, m i) • Measure.dirac base + finiteMixture s m q

private theorem packedLaw_probability {I : Type*} {a b : ℝ}
    (s : Finset I) (m : I → ℝ) (q : I → Measure (Icc a b)) (base : Icc a b)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hmass : (∑ i ∈ s, m i) ≤ 1)
    (hq : ∀ i ∈ s, q i univ = 1) : IsProbabilityMeasure (packedLaw s m q base) := by
  refine ⟨?_⟩
  rw [packedLaw, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one,
    finiteMixture_univ s m q hm hq, ← ENNReal.ofReal_add (sub_nonneg.mpr hmass) (Finset.sum_nonneg hm),
    sub_add_cancel, ENNReal.ofReal_one]

private theorem integrate_packedLaw {I : Type*} {a b : ℝ}
    (s : Finset I) (m : I → ℝ) (q : I → Measure (Icc a b)) (base : Icc a b)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hmass : (∑ i ∈ s, m i) ≤ 1)
    {f : Icc a b → ℝ} (hf : ∀ i ∈ s, Integrable f (q i)) :
    Integrable f (packedLaw s m q base) ∧
      (∫ x, f x ∂packedLaw s m q base) =
        (1 - ∑ i ∈ s, m i) * f base + ∑ i ∈ s, m i * ∫ x, f x ∂q i := by
  have hbase : Integrable f (ENNReal.ofReal (1 - ∑ i ∈ s, m i) • Measure.dirac base) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hmix : Integrable f (finiteMixture s m q) :=
    integrable_finsetSum_measure.2 (fun i hi => (hf i hi).smul_measure ENNReal.ofReal_ne_top)
  refine ⟨hbase.add_measure hmix, ?_⟩
  rw [packedLaw, integral_add_measure hbase hmix, integral_finiteMixture s m q hm hf,
    integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hmass)]

private theorem packedLaw_difference {I : Type*} {a b : ℝ}
    (s : Finset I) (m : I → ℝ) (q₁ q₂ : I → Measure (Icc a b)) (base : Icc a b)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hmass : (∑ i ∈ s, m i) ≤ 1)
    {f : Icc a b → ℝ} (h₁ : ∀ i ∈ s, Integrable f (q₁ i))
    (h₂ : ∀ i ∈ s, Integrable f (q₂ i)) :
    (∫ x, f x ∂packedLaw s m q₁ base) - (∫ x, f x ∂packedLaw s m q₂ base) =
      (∫ x, f x ∂finiteMixture s m q₁) - (∫ x, f x ∂finiteMixture s m q₂) := by
  rw [(integrate_packedLaw s m q₁ base hm hmass h₁).2, (integrate_packedLaw s m q₂ base hm hmass h₂).2,
    integral_finiteMixture s m q₁ hm h₁, integral_finiteMixture s m q₂ hm h₂,
    add_sub_add_left_eq_sub]

private theorem packedLaw_moment_le {I : Type*} {a b : ℝ} {f : Icc a b → ℝ}
    (s : Finset I) (m : I → ℝ) (q : I → Measure (Icc a b)) (base : Icc a b)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hmass : (∑ i ∈ s, m i) ≤ 1)
    (hf : ∀ i ∈ s, Integrable f (q i)) (cost : I → ℝ)
    (hcost : ∀ i ∈ s, (∫ x, f x ∂q i) ≤ cost i) (hbase : 0 ≤ f base) :
    Integrable f (packedLaw s m q base) ∧
      (∫ x, f x ∂packedLaw s m q base) ≤ f base + ∑ i ∈ s, m i * cost i := by
  obtain ⟨hi, heq⟩ := integrate_packedLaw s m q base hm hmass hf
  refine ⟨hi, ?_⟩
  rw [heq]
  exact add_le_add (mul_le_of_le_one_left hbase (by linarith [Finset.sum_nonneg hm]))
    (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hcost i hi) (hm i hi))

private theorem packedLaw_support {I : Type*} {a b : ℝ}
    (s : Finset I) (m : I → ℝ) (q : I → Measure (Icc a b)) (base : Icc a b)
    {A : Set (Icc a b)} (hbase : base ∈ A) (hq : ∀ i ∈ s, q i Aᶜ = 0) :
    packedLaw s m q base Aᶜ = 0 := by
  have hb : base ∉ Aᶜ := fun h => h hbase
  rw [packedLaw, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply,
    indicator_of_notMem hb, smul_zero, zero_add, finiteMixture, Measure.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi => by rw [Measure.smul_apply, hq i hi, smul_zero]

private theorem endpointLaw_moment_le {a b cost : ℝ} {u v w : Icc a b}
    (ha : 0 < a) (huv : u.1 < v.1) (hvw : v.1 < w.1)
    (f : Icc a b → ℝ) (hU : f u ≤ cost) (hW : f w ≤ cost) :
    (∫ x, f x ∂endpointLaw u v w) ≤ cost := by
  have hu := ha.trans_le u.2.1
  have hv := ha.trans_le v.2.1
  have hw := ha.trans_le w.2.1
  have hden := sub_pos.mpr (huv.trans hvw)
  let c := (w.1-v.1)/(w.1-u.1)*(u.1/v.1)
  let d := (v.1-u.1)/(w.1-u.1)*(w.1/v.1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hsum : c + d = 1 := by
    dsimp [c, d]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, cell_probability_mass huv hvw,
      div_self hv.ne']
  have hD (x : Icc a b) (z : ℝ) : Integrable f (ENNReal.ofReal z • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  change (∫ x, f x ∂(ENNReal.ofReal c • Measure.dirac u + ENNReal.ofReal d • Measure.dirac w)) ≤ _
  rw [integral_add_measure (hD u c) (hD w d), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hd,
    smul_eq_mul, smul_eq_mul]
  calc
    _ ≤ c * cost + d * cost := add_le_add (mul_le_mul_of_nonneg_left hU hc)
      (mul_le_mul_of_nonneg_left hW hd)
    _ = _ := by rw [← add_mul, hsum, one_mul]

/-- Disjoint triples allow the survival errors to stay local and their weighted
tail differences to add. The common atom supplies the remaining probability mass. -/
private theorem exists_packed_recovery_pair {I : Type*} {a b ε M : ℝ} (ha : 0 < a) (he : 0 ≤ ε)
    (cells : Finset I) (mass : I → ℝ) (u v w : I → Icc a b)
    (base : Icc a b) {A : Set (Icc a b)} (hbase : base ∈ A)
    (hA : ∀ i ∈ cells, u i ∈ A ∧ v i ∈ A ∧ w i ∈ A)
    (hm : ∀ i ∈ cells, 0 ≤ mass i) (hmass : (∑ i ∈ cells, mass i) ≤ 1)
    (hl : ∀ i ∈ cells, (u i).1 < (v i).1)
    (hr : ∀ i ∈ cells, (v i).1 < (w i).1)
    (hsep : (cells : Set I).PairwiseDisjoint (fun i => Ico (u i).1 (w i).1))
    (hpeak : ∀ i ∈ cells,
      mass i * (((w i).1 - (v i).1) * ((v i).1 - (u i).1) / ((w i).1 - (u i).1) / (v i).1) ≤ ε)
    (moment : Icc a b → ℝ) (cost : I → ℝ)
    (hcost : ∀ i ∈ cells, moment (u i) ≤ cost i ∧ moment (v i) ≤ cost i ∧ moment (w i) ≤ cost i)
    (hbaseCost : 0 ≤ moment base) (hbudget : moment base + (∑ i ∈ cells, mass i * cost i) ≤ M)
    (weight : ℝ → ℝ) (hWeight : ∀ i ∈ cells, IntegrableOn weight (Ico (u i).1 (w i).1)) :
    ∃ Q₁ Q₂ : Measure (Icc a b),
      IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧ Q₁ Aᶜ = 0 ∧ Q₂ Aᶜ = 0 ∧
      Integrable moment Q₁ ∧ Integrable moment Q₂ ∧
      (∫ x, moment x ∂Q₁) ≤ M ∧ (∫ x, moment x ∂Q₂) ≤ M ∧
      (∀ t : ℝ, |survival Q₁ t - survival Q₂ t| ≤ ε) ∧
      IntegrableOn (fun t => |tail Q₁ t - tail Q₂ t| * weight t) (Icc a b) ∧
      (∫ t in Icc a b, |tail Q₁ t - tail Q₂ t| * weight t) =
        ∑ i ∈ cells, mass i * (∫ t in Ico (u i).1 (w i).1,
          |tail (endpointLaw (u i) (v i) (w i)) t - tail (Measure.dirac (v i)) t| * weight t) := by
  let e (i : I) := endpointLaw (u i) (v i) (w i)
  let d (i : I) := Measure.dirac (v i)
  let Q₁ := packedLaw cells mass e base
  let Q₂ := packedLaw cells mass d base
  have heUniv (i : I) (hi : i ∈ cells) : e i univ = 1 :=
    (endpointLaw_probability ha (hl i hi) (hr i hi)).measure_univ
  have hdUniv (i : I) : d i univ = 1 := by simp [d]
  have heA (i : I) (hi : i ∈ cells) : e i Aᶜ = 0 := by
    have hU : u i ∉ Aᶜ := fun h => h (hA i hi).1
    have hW : w i ∉ Aᶜ := fun h => h (hA i hi).2.2
    simp [e, endpointLaw, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, indicator_of_notMem hU, indicator_of_notMem hW]
  have hdA (i : I) (hi : i ∈ cells) : d i Aᶜ = 0 :=
    by simp [d, Measure.dirac_apply, indicator_of_notMem (show v i ∉ Aᶜ from fun h => h (hA i hi).2.1)]
  have heMom := packedLaw_moment_le cells mass e base hm hmass
    (fun i _ => integrable_endpoint (u i) (v i) (w i) moment) cost
    (fun i hi => endpointLaw_moment_le ha (hl i hi) (hr i hi) moment
      (hcost i hi).1 (hcost i hi).2.2) hbaseCost
  have hdMom := packedLaw_moment_le cells mass d base hm hmass
    (fun _ _ => integrable_dirac (by simp)) cost
    (fun i hi => by simpa [d, integral_dirac] using (hcost i hi).2.1) hbaseCost
  refine ⟨Q₁, Q₂, packedLaw_probability cells mass e base hm hmass heUniv,
    packedLaw_probability cells mass d base hm hmass (fun i _ => hdUniv i),
    packedLaw_support cells mass e base hbase heA, packedLaw_support cells mass d base hbase hdA,
    heMom.1, hdMom.1, heMom.2.trans hbudget, hdMom.2.trans hbudget, ?_, ?_⟩
  · intro t
    have hs (i : I) : Ioo (u i).1 (w i).1 ⊆ Ico (u i).1 (w i).1 :=
      fun _ hx => ⟨hx.1.le, hx.2⟩
    have hDis : (cells : Set I).PairwiseDisjoint (fun i => Ioo (u i).1 (w i).1) :=
      fun i hi j hj hne => (hsep hi hj hne).mono (hs i) (hs j)
    change |(∫ x, max (1 - t / x.1) 0 ∂Q₁) - (∫ x, max (1 - t / x.1) 0 ∂Q₂)| ≤ ε
    rw [packedLaw_difference cells mass e d base hm hmass
      (fun i _ => survival_integrable_endpoint (u i) (v i) (w i) t)
      (fun _ _ => integrable_dirac (by simp))]
    exact survival_of_disjoint_cells_le ha he cells mass u v w hm hl hr hDis hpeak t
  · have hEq (t : ℝ) : tail Q₁ t - tail Q₂ t =
        tail (finiteMixture cells mass e) t - tail (finiteMixture cells mass d) t :=
      packedLaw_difference cells mass e d base hm hmass (f := fun x => step t x.1)
        (fun i _ => integrable_endpoint (u i) (v i) (w i) (fun x => step t x.1))
        (fun _ _ => integrable_dirac (by simp))
    simp_rw [hEq]
    exact weighted_tail_of_disjoint_cells ha cells mass u v w weight hm hl hr hsep hWeight

private theorem cell_weighted_area_lb {a b d j : ℝ} (ha : 0 < a) (hd : 0 < d)
    {u v w : Icc a b}
    (hl : d / 8 ≤ v.1 - u.1) (hr : d / 8 ≤ w.1 - v.1) (hwid : w.1 - u.1 ≤ d)
    (hj : 0 ≤ j) {weight : ℝ → ℝ}
    (hw : IntegrableOn weight (Ico u.1 w.1)) (hweight : ∀ t ∈ Ico u.1 w.1, j ≤ weight t) :
    j * (a * d / (32 * b)) ≤
      ∫ t in Ico u.1 w.1, |tail (endpointLaw u v w) t - tail (Measure.dirac v) t| * weight t := by
  have huv : u.1 < v.1 := by linarith only [hd, hl]
  have hvw : v.1 < w.1 := by linarith only [hd, hr]
  have := endpointLaw_probability ha huv hvw
  let g (t : ℝ) := |tail (endpointLaw u v w) t - tail (Measure.dirac v) t|
  have hmeas : Measurable g :=
    continuous_abs.measurable.comp ((tail_measurable _).sub (tail_measurable _))
  have hg (t : ℝ) : g t ≤ 1 := by
    have hTail (μ : Measure (Icc a b)) [IsProbabilityMeasure μ] : tail μ t ≤ 1 := by
      simpa [Measure.real_def] using tail_le μ t
    have hLeft := hTail (endpointLaw u v w)
    have hRight := hTail (Measure.dirac v)
    have hLeft₀ := tail_nonneg (endpointLaw u v w) t
    have hRight₀ := tail_nonneg (Measure.dirac v) t
    exact abs_le.mpr ⟨by linarith only [hLeft₀, hRight], by linarith only [hLeft, hRight₀]⟩
  have hvol : IsFiniteMeasure (volume.restrict (Ico u.1 w.1)) := ⟨by simp [Real.volume_Ico]⟩
  have hgi : IntegrableOn g (Ico u.1 w.1) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t => ?_)
    simpa [g] using hg t
  have hgw : IntegrableOn (fun t => g t * weight t) (Ico u.1 w.1) := by
    refine hw.abs.mono' (hmeas.aestronglyMeasurable.mul hw.aestronglyMeasurable) ?_
    filter_upwards with t
    change |g t * weight t| ≤ |weight t|
    rw [abs_mul, abs_of_nonneg (abs_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hg t)
  have hArea := (cell_bounds_of_width ha hd hl hr hwid).2
  rw [integral_Icc_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc] at hArea
  calc
    _ ≤ j * (∫ t in Ico u.1 w.1, g t) := mul_le_mul_of_nonneg_left hArea hj
    _ = ∫ t in Ico u.1 w.1, j * g t := (integral_const_mul _ _).symm
    _ ≤ _ := setIntegral_mono_on (hgi.const_mul _) hgw measurableSet_Ico fun t ht => by
      rw [mul_comm j]
      exact mul_le_mul_of_nonneg_left (hweight t ht) (abs_nonneg _)

/-- Spaced triples on a prescribed carrier realize a finite recovery lower bound. -/
theorem exists_recovery_pair_of_separated_triples {I : Type*} {a b ε M : ℝ}
    (ha : 0 < a) (he : 0 ≤ ε)
    (cells : Finset I) (mass width : I → ℝ) (u v w : I → Icc a b)
    (base : Icc a b) {A : Set (Icc a b)} (hbase : base ∈ A)
    (hA : ∀ i ∈ cells, u i ∈ A ∧ v i ∈ A ∧ w i ∈ A)
    (hm : ∀ i ∈ cells, 0 ≤ mass i) (hmass : (∑ i ∈ cells, mass i) ≤ 1)
    (hwidth : ∀ i ∈ cells, 0 < width i ∧ width i / 8 ≤ (v i).1 - (u i).1 ∧
      width i / 8 ≤ (w i).1 - (v i).1 ∧ (w i).1 - (u i).1 ≤ width i)
    (hsep : (cells : Set I).PairwiseDisjoint (fun i => Ico (u i).1 (w i).1))
    (hpeak : ∀ i ∈ cells, mass i * (width i / a) ≤ ε)
    (moment : Icc a b → ℝ) (cost : I → ℝ)
    (hcost : ∀ i ∈ cells, moment (u i) ≤ cost i ∧ moment (v i) ≤ cost i ∧ moment (w i) ≤ cost i)
    (hbaseCost : 0 ≤ moment base) (hbudget : moment base + (∑ i ∈ cells, mass i * cost i) ≤ M)
    (weight : ℝ → ℝ) (lowerWeight : I → ℝ)
    (hWeight : ∀ i ∈ cells, IntegrableOn weight (Ico (u i).1 (w i).1))
    (hLower : ∀ i ∈ cells, 0 ≤ lowerWeight i ∧
      ∀ t ∈ Ico (u i).1 (w i).1, lowerWeight i ≤ weight t) :
    ∃ Q₁ Q₂ : Measure (Icc a b),
      IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧ Q₁ Aᶜ = 0 ∧ Q₂ Aᶜ = 0 ∧
      Integrable moment Q₁ ∧ Integrable moment Q₂ ∧
      (∫ x, moment x ∂Q₁) ≤ M ∧ (∫ x, moment x ∂Q₂) ≤ M ∧
      (∀ t : ℝ, |survival Q₁ t - survival Q₂ t| ≤ ε) ∧
      IntegrableOn (fun t => |tail Q₁ t - tail Q₂ t| * weight t) (Icc a b) ∧
      (∑ i ∈ cells, mass i * (lowerWeight i * (a * width i / (32 * b)))) ≤
        ∫ t in Icc a b, |tail Q₁ t - tail Q₂ t| * weight t := by
  have hl (i : I) (hi : i ∈ cells) : (u i).1 < (v i).1 := by
    linarith only [(hwidth i hi).1, (hwidth i hi).2.1]
  have hr (i : I) (hi : i ∈ cells) : (v i).1 < (w i).1 := by
    linarith only [(hwidth i hi).1, (hwidth i hi).2.2.1]
  have hCell (i : I) (hi : i ∈ cells) :
      mass i * (((w i).1 - (v i).1) * ((v i).1 - (u i).1) / ((w i).1 - (u i).1) / (v i).1) ≤ ε := by
    obtain ⟨hd, hL, hR, hW⟩ := hwidth i hi
    have h := (cell_bounds_of_width ha hd hL hR hW).1 (v i).1
    rw [survival_sub_eq_cell ha (hl i hi) (hr i hi), cell_peak (hl i hi) (hr i hi)] at h
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (hm i hi)).trans (hpeak i hi)
  obtain ⟨Q₁, Q₂, hp₁, hp₂, hA₁, hA₂, hI₁, hI₂, hM₁, hM₂, hSurv, hInt, hEq⟩ :=
    exists_packed_recovery_pair ha he cells mass u v w base hbase hA hm hmass hl hr hsep hCell
      moment cost hcost hbaseCost hbudget weight hWeight
  refine ⟨Q₁, Q₂, hp₁, hp₂, hA₁, hA₂, hI₁, hI₂, hM₁, hM₂, hSurv, hInt, ?_⟩
  rw [hEq]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hd, hL, hR, hW⟩ := hwidth i hi
  obtain ⟨hj, hj'⟩ := hLower i hi
  exact mul_le_mul_of_nonneg_left (cell_weighted_area_lb ha hd hL hR hW hj (hWeight i hi) hj') (hm i hi)

end D5.S3.Analytic.Interpolation.SeparatedTripleRecovery
