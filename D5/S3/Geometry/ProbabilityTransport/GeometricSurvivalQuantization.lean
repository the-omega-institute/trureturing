/- GID: D5/S3/Geometry/ProbabilityTransport/GeometricSurvivalQuantization
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/GeometricSurvivalQuantization
   mirror-E: none(waiver:noncomputational-measure-construction)
   anchors: []
   utility: none
   digest: Sharp geometric covering for relative displacement and finite survival correction. -/

import D5.S3.Geometry.ProbabilityTransport.GlobalSurvivalQuantization

open MeasureTheory Set Filter

namespace CostTransport.GeometricSurvivalQuantization

/-- Map a time to the midpoint on a logarithmic scale in one of `n + 1` geometric cells. -/
noncomputable def quantize (q : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, a, _ => a * q
  | n + 1, a, w => if w ≤ a * q ^ 2 then a * q else quantize q n (a * q ^ 2) w

private theorem quantize_measurable (q : ℝ) (n : ℕ) (a : ℝ) :
    Measurable (quantize q n a) := by
  induction n generalizing a with
  | zero => exact measurable_const
  | succ n ih =>
    change Measurable ((Iic (a * q ^ 2)).piecewise (fun _ => a * q)
      (quantize q n (a * q ^ 2)))
    exact measurable_const.piecewise measurableSet_Iic (ih _)

private theorem quantize_site (q : ℝ) (n : ℕ) (a w : ℝ) :
    ∃ i : Fin (n + 1), quantize q n a w = a * q ^ (2 * (i : ℕ) + 1) := by
  induction n generalizing a with
  | zero => exact ⟨0, by simp [quantize]⟩
  | succ n ih =>
    rw [quantize]
    split
    · exact ⟨0, by simp⟩
    · obtain ⟨i, hi⟩ := ih (a * q ^ 2)
      refine ⟨i.succ, ?_⟩
      rw [hi, mul_assoc, ← pow_add]
      congr 2
      simp only [Fin.val_succ]
      omega

/-- Relative displacement for the all-threshold survival kernel. -/
noncomputable def cost (w v : ℝ) := |w - v| / max w v

private theorem cost_multiplicative {q w v : ℝ} (hq : 0 < q) (hw : 0 < w) (hv : 0 < v) :
    cost w v ≤ 1 - 1 / q ↔ w ≤ q * v ∧ v ≤ q * w := by
  rcases le_total w v with h | h
  · rw [cost, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    have h' : (v-w)/v = 1-w/v := by field_simp
    rw [h', sub_le_sub_iff_left, div_le_div_iff₀ hq hv, one_mul, mul_comm w q]
    exact ⟨fun hvw => ⟨h.trans (hvw.trans (mul_le_mul_of_nonneg_left h hq.le)), hvw⟩,
      And.right⟩
  · rw [cost, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    have h' : (w-v)/w = 1-v/w := by field_simp
    rw [h', sub_le_sub_iff_left, div_le_div_iff₀ hq hw, one_mul, mul_comm v q]
    exact ⟨fun hwv => ⟨hwv, h.trans (hwv.trans (mul_le_mul_of_nonneg_left h hq.le))⟩,
      And.left⟩

private theorem cost_cell {a q w : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hlo : a ≤ w) (hhi : w ≤ a * q ^ 2) : cost w (a*q) ≤ 1-1/q := by
  apply (cost_multiplicative hq (ha.trans_le hlo) (mul_pos ha hq)).2
  exact ⟨by simpa only [pow_two, mul_left_comm, mul_comm, mul_assoc] using hhi,
    by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hlo hq.le⟩

private theorem quantize_cost {q : ℝ} (hq : 1 < q) (n : ℕ) {a w : ℝ} (ha : 0 < a)
    (hlo : a ≤ w) (hhi : w ≤ a * q ^ (2 * (n + 1))) :
    cost w (quantize q n a w) ≤ 1 - 1 / q := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  induction n generalizing a with
  | zero => exact cost_cell ha hq0 hlo (by simpa using hhi)
  | succ n ih =>
    rw [quantize]
    split
    · rename_i h
      exact cost_cell ha hq0 hlo h
    · rename_i h
      apply ih (mul_pos ha (pow_pos hq0 _)) (le_of_lt (lt_of_not_ge h))
      have hexponent : 2 + 2 * (n + 1) = 2 * (n + 1 + 1) := by omega
      simpa only [mul_assoc, ← pow_add, hexponent] using hhi

private theorem cost_strict_ratios {q w v : ℝ} (hq : 1 < q) (hw : 0 < w) (hv : 0 < v)
    (hcost : cost w v < 1-1/q) : w < q*v ∧ v < q*w := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rcases le_total w v with h | h
  · have h' : (v-w)/v = 1-w/v := by field_simp
    rw [cost, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub, h',
      sub_lt_sub_iff_left, div_lt_div_iff₀ hq0 hv, one_mul, mul_comm w q] at hcost
    exact ⟨h.trans_lt (lt_mul_of_one_lt_left hv hq), hcost⟩
  · have h' : (w-v)/w = 1-v/w := by field_simp
    rw [cost, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h), h',
      sub_lt_sub_iff_left, div_lt_div_iff₀ hq0 hw, one_mul, mul_comm v q] at hcost
    exact ⟨hcost, h.trans_lt (lt_mul_of_one_lt_left hw hq)⟩

/-- No `n` positive sites attain a smaller uniform relative radius on the cutoff interval. -/
theorem geometric_radius_lower_bound {a q : ℝ} (ha : 0 < a) (hq : 1 < q) (n : ℕ)
    (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) :
    ∃ w ∈ Icc a (a*q^(2*n)), ∀ i, 1-1/q ≤ cost w (v i) := by
  classical
  have hq0 : 0 < q := zero_lt_one.trans hq
  let endpoint (i : Fin (n+1)) := a*q^(2*(i:ℕ))
  have mem (i : Fin (n+1)) : endpoint i ∈ Icc a (a*q^(2*n)) := by
    dsimp [endpoint]
    constructor
    · simpa using (mul_le_mul_of_nonneg_left
        (one_le_pow₀ hq.le (n := 2*(i:ℕ))) ha.le)
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hq.le (show 2*(i:ℕ) ≤ 2*n by omega)) ha.le
  by_contra! h
  have assigns (i : Fin (n+1)) : ∃ j, cost (endpoint i) (v j) < 1-1/q :=
    h _ (mem i)
  choose site hsite using assigns
  apply (Fintype.not_injective_of_card_lt site (by simp))
  have separates {i j : Fin (n+1)} (hij : i < j) (hs : site i = site j) : False := by
    have hsep : q*q*endpoint i ≤ endpoint j := by
      dsimp [endpoint]
      have he : 2*(i:ℕ)+2 ≤ 2*(j:ℕ) := by omega
      calc
        _ = a*q^(2*(i:ℕ)+2) := by rw [pow_add, pow_two]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le he) ha.le
    have left := (cost_strict_ratios hq (ha.trans_le (mem i).1) (hv (site i)) (hsite i)).2
    have right := (cost_strict_ratios hq (ha.trans_le (mem j).1) (hv (site j)) (hsite j)).1
    rw [← hs] at right
    have : endpoint j < q*q*endpoint i := by
      simpa only [mul_assoc] using right.trans (mul_lt_mul_of_pos_left left hq0)
    exact (not_lt_of_ge hsep) this
  intro i j hs
  rcases lt_trichotomy i j with hij | heq | hji
  · exact (separates hij hs).elim
  · exact heq
  · exact (separates hji hs.symm).elim

private theorem quantize_ge {a q : ℝ} (ha : 0 < a) (hq : 1 < q) (n : ℕ) (w : ℝ) :
    a ≤ quantize q n a w := by
  obtain ⟨i, hi⟩ := quantize_site q n a w
  rw [hi]
  simpa using (mul_le_mul_of_nonneg_left (one_le_pow₀ hq.le (n := 2*(i:ℕ)+1)) ha.le)

private theorem cost_nonneg {w v : ℝ} (hw : 0 < w) :
    0 ≤ cost w v := div_nonneg (abs_nonneg _) (hw.le.trans (le_max_left _ _))

private theorem cost_le_one {w v : ℝ} (hw : 0 < w) (hv : 0 < v) :
    cost w v ≤ 1 := by
  apply (div_le_one (hw.trans_le (le_max_left w v))).2
  exact abs_le.mpr ⟨by linarith [le_max_right w v], by linarith [le_max_left w v]⟩

private theorem cost_measurable : Measurable (fun z : ℝ × ℝ => cost z.1 z.2) :=
  (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).div
    (measurable_fst.max measurable_snd)

private theorem graph_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a q : ℝ} (ha : 0 < a) (hq : 1 < q) (n : ℕ) (hμ : ∀ᵐ w ∂μ, a ≤ w) :
    let B := a*q^(2*(n+1))
    let Q := quantize q n a
    let π := μ.map (fun w => (w, Q w))
    CostTransport.IsCoupling π μ (μ.map Q) ∧
    (∀ᵐ w ∂μ.map Q, a ≤ w) ∧
    (∫ z, cost z.1 z.2 ∂π) ≤ (1-1/q) * μ.real (Icc a B) + μ.real (Ioi B) := by
  dsimp
  let Q := quantize q n a
  let B := a*q^(2*(n+1))
  have hQ : Measurable Q := quantize_measurable q n a
  have hgraph : Measurable (fun w => (w, Q w)) := measurable_id.prodMk hQ
  have hlower (w : ℝ) : a ≤ Q w := quantize_ge ha hq n w
  have hc (w : ℝ) (hw : a ≤ w) (hB : w ≤ B) : cost w (Q w) ≤ 1-1/q :=
    quantize_cost hq n ha hw hB
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hgraph]
    exact Measure.map_id
  · rw [Measure.map_map measurable_snd hgraph]
    rfl
  · exact (ae_map_iff hQ.aemeasurable (measurableSet_Ici (a := a))).mpr (ae_of_all μ hlower)
  · rw [integral_map hgraph.aemeasurable cost_measurable.aestronglyMeasurable]
    let f := fun w => cost w (Q w)
    let g := (Icc a B).indicator (fun _ => 1-1/q)
    let h := (Ioi B).indicator (fun _ => (1 : ℝ))
    have hfi : Integrable f μ := by
      apply Integrable.of_bound (cost_measurable.comp hgraph).aestronglyMeasurable 1
      filter_upwards [hμ] with w hw
      have hwpos := ha.trans_le hw
      change ‖cost w (Q w)‖ ≤ 1
      rw [Real.norm_of_nonneg (cost_nonneg hwpos)]
      exact cost_le_one hwpos (ha.trans_le (hlower w))
    have hgi : Integrable g μ := (integrable_const _).indicator measurableSet_Icc
    have hhi : Integrable h μ := (integrable_const _).indicator measurableSet_Ioi
    calc
      _ ≤ ∫ w, g w + h w ∂μ := by
        apply integral_mono_ae hfi (hgi.add hhi)
        filter_upwards [hμ] with w hw
        by_cases hB : w ≤ B
        · simpa [g, h, indicator_of_mem (show w ∈ Icc a B from ⟨hw,hB⟩),
            indicator_of_notMem (show w ∉ Ioi B from not_lt_of_ge hB)] using hc w hw hB
        · have hB' := lt_of_not_ge hB
          simpa [g, h, indicator_of_notMem (show w ∉ Icc a B from fun hm => hB hm.2),
            indicator_of_mem (show w ∈ Ioi B from hB')] using
            cost_le_one (ha.trans_le hw) (ha.trans_le (hlower w))
      _ = _ := by
        rw [integral_add hgi hhi]
        dsimp only [g, h]
        rw [integral_indicator_const _ measurableSet_Icc,
          integral_indicator_const _ measurableSet_Ioi]
        simp only [smul_eq_mul, mul_one]
        ring

open CostTransport.GlobalSurvivalQuantization

private theorem optima_bound (μ : Measure ℝ) [IsFiniteMeasure μ] {a q : ℝ}
    (ha : 0 < a) (hq : 1 < q) (n : ℕ) (hμ : ∀ᵐ w ∂μ, a ≤ w) (Δ : NNReal)
    (d pos neg : ℝ) (hf : (feasible μ Δ d pos neg).Nonempty)
    (R : ℝ → ℝ) {M : ℝ} (hR : ∀ t, 0 ≤ t → |R t| ≤ M) :
    let B := a*q^(2*(n+1))
    let ν := μ.map (quantize q n a)
    |sInf (errors μ Δ d pos neg R) - sInf (errors ν Δ d pos neg R)| ≤
      (Δ : ℝ) * ((1-1/q) * μ.real (Icc a B) + μ.real (Ioi B)) := by
  dsimp
  obtain ⟨hπ, hν, hcost⟩ := graph_bound μ ha hq n hμ
  exact (infimal_error_stability _ _ _ hπ ha hμ hν Δ d pos neg hf R hR).trans
    (mul_le_mul_of_nonneg_left hcost Δ.coe_nonneg)

private theorem quantize_to_atomic (μ : Measure ℝ) {a q : ℝ} (n : ℕ) :
    let Q := quantize q n a
    let sites := Finset.univ.image (fun i : Fin (n+1) => a*q^(2*(i:ℕ)+1))
    μ.map Q = ∑ v ∈ sites, μ (Q ⁻¹' {v}) • Measure.dirac v := by
  classical
  dsimp
  apply (Measure.ae_mem_finset_iff_map_eq_sum_dirac
    (quantize_measurable q n a).aemeasurable).mp
  filter_upwards with w
  obtain ⟨i, hi⟩ := quantize_site q n a w
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩

/-- A measurable geometric assignment attains the uniform cutoff radius and gives a finite atomic
approximation of the best survival correction error. -/
theorem geometric_quantization_stability (μ : Measure ℝ) [IsFiniteMeasure μ] {a q : ℝ}
    (ha : 0 < a) (hq : 1 < q) (n : ℕ) (hμ : ∀ᵐ w ∂μ, a ≤ w) (Δ : NNReal)
    (d pos neg : ℝ) (hf : (feasible μ Δ d pos neg).Nonempty)
    (R : ℝ → ℝ) {M : ℝ} (hR : ∀ t, 0 ≤ t → |R t| ≤ M) :
    let B := a * q ^ (2 * (n + 1))
    let Q := quantize q n a
    let ν := μ.map Q
    let sites := Finset.univ.image (fun i : Fin (n + 1) => a * q ^ (2 * (i : ℕ) + 1))
    Measurable Q ∧
    (∀ w ∈ Icc a B, cost w (Q w) ≤ 1 - 1 / q) ∧
    ν = ∑ v ∈ sites, μ (Q ⁻¹' {v}) • Measure.dirac v ∧
    |sInf (errors μ Δ d pos neg R) - sInf (errors ν Δ d pos neg R)| ≤
      (Δ : ℝ) * ((1 - 1 / q) * μ.real (Icc a B) + μ.real (Ioi B)) := by
  exact ⟨quantize_measurable q n a, fun w hw => quantize_cost hq n ha hw.1 hw.2,
    quantize_to_atomic μ n, optima_bound μ ha hq n hμ Δ d pos neg hf R hR⟩

end CostTransport.GeometricSurvivalQuantization
