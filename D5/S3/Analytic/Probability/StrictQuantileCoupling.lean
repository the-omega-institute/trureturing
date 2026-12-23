/- GID: D5/S3/Analytic/Probability/StrictQuantileCoupling
   generality: G
   mirror-B: D5/B/S3/Analytic/Probability/StrictQuantileCoupling
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strict order of a real coupling persists in the common-rank quantiles. -/

import D5.S3.Analytic.Probability.CompactQuantile
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! # Strict order in a quantile coupling -/

open MeasureTheory Set Filter Topology

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.Probability.StrictQuantileCoupling

private theorem contact_separators (C : Set ℝ) :
    ∃ D : Set ℝ, D.Countable ∧ D ⊆ C ∧
      ∀ x ∈ C, ∀ y > x, ∃ d ∈ D, x ≤ d ∧ d < y := by
  let E : Set ℝ := {x ∈ C | 𝓝[C ∩ Ioi x] x = ⊥}
  obtain ⟨D, hD, hDC, hclosure⟩ := TopologicalSpace.exists_countable_dense_subset C
  refine ⟨D ∪ E, hD.union countable_setOfPred_isolated_right_within,
    union_subset hDC (fun _ hx => hx.1), ?_⟩
  intro x hx y hxy
  by_cases hright : x ∈ closure (C ∩ Ioi x)
  · obtain ⟨q, hqy, hqC, hxq⟩ :=
      (mem_closure_iff_nhds.mp hright) (Iio y) (Iio_mem_nhds hxy)
    obtain ⟨d, hd, hdD⟩ := (mem_closure_iff_nhds.mp (hclosure hqC))
      (Ioo x y) (isOpen_Ioo.mem_nhds ⟨hxq, hqy⟩)
    exact ⟨d, Or.inl hdD, hd.1.le, hd.2⟩
  · have hb : 𝓝[C ∩ Ioi x] x = ⊥ := by
      simpa only [mem_closure_iff_nhdsWithin_neBot, not_neBot] using hright
    exact ⟨x, Or.inr ⟨hx, hb⟩, le_rfl, hxy⟩

private theorem measure_cdf_lt_rank (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ≤ μ.quantile u) :
    μ (Iio x) ≤ ENNReal.ofReal u := by
  have union_eq : (⋃ q : {q : ℚ // (q : ℝ) < x}, Iic (q.1 : ℝ)) = Iio x := by
    ext z
    simp only [mem_iUnion, mem_Iic, mem_Iio]
    constructor
    · rintro ⟨q, hq⟩
      exact hq.trans_lt q.2
    · intro hz
      obtain ⟨q, hzq, hqx⟩ := exists_rat_btwn hz
      exact ⟨⟨q, hqx⟩, hzq.le⟩
  rw [← union_eq]
  have directed : Directed (· ⊆ ·)
      (fun q : {q : ℚ // (q : ℝ) < x} => Iic (q.1 : ℝ)) := by
    intro q r
    rcases le_total q.1 r.1 with h | h
    · exact ⟨r, Iic_subset_Iic.mpr (by exact_mod_cast h), Subset.rfl⟩
    · exact ⟨q, Subset.rfl, Iic_subset_Iic.mpr (by exact_mod_cast h)⟩
  rw [directed.measure_iUnion]
  refine iSup_le fun q => ?_
  have hq : (μ (Iic (q.1 : ℝ))).toReal < u := by
    apply lt_of_not_ge
    intro h
    exact (not_le_of_gt (q.2.trans_le hx)) ((Measure.quantile_le_iff hu).mpr h)
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal hq.le

private theorem cut_order (π : Measure (ℝ × ℝ))
    (horder : ∀ᵐ p ∂π, p.1 < p.2) (x : ℝ) :
    (π.map Prod.snd) (Iic x) ≤ (π.map Prod.fst) (Iio x) := by
  rw [Measure.map_apply measurable_snd measurableSet_Iic,
    Measure.map_apply measurable_fst measurableSet_Iio]
  apply measure_mono_ae
  filter_upwards [horder] with p hp hp2
  exact hp.trans_le hp2

private theorem cdf_measurable (m : Measure ℝ) : Measurable (fun x => m (Iic x)) :=
  (show Monotone (fun x => m (Iic x)) from fun _ _ h =>
    measure_mono (Iic_subset_Iic.mpr h)).measurable

private theorem contact_null (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    (horder : ∀ᵐ p ∂π, p.1 < p.2) :
    (π.map Prod.fst) {x | (π.map Prod.fst) (Iic x) = (π.map Prod.snd) (Iic x)} = 0 := by
  let C : Set ℝ := {x | (π.map Prod.fst) (Iic x) = (π.map Prod.snd) (Iic x)}
  have hCm : MeasurableSet C := measurableSet_eq_fun (cdf_measurable _) (cdf_measurable _)
  change (π.map Prod.fst) C = 0
  rw [Measure.map_apply measurable_fst hCm, measure_eq_zero_iff_ae_notMem]
  obtain ⟨D, hD, hDC, hsep⟩ := contact_separators C
  have contact_crossing (d : ℝ) (hd : d ∈ D) :
      ∀ᵐ p ∂π, ¬ (p.1 ≤ d ∧ d < p.2) := by
    let A : Set (ℝ × ℝ) := Prod.fst ⁻¹' Iic d
    let B : Set (ℝ × ℝ) := Prod.snd ⁻¹' Iic d
    have hB : MeasurableSet B := measurable_snd measurableSet_Iic
    have hsame : π A = π B := by
      have h : (π.map Prod.fst) (Iic d) = (π.map Prod.snd) (Iic d) := hDC hd
      rw [Measure.map_apply measurable_fst measurableSet_Iic,
        Measure.map_apply measurable_snd measurableSet_Iic] at h
      exact h
    have hUnion : π (A ∪ B) = π A := by
      apply measure_congr
      filter_upwards [horder] with p hp
      exact propext ⟨fun h => h.elim id (fun h' => hp.le.trans h'), Or.inl⟩
    have hn : π (A \ B) = 0 := by
      rw [measure_sdiff' A hB.nullMeasurableSet (measure_ne_top π B), hUnion, hsame, tsub_self]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with p hp hcross
    exact hp ⟨hcross.1, not_le_of_gt hcross.2⟩
  have : Countable D := hD.to_subtype
  have hall := ae_all_iff.mpr (fun d : D => contact_crossing d.1 d.2)
  filter_upwards [hall, horder] with p hp hporder hcontact
  obtain ⟨d, hd, hleft, hright⟩ := hsep p.1 hcontact p.2 hporder
  exact hp ⟨d, hd⟩ ⟨hleft, hright⟩

/-- A strictly ordered real coupling gives strictly ordered common-rank quantiles
almost everywhere on the open unit interval. No atom or moment assumption is needed. -/
theorem quantile_strict_ae (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    (horder : ∀ᵐ p ∂π, p.1 < p.2) :
    ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      (π.map Prod.fst).quantile u < (π.map Prod.snd).quantile u := by
  let μ := π.map Prod.fst
  let ν := π.map Prod.snd
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (π.map Prod.fst))
  have : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (π.map Prod.snd))
  let C : Set ℝ := {x | μ (Iic x) = ν (Iic x)}
  let ranks : Set ℝ := (fun x => (μ (Iio x)).toReal) '' {x | 0 < μ {x}}
  have ha : {x : ℝ | 0 < μ {x}}.Countable :=
    Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top μ
      (fun x => measurableSet_singleton x)
      (fun x y h => disjoint_singleton.mpr h)
      (measure_ne_top μ _)
  have hranks : ranks.Countable := ha.image _
  have hCm : MeasurableSet C := measurableSet_eq_fun (cdf_measurable μ) (cdf_measurable ν)
  have hpull : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), μ.quantile u ∉ C := by
    apply (ae_map_iff (Measure.aemeasurable_quantile_restrict_Ioo (μ := μ)) hCm.compl).mp
    rw [Measure.map_quantile_volume_Ioo]
    exact measure_eq_zero_iff_ae_notMem.mp (contact_null π horder)
  filter_upwards [hpull, hranks.ae_notMem (volume.restrict (Ioo (0 : ℝ) 1)),
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hcontact hnrank hu
  let x := μ.quantile u
  let y := ν.quantile u
  have hcut : ν (Iic y) ≤ μ (Iio y) := cut_order π horder y
  have huy : u ≤ (ν (Iic y)).toReal := (Measure.quantile_le_iff hu).mp le_rfl
  have hxy : x ≤ y := by
    apply (Measure.quantile_le_iff hu).mpr
    exact huy.trans (ENNReal.toReal_mono (measure_ne_top μ _) (hcut.trans (measure_mono Iio_subset_Iic_self)))
  change x < y
  refine lt_of_le_of_ne hxy fun heq => ?_
  have hmiddle : μ (Iio y) ≤ ENNReal.ofReal u := measure_cdf_lt_rank μ hu (heq.ge)
  have huν : ENNReal.ofReal u ≤ ν (Iic y) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
    exact ENNReal.ofReal_le_ofReal huy
  have hIio : μ (Iio y) = ENNReal.ofReal u := hmiddle.antisymm (huν.trans hcut)
  have hIic : ν (Iic y) = ENNReal.ofReal u := (hcut.trans hmiddle).antisymm huν
  have hatom : μ {y} = 0 := by
    by_contra h
    apply hnrank
    refine ⟨y, pos_iff_ne_zero.mpr h, ?_⟩
    change (μ (Iio y)).toReal = u
    rw [hIio, ENNReal.toReal_ofReal hu.1.le]
  have hclosed : μ (Iic y) = μ (Iio y) := by
    have hdiff := measure_sdiff_add_inter (μ := μ) (Iic y) (measurableSet_Iio (a := y))
    rwa [Iic_sdiff_Iio_same, hatom, zero_add, inter_eq_right.mpr Iio_subset_Iic_self, eq_comm] at hdiff
  exact hcontact (show μ (Iic x) = ν (Iic x) by rw [heq, hclosed, hIio, hIic])

end D5.S3.Analytic.Probability.StrictQuantileCoupling
