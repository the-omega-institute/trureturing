/- GID: D5/S3/Observer/Conditioning/ShutterOutputMeasures
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/ShutterOutputMeasures
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The output measures of full-travel circle shutters of bounded Lipschitz gain are exactly the interval probabilities dominating the sharp uniform baseline. -/
import D5.S3.Observer.Conditioning.TriangleShutterRigidity
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Probability.CDF
import Mathlib.Tactic

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
open D5.S3.Observer.Conditioning.TriangleShutterRigidity

namespace D5.S3.Observer.Conditioning.ShutterOutputMeasures

/-- The observed distribution when the clock phase has unit circle Haar law. -/
def output (g : Phase → ℝ) : Measure ℝ := Measure.map g volume

/-- A gain bound constrains the output measure on every measurable part of the travel interval. -/
def distributionLaw (L : ℝ≥0) (μ : Measure ℝ) (readout : (Phase → ℝ) → Measure ℝ) : Prop :=
  (∃ g : Phase → ℝ, fullTravel g ∧ LipschitzWith L g ∧ readout g = μ) ↔
    ∀ E : Set ℝ, MeasurableSet E → E ⊆ Icc 0 1 → 2 * (volume : Measure ℝ) E ≤ (L : ℝ≥0∞) * μ E

/-- The output measure of a full-travel shutter satisfies the two-arc lower bound. -/
private theorem shutter_output_measure_necessity (L : ℝ≥0) (_hL : (2 : ℝ) ≤ L)
    (g : Phase → ℝ) (travel : fullTravel g) (lip : LipschitzWith L g)
    (E : Set ℝ) (hE : MeasurableSet E) (hEI : E ⊆ Icc 0 1) :
    2 * (volume : Measure ℝ) E ≤ (L : ℝ≥0∞) * Measure.map g volume E := by
  let h : ℝ → ℝ := fun t ↦ g (t : Phase)
  have hProjection : LipschitzWith 1 ((↑) : ℝ → Phase) := by
    apply LipschitzWith.mk_one
    intro x y
    simpa only [dist_eq_norm, ← AddCircle.coe_sub] using
      (QuotientAddGroup.norm_mk_le_norm : ‖((x - y : ℝ) : Phase)‖ ≤ ‖x - y‖)
  have hLip : LipschitzWith L h := by
    simpa only [h, Function.comp_def, mul_one] using lip.comp hProjection
  obtain ⟨x₀, hx₀⟩ := travel.2.1
  obtain ⟨x₁, hx₁⟩ := travel.2.2
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective x₀
  change (a : Phase) = x₀ at ha
  let b := AddCircle.equivIoc (1 : ℝ) a x₁
  have hb := b.property
  have ha₀ : h a = 0 := by simpa only [h, ha] using hx₀
  have hb₁ : h (b : ℝ) = 1 := by simpa only [h, b, AddCircle.coe_equivIoc] using hx₁
  have ha₁ : h (a + 1) = 0 := by
    change g ((a + 1 : ℝ) : Phase) = 0
    rw [AddCircle.coe_add_period]
    exact ha₀
  have hFirst : Icc (0 : ℝ) 1 ⊆ h '' Icc a (b : ℝ) := by
    simpa only [ha₀, hb₁] using intermediate_value_Icc hb.1.le hLip.continuous.continuousOn
  have hSecond : Icc (0 : ℝ) 1 ⊆ h '' Icc (b : ℝ) (a + 1) := by
    simpa only [hb₁, ha₁] using intermediate_value_Icc' hb.2 hLip.continuous.continuousOn

  let P := h ⁻¹' E
  have hP : MeasurableSet P := hLip.continuous.measurable hE
  have arcBound {u v : ℝ} (covers : Icc (0 : ℝ) 1 ⊆ h '' Icc u v) :
      volume E ≤ (L : ℝ≥0∞) * volume (P ∩ Ioc u v) := by
    have hImage : E ⊆ h '' (P ∩ Icc u v) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := covers (hEI hy)
      exact ⟨x, ⟨hy, hx⟩, rfl⟩
    have hEndpoints : volume (P ∩ Ioc u v) = volume (P ∩ Icc u v) :=
      measure_congr (ae_eq_set_inter .rfl Ioc_ae_eq_Icc)
    rw [hEndpoints]
    refine (measure_mono hImage).trans ?_
    simpa only [hausdorffMeasure_real, ENNReal.rpow_one] using
      hLip.hausdorffMeasure_image_le (d := 1) zero_le_one (P ∩ Icc u v)

  have hDisjoint : Disjoint (P ∩ Ioc a (b : ℝ)) (P ∩ Ioc (b : ℝ) (a + 1)) :=
    (Ioc_disjoint_Ioc_of_le le_rfl).mono inter_subset_right inter_subset_right
  have hSplit : volume (P ∩ Ioc a (b : ℝ)) + volume (P ∩ Ioc (b : ℝ) (a + 1)) =
      volume (P ∩ Ioc a (a + 1)) := by
    rw [← measure_union hDisjoint (hP.inter measurableSet_Ioc), ← inter_union_distrib_left,
      Ioc_union_Ioc_eq_Ioc hb.1.le hb.2]
  have hTransport := (AddCircle.measurePreserving_mk (1 : ℝ) a).measure_preimage
    (lip.continuous.measurable hE).nullMeasurableSet
  rw [Measure.restrict_apply' measurableSet_Ioc] at hTransport
  change volume (P ∩ Ioc a (a + 1)) = volume (g ⁻¹' E) at hTransport
  calc
    2 * volume E = volume E + volume E := two_mul _
    _ ≤ (L : ℝ≥0∞) * volume (P ∩ Ioc a (b : ℝ)) +
        (L : ℝ≥0∞) * volume (P ∩ Ioc (b : ℝ) (a + 1)) :=
      add_le_add (arcBound hFirst) (arcBound hSecond)
    _ = (L : ℝ≥0∞) * Measure.map g volume E := by
      rw [← mul_add, hSplit, hTransport, Measure.map_apply lip.continuous.measurable hE]

section
/-- The generalized quantile on the unit interval, extended by clamping its argument. -/
private noncomputable def quantile (μ : Measure ℝ) : ℝ → ℝ :=
  IccExtend zero_le_one fun u : Icc (0 : ℝ) 1 =>
    sInf {x ∈ Icc (0 : ℝ) 1 | (u : ℝ) ≤ cdf μ x}

private theorem quantile_eq_sInf {μ : Measure ℝ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    quantile μ u = sInf {x ∈ Icc (0 : ℝ) 1 | u ≤ cdf μ x} :=
  IccExtend_of_mem _ _ hu

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

private theorem measure_Iic_eq_one_of_one_le (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0)
    {x : ℝ} (hx : 1 ≤ x) : μ (Iic x) = 1 := by
  apply (prob_compl_eq_zero_iff measurableSet_Iic).mp
  exact measure_mono_null (compl_subset_compl.mpr fun _ hz => hz.2.trans hx) hμ

private theorem cdf_eq_one_of_one_le (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0)
    {x : ℝ} (hx : 1 ≤ x) : cdf μ x = 1 := by
  rw [cdf_eq_real, measureReal_def, measure_Iic_eq_one_of_one_le hμ hx, ENNReal.toReal_one]

private theorem quantile_isLeast (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsLeast {x ∈ Icc (0 : ℝ) 1 | u ≤ cdf μ x} (quantile μ u) := by
  rw [quantile_eq_sInf hu]
  let s := {x ∈ Icc (0 : ℝ) 1 | u ≤ cdf μ x}
  have hne : s.Nonempty := ⟨1, ⟨⟨zero_le_one, le_rfl⟩, by
    rw [cdf_eq_one_of_one_le hμ le_rfl]
    exact hu.2⟩⟩
  have hb : BddBelow s := ⟨0, fun _ hz => hz.1.1⟩
  have hleast : sInf s ∈ lowerBounds s := fun _ hz => csInf_le hb hz
  have hcl : sInf s ∈ closure s := csInf_mem_closure hne hb
  have hmem : sInf s ∈ Icc (0 : ℝ) 1 :=
    (closure_minimal (fun _ hz => hz.1) isClosed_Icc) hcl
  have hright : ContinuousWithinAt (cdf μ) s (sInf s) :=
    ((cdf μ).right_continuous _).mono fun _ hz => hleast hz
  have hcdf : cdf μ (sInf s) ∈ closure (Ici u) :=
    hright.mem_closure hcl (fun _ hz => hz.2)
  exact ⟨⟨hmem, isClosed_Ici.closure_subset hcdf⟩, hleast⟩

private theorem quantile_mem (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) (u : ℝ) :
    quantile μ u ∈ Icc (0 : ℝ) 1 := by
  let v := projIcc (0 : ℝ) 1 zero_le_one u
  have hv := (quantile_isLeast hμ v.property).1.1
  rwa [quantile_eq_sInf v.property] at hv

private theorem quantile_le_iff (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0)
    {u x : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    quantile μ u ≤ x ↔ u ≤ cdf μ x := by
  have hleast := quantile_isLeast hμ hu
  exact ⟨fun h => hleast.1.2.trans (monotone_cdf μ h), fun h => hleast.2 ⟨hx, h⟩⟩

private theorem quantile_zero (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0) : quantile μ 0 = 0 :=
  ((quantile_le_iff hμ (left_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)).2
    (cdf_nonneg μ 0)).antisymm (quantile_mem hμ 0).1

private theorem measureReal_Ioo_eq_cdf_sub {x y : ℝ} (hxy : x < y) :
    μ.real (Ioo x y) = Function.leftLim (cdf μ) y - cdf μ x := by
  have hmass := ((cdf μ).measure_Ioo (a := x) (b := y))
  rw [measure_cdf μ] at hmass
  rw [measureReal_def, hmass, ENNReal.toReal_ofReal (sub_nonneg.mpr
    ((monotone_cdf μ).le_leftLim hxy))]

private theorem density_Ioo {L : ℝ≥0}
    (h_density : ∀ E ⊆ Icc (0 : ℝ) 1, MeasurableSet E →
      2 * (volume : Measure ℝ) E ≤ (L : ℝ≥0∞) * μ E)
    {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y) :
    2 * (y - x) ≤ (L : ℝ) * μ.real (Ioo x y) := by
  have h := h_density (Ioo x y) (fun _ hz => ⟨hx.trans hz.1.le, hz.2.le.trans hy⟩)
    measurableSet_Ioo
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top μ _)) h
  simpa [Real.volume_Ioo, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy),
    measureReal_def] using this

private theorem quantile_one {L : ℝ≥0} (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0)
    (h_density : ∀ E ⊆ Icc (0 : ℝ) 1, MeasurableSet E →
      2 * (volume : Measure ℝ) E ≤ (L : ℝ≥0∞) * μ E) :
    quantile μ 1 = 1 := by
  have hmem := quantile_mem hμ 1
  apply hmem.2.antisymm
  by_contra! hlt
  have hcdf : 1 ≤ cdf μ (quantile μ 1) :=
    (quantile_isLeast hμ (right_mem_Icc.mpr zero_le_one)).1.2
  have hmass : μ.real (Ioo (quantile μ 1) 1) ≤ 0 := by
    rw [measureReal_Ioo_eq_cdf_sub hlt, sub_nonpos]
    exact ((monotone_cdf μ).leftLim_le (le_refl (1 : ℝ))).trans ((cdf_le_one μ 1).trans hcdf)
  have hd := density_Ioo h_density hmem.1 le_rfl hlt.le
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos L.coe_nonneg hmass
  linarith only [hd, hnonpos, hlt]

private theorem quantile_eq_zero_of_nonpos (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0)
    {u : ℝ} (hu : u ≤ 0) : quantile μ u = 0 := by
  calc
    quantile μ u = quantile μ 0 := by
      unfold quantile
      rw [IccExtend_of_le_left _ _ hu, IccExtend_left]
    _ = 0 := quantile_zero hμ

private theorem quantile_eq_one_of_one_le {L : ℝ≥0} (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0)
    (h_density : ∀ E ⊆ Icc (0 : ℝ) 1, MeasurableSet E →
      2 * (volume : Measure ℝ) E ≤ (L : ℝ≥0∞) * μ E)
    {u : ℝ} (hu : 1 ≤ u) : quantile μ u = 1 := by
  calc
    quantile μ u = quantile μ 1 := by
      unfold quantile
      rw [IccExtend_of_right_le _ _ hu, IccExtend_right]
    _ = 1 := quantile_one hμ h_density

private theorem measureReal_Ioo_quantile_le (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (hxy : quantile μ u < quantile μ v) :
    μ.real (Ioo (quantile μ u) (quantile μ v)) ≤ v - u := by
  have hu_cdf := (quantile_isLeast hμ hu).1.2
  have hv_left : Function.leftLim (cdf μ) (quantile μ v) ≤ v := by
    apply le_of_tendsto ((monotone_cdf μ).tendsto_leftLim _)
    filter_upwards [Ioo_mem_nhdsLT hxy] with z hz
    have hz_mem : z ∈ Icc (0 : ℝ) 1 :=
      ⟨(quantile_mem hμ u).1.trans hz.1.le, hz.2.le.trans (quantile_mem hμ v).2⟩
    exact le_of_lt (lt_of_not_ge fun h => hz.2.not_ge ((quantile_le_iff hμ hv hz_mem).2 h))
  rw [measureReal_Ioo_eq_cdf_sub hxy]
  exact sub_le_sub hv_left hu_cdf

private theorem quantile_gap {L : ℝ≥0} (hL : (2 : ℝ) ≤ L)
    (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0)
    (h_density : ∀ E ⊆ Icc (0 : ℝ) 1, MeasurableSet E →
      2 * (volume : Measure ℝ) E ≤ (L : ℝ≥0∞) * μ E)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (huv : u ≤ v) :
    (2 / (L : ℝ)) * (quantile μ v - quantile μ u) ≤ v - u := by
  have hL_pos : (0 : ℝ) < L := lt_of_lt_of_le (by norm_num) hL
  rcases le_or_gt (quantile μ v) (quantile μ u) with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h)).trans
      (sub_nonneg.mpr huv)
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hL_pos).2
    calc
      2 * (quantile μ v - quantile μ u) ≤
          (L : ℝ) * μ.real (Ioo (quantile μ u) (quantile μ v)) :=
        density_Ioo h_density (quantile_mem hμ u).1 (quantile_mem hμ v).2 h.le
      _ ≤ (L : ℝ) * (v - u) :=
        mul_le_mul_of_nonneg_left (measureReal_Ioo_quantile_le hμ hu hv h) L.coe_nonneg
      _ = (v - u) * (L : ℝ) := mul_comm _ _

private theorem lipschitzWith_quantile {L : ℝ≥0} (hL : (2 : ℝ) ≤ L)
    (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0)
    (h_density : ∀ E ⊆ Icc (0 : ℝ) 1, MeasurableSet E →
      2 * (volume : Measure ℝ) E ≤ (L : ℝ≥0∞) * μ E) :
    LipschitzWith (L / 2) (quantile μ) := by
  have hsub : LipschitzWith (L / 2) (fun u : Icc (0 : ℝ) 1 => quantile μ u) := by
    apply LipschitzWith.of_dist_le_mul
    have hordered (u v : Icc (0 : ℝ) 1) (huv : u ≤ v) :
        dist (quantile μ v) (quantile μ u) ≤ (↑(L / 2) : ℝ) * dist v u := by
      have huv' : (u : ℝ) ≤ v := huv
      have hmono : quantile μ u ≤ quantile μ v :=
        (quantile_le_iff hμ u.property (quantile_mem hμ v)).2
          (huv'.trans (quantile_isLeast hμ v.property).1.2)
      rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmono),
        abs_of_nonneg (sub_nonneg.mpr huv'), NNReal.coe_div, NNReal.coe_ofNat, div_mul_eq_mul_div]
      have hgap := quantile_gap hL hμ h_density u.property v.property huv'
      have hL_pos : (0 : ℝ) < L := lt_of_lt_of_le (by norm_num) hL
      rw [div_mul_eq_mul_div] at hgap
      have h := (div_le_iff₀ hL_pos).1 hgap
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      rwa [mul_comm (quantile μ v - quantile μ u) 2, mul_comm (L : ℝ) ((v : ℝ) - u)]
    intro u v
    rcases le_total u v with huv | hvu
    · rw [dist_comm (quantile μ u), dist_comm u v]
      exact hordered u v huv
    · exact hordered v u hvu
  have hcompose := hsub.comp (LipschitzWith.projIcc (zero_le_one : (0 : ℝ) ≤ 1))
  have hclamp : (fun u : Icc (0 : ℝ) 1 => quantile μ u) ∘ projIcc 0 1 zero_le_one =
      quantile μ := by
    funext u
    exact quantile_eq_sInf (projIcc (0 : ℝ) 1 zero_le_one u).property
  rwa [hclamp, mul_one] at hcompose

private theorem map_quantile (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0)
    (hmeas : Measurable (quantile μ)) :
    Measure.map (quantile μ) ((volume : Measure ℝ).restrict (Icc 0 1)) = μ := by
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc 0 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply hmeas measurableSet_Iic,
    Measure.restrict_apply (hmeas measurableSet_Iic)]
  rcases lt_or_ge x 0 with hx | hx
  · have hpre : quantile μ ⁻¹' Iic x ∩ Icc (0 : ℝ) 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact hx.not_ge ((quantile_mem hμ u).1.trans hu.1)
    rw [hpre, measure_empty]
    have hsub : Iic x ⊆ (Icc (0 : ℝ) 1)ᶜ := fun _ hz hz' => hx.not_ge (hz'.1.trans hz)
    exact (measure_mono_null hsub hμ).symm
  · have hpre : quantile μ ⁻¹' Iic x ∩ Icc (0 : ℝ) 1 = Icc 0 (cdf μ x) := by
      ext u
      change (quantile μ u ≤ x ∧ u ∈ Icc (0 : ℝ) 1) ↔ 0 ≤ u ∧ u ≤ cdf μ x
      have hiff (hu : u ∈ Icc (0 : ℝ) 1) : quantile μ u ≤ x ↔ u ≤ cdf μ x := by
        rcases le_total x 1 with hx' | hx'
        · exact quantile_le_iff hμ hu ⟨hx, hx'⟩
        · rw [cdf_eq_one_of_one_le hμ hx']
          exact ⟨fun _ => hu.2, fun _ => (quantile_mem hμ u).2.trans hx'⟩
      exact ⟨fun h => ⟨h.2.1, (hiff h.2).1 h.1⟩, fun h => by
        have hu : u ∈ Icc (0 : ℝ) 1 := ⟨h.1, h.2.trans (cdf_le_one μ x)⟩
        exact ⟨(hiff hu).2 h.2, hu⟩⟩
    rw [hpre, Real.volume_Icc, sub_zero, ofReal_cdf]

/-- A probability on the unit interval satisfying the lower density bound is the pushforward of
unit-interval Lebesgue measure by its clamped, `L / 2`-Lipschitz quantile. -/
private theorem quantile_realization {L : ℝ≥0} (hL : (2 : ℝ) ≤ L)
    (hμ : μ (Icc (0 : ℝ) 1)ᶜ = 0)
    (h_density : ∀ E ⊆ Icc (0 : ℝ) 1, MeasurableSet E →
      2 * (volume : Measure ℝ) E ≤ (L : ℝ≥0∞) * μ E) :
    LipschitzWith (L / 2) (quantile μ) ∧ quantile μ 0 = 0 ∧ quantile μ 1 = 1 ∧
      MapsTo (quantile μ) (Icc 0 1) (Icc 0 1) ∧
      Measure.map (quantile μ) ((volume : Measure ℝ).restrict (Icc 0 1)) = μ := by
  have hLip := lipschitzWith_quantile hL hμ h_density
  exact ⟨hLip, quantile_zero hμ, quantile_one hμ h_density, fun u _ => quantile_mem hμ u,
    map_quantile hμ hLip.continuous.measurable⟩
end

/-- Composing the quantile with a triangle realizes its law at the circle gain. -/
private theorem mount_quantile (L : ℝ≥0) (μ : Measure ℝ) (Q : ℝ → ℝ)
    (lip : LipschitzWith (L/2) Q) (zero : Q 0=0) (one : Q 1=1)
    (rangeQ : MapsTo Q (Icc 0 1) (Icc 0 1))
    (law : Measure.map Q ((volume : Measure ℝ).restrict (Icc 0 1)) = μ) :
    ∃ g : Phase → ℝ, fullTravel g ∧ LipschitzWith L g ∧ Measure.map g volume = μ := by
  have hf := (triangle_shutter_rigidity 0).1
  let T := triangle (0 : Phase)
  refine ⟨Q ∘ T, ?_, ?_, ?_⟩
  · obtain ⟨rangeT,⟨a,ha⟩,⟨b,hb⟩⟩ := hf.1
    exact ⟨fun x => rangeQ (rangeT x),⟨a,by simpa [T,Function.comp_apply,ha] using zero⟩,
      ⟨b,by simpa [T,Function.comp_apply,hb] using one⟩⟩
  · have both := lip.comp hf.2.1
    convert both using 1
    ring
  · rw [←Measure.map_map lip.continuous.measurable hf.2.1.continuous.measurable]
    exact hf.2.2 ▸ law

/-- A probability carried by the calibrated interval is attainable at gain L exactly when it
dominates the two-arc Lebesgue baseline on every measurable part of the interval. -/
theorem shutter_output_measures (L : ℝ≥0) (hL : (2 : ℝ) ≤ L) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (carried : μ (Icc (0 : ℝ) 1)ᶜ = 0) :
    distributionLaw L μ output := by
  constructor
  · rintro ⟨g,travel,lip,rfl⟩ E meas inc
    exact shutter_output_measure_necessity L hL g travel lip E meas inc
  · intro baseline
    obtain ⟨lip,zero,one,rangeQ,law⟩ := quantile_realization hL carried
      (fun E inc meas => baseline E meas inc)
    exact mount_quantile L μ (quantile μ) lip zero one rangeQ law

end D5.S3.Observer.Conditioning.ShutterOutputMeasures
