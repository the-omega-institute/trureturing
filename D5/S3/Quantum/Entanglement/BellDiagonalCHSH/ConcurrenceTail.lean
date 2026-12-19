/- GID: D5/S3/Quantum/Entanglement/BellDiagonalCHSH/ConcurrenceTail
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/BellDiagonalCHSH/ConcurrenceTail
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strict concurrence survival and conditional squared CHSH half-score. -/

import D5.S3.Quantum.Entanglement.BellDiagonalCHSH.VolumeMoment

/-! Compute the volume and squared CHSH half-score integral above a strict concurrence
threshold in the Bell-diagonal tetrahedron. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Entanglement.BellDiagonalCHSH

open Set MeasureTheory Function
open scoped ENNReal
open D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation (concurrence)

/-- The physical Bell-diagonal states with concurrence strictly above the threshold. -/
def concurrenceTail (a : ℝ) : Set Triple :=
  {p ∈ tetrahedron | a < concurrence (bellWeight p)}

private theorem concurrenceTail_eq_tetrahedron {a : ℝ} (ha : a < 0) :
    concurrenceTail a = tetrahedron := by
  ext p
  change (_ ∧ a < max 0 _) ↔ _
  exact and_iff_left (ha.trans_le (le_max_left _ _))

private def cornerTail (a : ℝ) (j : Fin 4) : Set Triple :=
  {p ∈ tetrahedron | (1 + a) / 2 < bellWeight p j}

private theorem concurrenceTail_eq_iUnion {a : ℝ} (ha : 0 ≤ a) :
    concurrenceTail a = ⋃ j, cornerTail a j := by
  ext p
  change (p ∈ tetrahedron ∧ a < concurrence (bellWeight p)) ↔ _
  rw [concurrence, lt_max_iff, or_iff_right (not_lt_of_ge ha),
    show (a < 2 * Finset.univ.sup' Finset.univ_nonempty (bellWeight p) - 1) ↔
      (1 + a) / 2 < Finset.univ.sup' Finset.univ_nonempty (bellWeight p) by
        constructor <;> intro h <;> linarith, Finset.lt_sup'_iff]
  simp only [Finset.mem_univ, true_and, mem_iUnion]
  constructor
  · rintro ⟨hp, j, hj⟩
    exact ⟨j, hp, hj⟩
  · rintro ⟨j, hp, hj⟩
    exact ⟨hp, j, hj⟩

private theorem concurrenceTail_eq_empty {a : ℝ} (ha : 1 ≤ a) :
    concurrenceTail a = ∅ := by
  rw [concurrenceTail_eq_iUnion (by linarith : 0 ≤ a)]
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨j, hp, hj⟩ := mem_iUnion.mp hp
  have hw : bellWeight p j ≤ 1 := by
    rw [← bellWeight_sum p]
    exact Finset.single_le_sum (f := bellWeight p)
      (fun i _ => (hp : physical p.1 p.2.1 p.2.2) i) (Finset.mem_univ j)
  linarith

private theorem measurable_cornerTail (a : ℝ) (j : Fin 4) : MeasurableSet (cornerTail a j) := by
  have hw : Measurable (fun p : Triple => bellWeight p j) := by
    fin_cases j <;> simp [bellWeight, weights] <;> fun_prop
  exact tetrahedron_measurable.inter (measurableSet_lt measurable_const hw)

private theorem cornerTail_disjoint {a : ℝ} (ha : 0 ≤ a) :
    Pairwise (Disjoint on cornerTail a) := by
  intro i j hij
  change Disjoint (cornerTail a i) (cornerTail a j)
  rw [Set.disjoint_left]
  rintro p ⟨hp, hi⟩ ⟨_, hj⟩
  linarith [bellWeight_pair_le_one hp hij]

private theorem cornerTail_section_iff {a : ℝ} (ha : 0 ≤ a)
    (j : Fin 4) (s : ℝ) (q : ℝ × ℝ) :
    reflectTriple (cornerSigns j) (sumChart (s, q)) ∈ cornerTail a j ↔
      s ∈ Ioc (1 + 2 * a) 3 ∧ q ∈ slice ((s - 1) / 2) := by
  let p := reflectTriple (cornerSigns j) (sumChart (s, q))
  have hw : bellWeight p j = (1 + s) / 4 := by
    change bellWeight (reflectTriple (cornerSigns j) (q.1, q.2, s - q.1 - q.2)) j = _
    rw [reflect_cornerSigns]
    fin_cases j <;> norm_num [bellWeight, weights, sign] <;> ring
  have hcut : (1 + a) / 2 < bellWeight p j ↔ 1 + 2 * a < s := by
    rw [hw]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨hp, hj⟩
    have hcorner : p ∈ bellCorner j := ⟨hp, by linarith⟩
    have h := (corner_section_iff j s q).1 hcorner
    exact ⟨⟨hcut.mp hj, h.1.2⟩, h.2⟩
  · rintro ⟨hs, hq⟩
    have h := (corner_section_iff j s q).2 ⟨⟨by linarith [hs.1], hs.2⟩, hq⟩
    exact ⟨h.1, hcut.mpr hs.1⟩

private theorem integral_concurrence_coordinate {a : ℝ} (ha : a < 1) (f : ℝ → ℝ) :
    (∫ s in Ioo (1 + 2 * a) 3, f ((s - 1) / 2)) = 2 * (∫ c in a..1, f c) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  have h := intervalIntegral.integral_comp_div_sub
    (a := 1 + 2 * a) (b := 3) (c := 2) f (by norm_num) (1 / 2)
  rw [show (1 + 2 * a) / 2 - 1 / 2 = a by ring,
    show (3 : ℝ) / 2 - 1 / 2 = 1 by norm_num, smul_eq_mul] at h
  simpa only [sub_div, div_one] using h

private theorem volume_cornerTail {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (j : Fin 4) :
    volume (cornerTail a j) = ENNReal.ofReal ((1 - a) ^ 3 / 3) := by
  let chart := reflectTriple (cornerSigns j) ∘ sumChart
  let I := Ioc (1 + 2 * a) 3
  let area := fun s : ℝ => (1 - (s - 1) / 2) ^ 2 / 2
  have hchart : MeasurePreserving chart :=
    (preserving_reflectTriple _).comp preserving_sumChart
  rw [← hchart.measure_preimage (measurable_cornerTail a j).nullMeasurableSet]
  change ((volume : Measure ℝ).prod volume) (chart ⁻¹' cornerTail a j) = _
  rw [Measure.prod_apply (hchart.measurable (measurable_cornerTail a j))]
  have hsections (s : ℝ) :
      (Prod.mk s ⁻¹' (chart ⁻¹' cornerTail a j)) =
        if s ∈ I then slice ((s - 1) / 2) else ∅ := by
    ext q
    change (reflectTriple (cornerSigns j) (sumChart (s, q)) ∈ cornerTail a j) ↔ _
    rw [cornerTail_section_iff ha]
    by_cases hs : s ∈ I <;> simp [I, hs]
  rw [show (∫⁻ s, volume (Prod.mk s ⁻¹' (chart ⁻¹' cornerTail a j))) =
      ∫⁻ s in I, volume (slice ((s - 1) / 2)) by
    rw [← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr
    intro s
    rw [hsections]
    change volume (if s ∈ I then slice ((s - 1) / 2) else ∅) =
      I.indicator (fun s => volume (slice ((s - 1) / 2))) s
    by_cases hs : s ∈ I <;> simp [hs]]
  change (∫⁻ s in Ioc (1 + 2 * a) 3, volume (slice ((s - 1) / 2))) = _
  rw [← restrict_Ioo_eq_restrict_Ioc]
  have harea : Continuous area := by dsimp [area]; fun_prop
  have hint : IntegrableOn area (Ioo (1 + 2 * a) 3) :=
    (harea.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  calc
    _ = ∫⁻ s in Ioo (1 + 2 * a) 3, ENNReal.ofReal (area s) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro s hs
      exact volume_slice (by linarith [hs.2])
    _ = ENNReal.ofReal (∫ s in Ioo (1 + 2 * a) 3, area s) := by
      symm
      exact ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun s => by dsimp [area]; positivity)
    _ = _ := by
      congr 1
      change (∫ s in Ioo (1 + 2 * a) 3, (1 - (s - 1) / 2) ^ 2 / 2) = _
      rw [integral_concurrence_coordinate ha' (fun c => (1 - c) ^ 2 / 2)]
      simp only [div_eq_mul_inv]
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_left (fun c : ℝ => c ^ 2) 1, integral_pow]
      ring

private theorem volume_concurrenceTail_raw {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    volume (concurrenceTail a) = ENNReal.ofReal (4 * (1 - a) ^ 3 / 3) := by
  rw [concurrenceTail_eq_iUnion ha, measure_iUnion (cornerTail_disjoint ha) (measurable_cornerTail a),
    tsum_fintype]
  simp_rw [volume_cornerTail ha ha']
  rw [Finset.sum_const, Finset.card_fin, ← ENNReal.ofReal_nsmul]
  congr 1
  ring

private theorem volume_real_concurrenceTail_pos {a : ℝ} (ha : a < 1) :
    0 < volume.real (concurrenceTail a) := by
  by_cases hn : a < 0
  · rw [concurrenceTail_eq_tetrahedron hn, volume_tetrahedron_real]
    norm_num
  · have h : 0 < 4 * (1 - a) ^ 3 / 3 := by positivity
    rwa [measureReal_def, volume_concurrenceTail_raw (le_of_not_gt hn) ha, ENNReal.toReal_ofReal h.le]

private theorem integral_slice_moment (a : ℝ) :
    2 * (∫ c in a..1, (1 - c) ^ 2 / 2 * ((19 * c ^ 2 + 22 * c + 13) / 27)) =
      (1 - a) ^ 3 * (19 * a ^ 2 + 37 * a + 34) / 135 := by
  let f := fun c : ℝ => (1 - c) ^ 2 / 2 * ((19 * c ^ 2 + 22 * c + 13) / 27)
  let F := fun c : ℝ => -((1 - c) ^ 3 * (19 * c ^ 2 + 37 * c + 34)) / 270
  have hderiv (c : ℝ) : HasDerivAt F (f c) c := by
    have h₁ := (((hasDerivAt_id c).const_sub (1 : ℝ)).pow 3)
    have h₂ := ((((hasDerivAt_pow 2 c).const_mul (19 : ℝ)).add
      ((hasDerivAt_id c).const_mul (37 : ℝ))).add_const (34 : ℝ))
    convert ((h₁.mul h₂).neg.div_const (270 : ℝ)) using 1
    · rfl
    · dsimp [f]
      ring
  have hcont : Continuous f := by dsimp [f]; fun_prop
  change 2 * (∫ c in a..1, f c) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun c _ => hderiv c)
    (hcont.intervalIntegrable a 1)]
  dsimp [F]
  ring

private theorem integral_cornerTail {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (j : Fin 4) :
    (∫ p in cornerTail a j, squaredScore p) =
      (1 - a) ^ 3 * (19 * a ^ 2 + 37 * a + 34) / 135 := by
  let A := reflectTriple (cornerSigns j) ⁻¹' cornerTail a j
  have hm := preserving_reflectTriple (cornerSigns j)
  have hcorner := measurable_cornerTail a j
  have hA : MeasurableSet A := hm.measurable hcorner
  have hint : IntegrableOn squaredScore A volume := by
    have hf : IntegrableOn squaredScore (cornerTail a j) volume :=
      (integrableOn_box tetrahedron_subset_box).mono_set (fun _ hp => hp.1)
    simpa only [IntegrableOn, Function.comp_def, score_reflectTriple]
      using (hm.restrict_preimage hcorner).integrable_comp_of_integrable hf
  rw [← integral_reflection (cornerSigns j) hcorner]
  change (∫ p in A, squaredScore p) = _
  rw [integral_via_sumChart hA (I := Ioc (1 + 2 * a) 3) measurableSet_Ioc hint
    (fun s q h => ((cornerTail_section_iff ha j s q).1 h).1),
    integral_Ioc_eq_integral_Ioo]
  let f := fun c : ℝ => (1 - c) ^ 2 / 2 * ((19 * c ^ 2 + 22 * c + 13) / 27)
  calc
    _ = ∫ s in Ioo (1 + 2 * a) 3, f ((s - 1) / 2) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      dsimp only
      rw [show (fun q => sumChart (s, q)) ⁻¹' A = slice ((s - 1) / 2) by
        ext q
        exact (cornerTail_section_iff ha j s q).trans (and_iff_right ⟨hs.1, hs.2.le⟩)]
      have hthird (q : ℝ × ℝ) :
          sumChart (s, q) = (q.1, q.2, third ((s - 1) / 2) q) := by
        change (q.1, q.2, s - q.1 - q.2) = _
        congr 2
        unfold third
        ring
      simp_rw [hthird]
      exact raw_chart_moment (by linarith [hs.1]) (by linarith [hs.2])
    _ = _ := by rw [integral_concurrence_coordinate ha']; exact integral_slice_moment a

/-- The strict concurrence survival probability under uniform tetrahedron volume. -/
theorem concurrenceTail_volume_normalized (a : ℝ) :
    volume.real (concurrenceTail a) / volume.real tetrahedron =
      if a < 0 then 1 else if a < 1 then (1 - a) ^ 3 / 2 else 0 := by
  by_cases hn : a < 0
  · rw [ite_eq_left hn, concurrenceTail_eq_tetrahedron hn, volume_tetrahedron_real]
    norm_num
  · rw [ite_eq_right hn]
    by_cases ha : a < 1
    · rw [ite_eq_left ha, volume_tetrahedron_real, measureReal_def,
        volume_concurrenceTail_raw (le_of_not_gt hn) ha, ENNReal.toReal_ofReal (by positivity)]
      ring
    · rw [ite_eq_right ha, concurrenceTail_eq_empty (le_of_not_gt ha)]
      simp

/-- The uniform mean of the squared CHSH half-score on the strict concurrence tail. -/
theorem concurrenceTail_score_second_moment {a : ℝ} (ha : a < 1) :
    (∫ p in concurrenceTail a, scoreSq p.1 p.2.1 p.2.2 ∂volume) / volume.real (concurrenceTail a) =
      if a < 0 then 47 / 90 else (19 * a ^ 2 + 37 * a + 34) / 45 := by
  by_cases hn : a < 0
  · rw [ite_eq_left hn, concurrenceTail_eq_tetrahedron hn]
    exact tetrahedron_score_second_moment
  · rw [ite_eq_right hn, div_eq_iff (volume_real_concurrenceTail_pos ha).ne']
    change (∫ p in concurrenceTail a, squaredScore p) = _
    have hnonneg := le_of_not_gt hn
    have hint (j : Fin 4) : IntegrableOn squaredScore (cornerTail a j) volume :=
      (integrableOn_box tetrahedron_subset_box).mono_set (fun _ hp => hp.1)
    rw [concurrenceTail_eq_iUnion hnonneg,
      integral_iUnion_fintype (measurable_cornerTail a) (cornerTail_disjoint hnonneg) hint,
      ← concurrenceTail_eq_iUnion hnonneg, measureReal_def, volume_concurrenceTail_raw hnonneg ha,
      ENNReal.toReal_ofReal (by positivity)]
    simp_rw [integral_cornerTail hnonneg ha]
    rw [Finset.sum_const, Finset.card_fin]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring

end D5.S3.Quantum.Entanglement.BellDiagonalCHSH
