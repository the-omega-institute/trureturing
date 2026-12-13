/- GID: D5/S3/Quantum/Entanglement/BellDiagonalCHSH/VolumeMoment
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/BellDiagonalCHSH/VolumeMoment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact volume means of the squared Bell-diagonal CHSH half-score. -/

import D5.S3.Quantum.Entanglement.BellDiagonalCHSH.CornerTransport
import D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Moment
import D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Octahedron
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Integrate the squared CHSH half-score in the correlation coordinates using
unsigned plane sections of the separable octahedron and of the four Bell corners. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Entanglement.BellDiagonalCHSH

open Set MeasureTheory Filter Function
open scoped ENNReal
open D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation (concurrence)

private def squaredScore (p : Triple) : ℝ := scoreSq p.1 p.2.1 p.2.2

private theorem continuous_squaredScore : Continuous squaredScore := by
  unfold squaredScore scoreSq
  fun_prop

private theorem score_chart (c : ℝ) (p : ℝ × ℝ) :
    squaredScore (p.1, p.2, third c p) = (score c p) ^ 2 := by
  unfold squaredScore score
  rw [Real.sq_sqrt (by unfold scoreSq; positivity)]
  simp [scoreSq]

private theorem raw_chart_moment {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    (∫ p in slice c, squaredScore (p.1, p.2, third c p) ∂volume) =
      ((1 - c) ^ 2 / 2) * ((19 * c ^ 2 + 22 * c + 13) / 27) := by
  simp_rw [score_chart]
  have h := score_second_moment hc hc'
  rw [measureReal_def, volume_slice hc', ENNReal.toReal_ofReal (by positivity)] at h
  have harea : 0 < (1 - c) ^ 2 / 2 := by positivity
  rw [(div_eq_iff harea.ne').mp h, mul_comm]

private def sumChart (p : Triple) : Triple := (p.2.1, p.2.2, p.1 - p.2.1 - p.2.2)

private theorem preserving_sumChart : MeasurePreserving sumChart := by
  have hassoc := volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)
  have hswap := Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (ℝ × ℝ)))
  have hskew : MeasurePreserving
      (fun p : (ℝ × ℝ) × ℝ => (p.1, p.2 - p.1.1 - p.1.2)) := by
    refine (MeasurePreserving.id (volume : Measure (ℝ × ℝ))).skew_product
      (g := fun q z => z - q.1 - q.2) ?_ ?_
    · change Measurable (fun p : (ℝ × ℝ) × ℝ => p.2 - p.1.1 - p.1.2)
      fun_prop
    · exact ae_of_all _ fun q => by
        simp_rw [sub_sub, sub_eq_add_neg]
        exact map_add_right_eq_self volume _
  exact hassoc.comp (hskew.comp hswap)

private theorem integral_via_sumChart {A : Set Triple} {I : Set ℝ}
    (hA : MeasurableSet A) (hI : MeasurableSet I)
    (hf : IntegrableOn squaredScore A volume)
    (hs : ∀ s q, sumChart (s, q) ∈ A → s ∈ I) :
    (∫ p in A, squaredScore p ∂volume) =
      ∫ s in I, (∫ q in (fun q => sumChart (s, q)) ⁻¹' A,
        squaredScore (sumChart (s, q)) ∂volume) ∂volume := by
  have hi : Integrable (A.indicator squaredScore) (volume : Measure Triple) :=
    (integrable_indicator_iff hA).2 hf
  rw [← integral_indicator hA]
  have hMapped : Integrable (A.indicator squaredScore)
      (Measure.map sumChart (volume : Measure Triple)) := by
    rwa [preserving_sumChart.map_eq]
  have hmap := integral_map preserving_sumChart.measurable.aemeasurable
    hMapped.aestronglyMeasurable
  rw [preserving_sumChart.map_eq] at hmap
  rw [hmap]
  change (∫ p, A.indicator squaredScore (sumChart p)
    ∂((volume : Measure ℝ).prod volume)) = _
  have hFubini := integral_prod (A.indicator squaredScore ∘ sumChart)
    (hMapped.comp_measurable preserving_sumChart.measurable)
  simp only [Function.comp_apply] at hFubini
  rw [hFubini, ← integral_indicator hI]
  apply integral_congr_ae
  exact ae_of_all _ fun s => by
    have hsection : MeasurableSet ((fun q => sumChart (s, q)) ⁻¹' A) :=
      preserving_sumChart.measurable.comp (measurable_const.prodMk measurable_id) hA
    by_cases h : s ∈ I
    · rw [indicator_of_mem h]
      dsimp only
      rw [← integral_indicator hsection]
      congr 1
    · rw [indicator_of_notMem h]
      apply integral_eq_zero_of_ae
      exact ae_of_all _ fun q => indicator_of_notMem (fun hq => h (hs s q hq)) _

private def positiveOctant : Set Triple :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ 1}

private theorem measurable_positiveOctant : MeasurableSet positiveOctant := by
  simp only [positiveOctant, Set.ofPred_and]
  exact (measurableSet_le measurable_const (by fun_prop)).inter
    ((measurableSet_le measurable_const (by fun_prop)).inter
      ((measurableSet_le measurable_const (by fun_prop)).inter
        (measurableSet_le (by fun_prop) measurable_const)))

private theorem integrableOn_box {A : Set Triple}
    (hs : A ⊆ Icc ((-1, -1, -1) : Triple) (1, 1, 1)) :
    IntegrableOn squaredScore A volume :=
  (continuous_squaredScore.continuousOn.integrableOn_compact isCompact_Icc).mono_set hs

private theorem positiveOctant_subset_box :
    positiveOctant ⊆ Icc ((-1, -1, -1) : Triple) (1, 1, 1) := by
  rintro ⟨x, y, z⟩ ⟨hx, hy, hz, h⟩
  exact ⟨⟨by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith⟩⟩

private def radialSection (s : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ 0 ≤ s - q.1 - q.2}

private theorem preimage_radialSection {s : ℝ} (hs : 0 < s) :
    (fun q : ℝ × ℝ => s • q) ⁻¹' radialSection s = slice 0 := by
  ext q
  change (0 ≤ s * q.1 ∧ 0 ≤ s * q.2 ∧ 0 ≤ s - s * q.1 - s * q.2) ↔
    (0 ≤ q.1 ∧ 0 ≤ q.2 ∧ 0 ≤ 1 + 2 * 0 - q.1 - q.2)
  rw [show s - s * q.1 - s * q.2 = s * (1 + 2 * 0 - q.1 - q.2) by ring]
  simp [mul_nonneg_iff_of_pos_left hs]

private theorem radial_volume_map {s : ℝ} (hs : 0 < s) :
    (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal (s ^ 2) • Measure.map (fun q : ℝ × ℝ => s • q) volume := by
  have hm : Measurable (fun q : ℝ × ℝ => s • q) := by fun_prop
  have hsurj : Surjective (fun q : ℝ × ℝ => s • q) := fun q =>
    ⟨s⁻¹ • q, by
      change s • (s⁻¹ • q) = q
      rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]⟩
  have hlin : (fun q : ℝ × ℝ => s • q) =
      fun q => planeLinear s 0 0 s q + (0 : ℝ × ℝ) := by
    funext q
    apply Prod.ext <;> simp [planeLinear, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ext S hS
  rw [Measure.smul_apply, Measure.map_apply hm hS]
  calc
    volume S = volume ((fun q : ℝ × ℝ => s • q) ''
        ((fun q : ℝ × ℝ => s • q) ⁻¹' S)) := by
      rw [image_preimage_eq S hsurj]
    _ = ENNReal.ofReal (s ^ 2) • volume ((fun q : ℝ × ℝ => s • q) ⁻¹' S) := by
      conv_lhs => rw [congrArg (fun f => f '' ((fun q : ℝ × ℝ => s • q) ⁻¹' S)) hlin]
      rw [volume_planeAffine]
      simp [abs_of_nonneg (mul_nonneg hs.le hs.le), pow_two, smul_eq_mul]

private theorem squaredScore_smul (s : ℝ) (p : Triple) :
    squaredScore (s • p) = s ^ 2 * squaredScore p := by
  have h (x y : ℝ) : (s * x) ^ 2 + (s * y) ^ 2 = s ^ 2 * (x ^ 2 + y ^ 2) := by ring
  simp only [squaredScore, scoreSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h]
  rw [← mul_max_of_nonneg _ _ (sq_nonneg s), ← mul_max_of_nonneg _ _ (sq_nonneg s)]

private theorem radial_section_moment {s : ℝ} (hs : 0 < s) :
    (∫ q in radialSection s, squaredScore (sumChart (s, q)) ∂volume) = (13 / 54) * s ^ 4 := by
  let f := fun q : ℝ × ℝ => squaredScore (sumChart (s, q))
  have hf : Continuous f := continuous_squaredScore.comp (by unfold sumChart; fun_prop)
  have hm : Measurable (fun q : ℝ × ℝ => s • q) := by fun_prop
  have hR : MeasurableSet (radialSection s) := by
    simp only [radialSection, Set.ofPred_and]
    exact (measurableSet_le measurable_const (by fun_prop)).inter
      ((measurableSet_le measurable_const (by fun_prop)).inter
        (measurableSet_le measurable_const (by fun_prop)))
  change (∫ q in radialSection s, f q ∂volume) = _
  rw [radial_volume_map hs, Measure.restrict_smul, integral_smul_measure,
    setIntegral_map hR hf.aestronglyMeasurable hm.aemeasurable, preimage_radialSection hs,
    ENNReal.toReal_ofReal (sq_nonneg s), smul_eq_mul]
  have h (q : ℝ × ℝ) : f (s • q) =
      s ^ 2 * squaredScore (q.1, q.2, third 0 q) := by
    change squaredScore (sumChart (s, s • q)) = _
    rw [show sumChart (s, s • q) = s • (q.1, q.2, third 0 q) by
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · change s - s * q.1 - s * q.2 = s * (1 + 2 * 0 - q.1 - q.2)
          ring]
    exact squaredScore_smul _ _
  simp_rw [h, integral_const_mul]
  rw [raw_chart_moment (by norm_num : (0 : ℝ) ≤ 0) (by norm_num)]
  ring

private theorem integral_positiveOctant :
    (∫ p in positiveOctant, squaredScore p ∂volume) = 13 / 270 := by
  rw [integral_via_sumChart measurable_positiveOctant (I := Icc 0 1) measurableSet_Icc
    (integrableOn_box positiveOctant_subset_box)]
  · rw [integral_Icc_eq_integral_Ioc]
    calc
      _ = ∫ s in Ioc (0 : ℝ) 1, (13 / 54) * s ^ 4 := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s hs
        dsimp only
        rw [show (fun q => sumChart (s, q)) ⁻¹' positiveOctant = radialSection s by
          ext q
          change (0 ≤ q.1 ∧ 0 ≤ q.2 ∧ 0 ≤ s - q.1 - q.2 ∧ q.1 + q.2 + (s - q.1 - q.2) ≤ 1) ↔
            (0 ≤ q.1 ∧ 0 ≤ q.2 ∧ 0 ≤ s - q.1 - q.2)
          rw [show q.1 + q.2 + (s - q.1 - q.2) = s by ring]
          simp only [hs.2, and_true]]
        exact radial_section_moment hs.1
      _ = _ := by
        rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_const_mul, integral_pow]
        norm_num
  · rintro s q ⟨hx, hy, hz, h⟩
    exact ⟨by dsimp [sumChart] at hx hy hz; linarith,
      by dsimp [sumChart] at h; linarith⟩

private def flipCoord (b : Bool) (x : ℝ) : ℝ := if b then -x else x

private theorem preserving_flipCoord (b : Bool) : MeasurePreserving (flipCoord b) := by
  cases b
  · exact MeasurePreserving.id volume
  · exact Measure.measurePreserving_neg volume

private theorem flipCoord_sq (b : Bool) (x : ℝ) : flipCoord b x ^ 2 = x ^ 2 := by
  cases b <;> simp [flipCoord]

private def reflectTriple (i : Bool × Bool × Bool) (p : Triple) : Triple :=
  (flipCoord i.1 p.1, flipCoord i.2.1 p.2.1, flipCoord i.2.2 p.2.2)

private theorem preserving_reflectTriple (i : Bool × Bool × Bool) :
    MeasurePreserving (reflectTriple i) :=
  (preserving_flipCoord i.1).prod ((preserving_flipCoord i.2.1).prod
    (preserving_flipCoord i.2.2))

private theorem score_reflectTriple (i : Bool × Bool × Bool) (p : Triple) :
    squaredScore (reflectTriple i p) = squaredScore p := by
  simp only [reflectTriple, squaredScore, scoreSq, flipCoord_sq]

private theorem integral_reflection (i : Bool × Bool × Bool) {A : Set Triple}
    (hA : MeasurableSet A) :
    (∫ p in (reflectTriple i) ⁻¹' A, squaredScore p ∂volume) =
      ∫ p in A, squaredScore p ∂volume := by
  have h := setIntegral_map (μ := (volume : Measure Triple)) hA
    (f := squaredScore) continuous_squaredScore.aestronglyMeasurable
    (preserving_reflectTriple i).measurable.aemeasurable
  rw [(preserving_reflectTriple i).map_eq] at h
  simpa only [score_reflectTriple] using h.symm

private def orthant (i : Bool × Bool × Bool) : Set Triple :=
  reflectTriple i ⁻¹' positiveOctant

private theorem octahedron_eq_iUnion_orthant : octahedron = ⋃ i, orthant i := by
  have habs (b : Bool) (x : ℝ) : |flipCoord b x| = |x| := by
    cases b <;> simp [flipCoord]
  have hchoose (x : ℝ) : flipCoord (decide (x < 0)) x = |x| := by
    by_cases hx : x < 0
    · simp [flipCoord, hx, abs_of_neg hx]
    · simp [flipCoord, hx, abs_of_nonneg (le_of_not_gt hx)]
  ext ⟨x, y, z⟩
  simp only [mem_iUnion]
  change (|x|+|y|+|z| ≤ 1) ↔ ∃ i, reflectTriple i (x, y, z) ∈ positiveOctant
  constructor
  · intro h
    refine ⟨(decide (x < 0), decide (y < 0), decide (z < 0)), ?_⟩
    simpa only [reflectTriple, positiveOctant, mem_ofPred_eq, hchoose, abs_nonneg, true_and]
      using h
  · rintro ⟨i, hi⟩
    obtain ⟨hx, hy, hz, h⟩ := hi
    change flipCoord i.1 x + flipCoord i.2.1 y + flipCoord i.2.2 z ≤ 1 at h
    change 0 ≤ flipCoord i.1 x at hx
    change 0 ≤ flipCoord i.2.1 y at hy
    change 0 ≤ flipCoord i.2.2 z at hz
    simpa only [← habs i.1 x, ← habs i.2.1 y, ← habs i.2.2 z,
      abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg hz] using h

private theorem ae_coordinates_ne_zero :
    ∀ᵐ p : Triple ∂volume, p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 := by
  have hx : volume {p : Triple | p.1 = 0} = 0 := by
    rw [show {p : Triple | p.1 = 0} = ({0} : Set ℝ) ×ˢ (univ : Set (ℝ × ℝ)) by
      ext p
      simp]
    change ((volume : Measure ℝ).prod volume) (({0} : Set ℝ) ×ˢ (univ : Set (ℝ × ℝ))) = 0
    rw [Measure.prod_prod, measure_singleton, zero_mul]
  have hmeas : MeasurableSet {p : Triple | p.1 = 0} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hy : volume {p : Triple | p.2.1 = 0} = 0 := by
    exact (preserving_swapXY.measure_preimage hmeas.nullMeasurableSet).trans hx
  have hz : volume {p : Triple | p.2.2 = 0} = 0 := by
    exact ((preserving_swapXY.comp preserving_swapYZ).measure_preimage
      hmeas.nullMeasurableSet).trans hx
  have hn (f : Triple → ℝ) (hf : volume {p | f p = 0} = 0) :
      ∀ᵐ p ∂volume, f p ≠ 0 := ae_iff.mpr (by simpa only [not_ne_iff] using hf)
  exact (hn _ hx).and ((hn _ hy).and (hn _ hz))

private theorem orthants_aeDisjoint :
    Pairwise (AEDisjoint (volume : Measure Triple) on orthant) := by
  intro i j hij
  have hsign (a b : Bool) {x : ℝ} (hx : x ≠ 0)
      (ha : 0 ≤ flipCoord a x) (hb : 0 ≤ flipCoord b x) : a = b := by
    cases a <;> cases b
    · rfl
    · exact (hx (le_antisymm (by simpa [flipCoord] using hb) ha)).elim
    · exact (hx (le_antisymm (by simpa [flipCoord] using ha) hb)).elim
    · rfl
  change volume (orthant i ∩ orthant j) = 0
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_coordinates_ne_zero] with p hp
  rintro ⟨hi, hj⟩
  change reflectTriple i p ∈ positiveOctant at hi
  change reflectTriple j p ∈ positiveOctant at hj
  exact hij (Prod.ext (hsign _ _ hp.1 hi.1 hj.1)
    (Prod.ext (hsign _ _ hp.2.1 hi.2.1 hj.2.1) (hsign _ _ hp.2.2 hi.2.2.1 hj.2.2.1)))

private theorem octahedron_subset_box :
    octahedron ⊆ Icc ((-1, -1, -1) : Triple) (1, 1, 1) := by
  rintro ⟨x, y, z⟩ h
  change |x| + |y| + |z| ≤ 1 at h
  have hx : |x| ≤ 1 := by linarith [abs_nonneg y, abs_nonneg z]
  have hy : |y| ≤ 1 := by linarith [abs_nonneg x, abs_nonneg z]
  have hz : |z| ≤ 1 := by linarith [abs_nonneg x, abs_nonneg y]
  exact ⟨⟨(abs_le.mp hx).1, (abs_le.mp hy).1, (abs_le.mp hz).1⟩,
    ⟨(abs_le.mp hx).2, (abs_le.mp hy).2, (abs_le.mp hz).2⟩⟩

private theorem raw_octahedron_moment :
    (∫ p in octahedron, squaredScore p ∂volume) = 52 / 135 := by
  have hint := integrableOn_box octahedron_subset_box
  rw [octahedron_eq_iUnion_orthant] at hint ⊢
  rw [integral_iUnion_ae (s := orthant) (fun i => ((preserving_reflectTriple i).measurable
    measurable_positiveOctant).nullMeasurableSet) orthants_aeDisjoint hint, tsum_fintype]
  simp_rw [orthant, integral_reflection _ measurable_positiveOctant, integral_positiveOctant]
  norm_num

/-- The separable Bell - diagonal octahedron has squared half - score mean `13 / 45`
under uniform correlation volume. -/
theorem octahedron_score_second_moment :
    (∫ p in octahedron, scoreSq p.1 p.2.1 p.2.2 ∂volume) / volume.real octahedron =
      13 / 45 := by
  change (∫ p in octahedron, squaredScore p ∂volume) / volume.real octahedron = _
  rw [raw_octahedron_moment, measureReal_def, volume_octahedron,
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private noncomputable def bellWeight (p : Triple) : Fin 4 → ℝ := weights p.1 p.2.1 p.2.2

private theorem bellWeight_sum (p : Triple) : ∑ i, bellWeight p i = 1 := by
  simp [bellWeight, weights, Fin.sum_univ_succ]
  ring

private theorem bellWeight_pair_le_one {p : Triple} (hp : p ∈ tetrahedron)
    {i j : Fin 4} (hij : i ≠ j) : bellWeight p i + bellWeight p j ≤ 1 := by
  rw [← bellWeight_sum p]
  simpa [hij] using (Finset.sum_le_sum_of_subset_of_nonneg
    (f := bellWeight p) (s := {i, j}) (t := Finset.univ) (Finset.subset_univ _)
    (fun k _ _ => (hp : physical p.1 p.2.1 p.2.2) k))

private theorem octahedron_iff_weights (p : Triple) :
    p ∈ octahedron ↔ p ∈ tetrahedron ∧ ∀ j, bellWeight p j ≤ 1 / 2 := by
  rcases p with ⟨x, y, z⟩
  change (|x|+|y|+|z| ≤ 1) ↔ physical x y z ∧ ∀ j, weights x y z j ≤ 1 / 2
  constructor
  · intro h
    have ax := le_abs_self x
    have ay := le_abs_self y
    have az := le_abs_self z
    have nx := neg_le_abs x
    have ny := neg_le_abs y
    have nz := neg_le_abs z
    exact ⟨fun j => by fin_cases j <;> simp [weights] <;> linarith,
      fun j => by fin_cases j <;> simp [weights] <;> linarith⟩
  · rintro ⟨hp, h⟩
    rw [physical_iff] at hp
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp [weights] at h0 h1 h2 h3
    rcases hp with ⟨hp0, hp1, hp2, hp3⟩
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
      rcases le_total 0 z with hz | hz <;>
      simp only [abs_of_nonneg, abs_of_nonpos, *] <;> linarith

private theorem concurrence_zero_iff (p : Triple) :
    concurrence (bellWeight p) = 0 ↔ ∀ j, bellWeight p j ≤ 1 / 2 := by
  rw [concurrence, max_eq_left_iff]
  constructor
  · intro h j
    linarith [Finset.le_sup' (bellWeight p) (Finset.mem_univ j)]
  · intro h
    have hm : Finset.univ.sup' Finset.univ_nonempty (bellWeight p) ≤ 1 / 2 :=
      Finset.sup'_le _ _ (fun j _ => h j)
    linarith

private def bellCorner (j : Fin 4) : Set Triple :=
  {p ∈ tetrahedron | 1 / 2 < bellWeight p j}

private theorem measurable_bellCorner (j : Fin 4) : MeasurableSet (bellCorner j) := by
  have hw : Measurable (fun p : Triple => bellWeight p j) := by
    fin_cases j <;> simp [bellWeight, weights] <;> fun_prop
  exact tetrahedron_measurable.inter (measurableSet_lt measurable_const hw)

private theorem bellCorner_disjoint : Pairwise (Disjoint on bellCorner) := by
  intro i j hij
  change Disjoint (bellCorner i) (bellCorner j)
  rw [Set.disjoint_left]
  rintro p ⟨hp, hi⟩ ⟨_, hj⟩
  linarith [bellWeight_pair_le_one hp hij]

private theorem tetrahedron_partition : tetrahedron = octahedron ∪ ⋃ j, bellCorner j := by
  ext p
  simp only [mem_union, mem_iUnion]
  constructor
  · intro hp
    by_cases h : concurrence (bellWeight p) = 0
    · exact Or.inl ((octahedron_iff_weights p).2 ⟨hp, (concurrence_zero_iff p).mp h⟩)
    · rw [concurrence_zero_iff] at h
      obtain ⟨j, hj⟩ := not_forall.mp h
      exact Or.inr ⟨j, hp, lt_of_not_ge hj⟩
  · rintro (ho | ⟨j, hj⟩)
    · exact ((octahedron_iff_weights p).1 ho).1
    · exact hj.1

private theorem octahedron_disjoint_corners : Disjoint octahedron (⋃ j, bellCorner j) := by
  rw [Set.disjoint_left]
  intro p hp hc
  obtain ⟨j, hj⟩ := mem_iUnion.mp hc
  exact (not_lt_of_ge (((octahedron_iff_weights p).1 hp).2 j)) hj.2

private theorem tetrahedron_subset_box :
    tetrahedron ⊆ Icc ((-1, -1, -1) : Triple) (1, 1, 1) := by
  rintro ⟨x, y, z⟩ h
  obtain ⟨h0, h1, h2, h3⟩ := (physical_iff x y z).1 h
  exact ⟨⟨by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith⟩⟩

private def cornerSigns (j : Fin 4) : Bool × Bool × Bool :=
  ![(false, true, false), (true, false, false), (false, false, true), (true, true, true)] j

private theorem reflect_cornerSigns (j : Fin 4) (x y z : ℝ) :
    reflectTriple (cornerSigns j) (x, y, z) =
      ((sign j).1 * x, (sign j).2.1 * y, (sign j).2.2 * z) := by
  fin_cases j <;> norm_num [reflectTriple, cornerSigns, flipCoord, sign]

private theorem corner_section_iff (j : Fin 4) (s : ℝ) (q : ℝ × ℝ) :
    reflectTriple (cornerSigns j) (sumChart (s, q)) ∈ bellCorner j ↔
      s ∈ Ioc 1 3 ∧ q ∈ slice ((s - 1) / 2) := by
  let p := reflectTriple (cornerSigns j) (sumChart (s, q))
  let z := s - q.1 - q.2
  have hp : p = ((sign j).1 * q.1, (sign j).2.1 * q.2, (sign j).2.2 * z) :=
    reflect_cornerSigns j q.1 q.2 z
  have hsum : q.1 + q.2 + z = s := by dsimp [z]; ring
  change p ∈ bellCorner j ↔ _
  constructor
  · rintro ⟨hphys, hj⟩
    have hw : bellWeight p j = Finset.univ.sup' Finset.univ_nonempty (bellWeight p) := by
      refine le_antisymm (Finset.le_sup' _ (Finset.mem_univ j)) (Finset.sup'_le _ _ ?_)
      intro i _
      by_cases hij : i = j
      · simp [hij]
      · linarith [bellWeight_pair_le_one hphys hij]
    let c := 2 * bellWeight p j - 1
    have hc : 0 < c := by dsimp [c]; linarith
    have he : concurrence (bellWeight p) = c := by
      rw [concurrence, ← hw, max_eq_right hc.le]
    have hsign := (signed_slice_iff j (x := q.1) (y := q.2) (z := z) hc).1
    have hb : c ≤ q.1 ∧ c ≤ q.2 ∧ c ≤ z ∧ q.1 + q.2 + z = 1 + 2 * c := by
      apply hsign
      have hdata : p ∈ tetrahedron ∧ concurrence (bellWeight p) = c ∧
          bellWeight p j = Finset.univ.sup' Finset.univ_nonempty (bellWeight p) :=
        ⟨hphys, he, hw⟩
      simpa only [bellWeight, tetrahedron, mem_ofPred_eq, physical, hp] using hdata
    rcases hb with ⟨hx, hy, hz, hs⟩
    have hc' : (s - 1) / 2 = c := by linarith
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [hc']
    refine ⟨hx, hy, ?_⟩
    unfold third
    linarith
  · rintro ⟨hs, hq⟩
    let c := (s - 1) / 2
    have hc : 0 < c := by dsimp [c]; linarith [hs.1]
    have hthird : third c q = z := by dsimp [third, c, z]; ring
    obtain ⟨hx, hy, hz⟩ := hq
    rw [hthird] at hz
    have hsign := (signed_slice_iff j (x := q.1) (y := q.2) (z := z) hc).2
      ⟨hx, hy, hz, by dsimp [c]; linarith⟩
    have h' : p ∈ tetrahedron ∧ concurrence (bellWeight p) = c ∧
        bellWeight p j = Finset.univ.sup' Finset.univ_nonempty (bellWeight p) := by
      simpa only [hp, tetrahedron, mem_ofPred_eq, physical, bellWeight] using hsign
    refine ⟨h'.1, ?_⟩
    have he := h'.2.1
    rw [concurrence, ← h'.2.2] at he
    rcases max_choice (0 : ℝ) (2 * bellWeight p j - 1) with h | h <;> linarith

private theorem integral_bellCorner (j : Fin 4) :
    (∫ p in bellCorner j, squaredScore p ∂volume) = 34 / 135 := by
  let A := reflectTriple (cornerSigns j) ⁻¹' bellCorner j
  have hA : MeasurableSet A :=
    (preserving_reflectTriple _).measurable (measurable_bellCorner j)
  have hint : IntegrableOn squaredScore A volume := by
    have hf : Integrable squaredScore (volume.restrict (bellCorner j)) :=
      (integrableOn_box tetrahedron_subset_box).mono_set (fun _ hp => hp.1)
    have hm := preserving_reflectTriple (cornerSigns j)
    rw [← hm.map_eq, Measure.restrict_map hm.measurable (measurable_bellCorner j)] at hf
    have hscore : squaredScore ∘ reflectTriple (cornerSigns j) = squaredScore :=
      funext (score_reflectTriple (cornerSigns j))
    simpa only [IntegrableOn, A, hscore] using hf.comp_measurable hm.measurable
  rw [← integral_reflection (cornerSigns j) (measurable_bellCorner j)]
  change (∫ p in A, squaredScore p ∂volume) = _
  rw [integral_via_sumChart hA (I := Ioc 1 3) measurableSet_Ioc hint
    (fun s q h => ((corner_section_iff j s q).1 h).1)]
  rw [integral_Ioc_eq_integral_Ioo]
  let f := fun c : ℝ => (1 - c) ^ 2 / 2 * ((19 * c ^ 2 + 22 * c + 13) / 27)
  calc
    _ = ∫ s in Ioo (1 : ℝ) 3, f ((s - 1) / 2) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      dsimp only
      have hs' : s ∈ Ioc (1 : ℝ) 3 := ⟨hs.1, hs.2.le⟩
      rw [show (fun q => sumChart (s, q)) ⁻¹' A = slice ((s - 1) / 2) by
        ext q
        exact (corner_section_iff j s q).trans (and_iff_right hs')]
      have hthird (q : ℝ × ℝ) : sumChart (s, q) = (q.1, q.2, third ((s - 1) / 2) q) := by
        change (q.1, q.2, s - q.1 - q.2) = _
        apply congrArg (fun z => (q.1, q.2, z))
        unfold third
        ring
      simp_rw [hthird]
      exact raw_chart_moment (by linarith [hs.1]) (by linarith [hs.2])
    _ = 2 * (∫ c in (0 : ℝ)..1, f c) := by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 3)]
      have he := intervalIntegral.integral_comp_div_sub
        (a := (1 : ℝ)) (b := 3) (c := 2) f (by norm_num) (1 / 2)
      rw [show (1 : ℝ) / 2 - 1 / 2 = 0 by norm_num,
        show (3 : ℝ) / 2 - 1 / 2 = 1 by norm_num, smul_eq_mul] at he
      simpa only [sub_div, div_one] using he
    _ = _ := by
      let primitive := fun c : ℝ => (19 * c ^ 5 / 5 - 4 * c ^ 4 - 4 * c ^ 3 - 2 * c ^ 2 + 13 * c) / 54
      have hderiv (c : ℝ) : HasDerivAt primitive (f c) c := by
        have h₅ := ((hasDerivAt_pow 5 c).const_mul (19 : ℝ)).div_const 5
        have h₄ := (hasDerivAt_pow 4 c).const_mul (4 : ℝ)
        have h₃ := (hasDerivAt_pow 3 c).const_mul (4 : ℝ)
        have h₂ := (hasDerivAt_pow 2 c).const_mul (2 : ℝ)
        have h₁ := (hasDerivAt_id c).const_mul (13 : ℝ)
        dsimp only [primitive, f]
        convert ((((h₅.sub h₄).sub h₃).sub h₂).add h₁).div_const 54 using 1
        · rfl
        · norm_num
          ring
      have hcont : Continuous f := by dsimp [f]; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun c _ => hderiv c)
        (hcont.intervalIntegrable 0 1)]
      norm_num [primitive]

/-- The physical Bell - diagonal tetrahedron has squared half - score mean `47 / 90`
under uniform correlation volume. -/
theorem tetrahedron_score_second_moment :
    (∫ p in tetrahedron, scoreSq p.1 p.2.1 p.2.2 ∂volume) / volume.real tetrahedron =
      47 / 90 := by
  change (∫ p in tetrahedron, squaredScore p ∂volume) / volume.real tetrahedron = _
  have hint (j : Fin 4) : IntegrableOn squaredScore (bellCorner j) volume :=
    (integrableOn_box tetrahedron_subset_box).mono_set (fun _ hp => hp.1)
  rw [measureReal_def, volume_tetrahedron, ENNReal.toReal_ofReal (by norm_num),
    tetrahedron_partition, setIntegral_union octahedron_disjoint_corners
      (MeasurableSet.iUnion measurable_bellCorner) (integrableOn_box octahedron_subset_box)
      (integrableOn_finite_iUnion.mpr hint),
    integral_iUnion_fintype measurable_bellCorner bellCorner_disjoint hint,
    raw_octahedron_moment]
  simp_rw [integral_bellCorner]
  norm_num

end D5.S3.Quantum.Entanglement.BellDiagonalCHSH
