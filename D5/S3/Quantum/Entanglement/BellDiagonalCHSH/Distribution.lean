/- GID: D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Distribution
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/BellDiagonalCHSH/Distribution
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Conditional distribution of the Bell-diagonal spin spectral score. -/

import D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Slice

/-! Conditional area of the spectral CHSH sublevel sets on positive concurrence slices.
The identification of the spectral score with half of the optimized spin CHSH value
uses the Horodecki criterion (Physics Letters A 200, 340–344, DOI 10.1016/0375-9601(95)00214-N).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Entanglement.BellDiagonalCHSH

open Set MeasureTheory
open scoped ENNReal

/-- Normalized projected area in the ordered sector. -/
noncomputable def sectorCDF (c r : ℝ) : ℝ :=
  volume.real (orderedSublevel c r) / volume.real (ordered c)

private theorem volume_ordered_real {c : ℝ} (hc : c < 1) :
    volume.real (ordered c) = (1-c)^2 / 12 := by
  rw [measureReal_def, volume_ordered hc, ENNReal.toReal_ofReal (by positivity)]

theorem sectorCDF_of_le_lower {c r : ℝ} (hc : 0 < c) (hr : r ≤ lower c) :
    sectorCDF c r = 0 := by
  by_cases hn : 0 ≤ r
  · have hsubset : triangle (lower c) (right c) 3 ∩ disk r ⊆ {(lower c, (0 : ℝ))} := by
      rintro ⟨u,v⟩ ⟨⟨⟨hu,_⟩,hv,hv'⟩,hd⟩
      change u ^ 2 + v ^ 2 ≤ r ^ 2 at hd
      have hl := lower_nonneg hc.le
      have hs : r ^ 2 ≤ u ^ 2 := (sq_le_sq₀ hn (hl.trans hu)).2 (hr.trans hu)
      have he : v = 0 := by nlinarith
      have hru := (sq_le_sq₀ (hl.trans hu) hn).mp (by nlinarith [sq_nonneg v])
      exact Set.mem_singleton_iff.mpr (Prod.ext (le_antisymm (hru.trans hr) hu) he)
    have hz : volume (orderedSublevel c r) = 0 := by
      rw [← volume_rotate, image_orderedSublevel hc.le hn]
      exact measure_mono_null hsubset (measure_singleton _)
    simp [sectorCDF, measureReal_def, hz]
  · have he : orderedSublevel c r = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hn ((Real.sqrt_nonneg _).trans hp.2)
    simp [sectorCDF, he]

theorem sectorCDF_of_upper_le {c r : ℝ} (hc : 0 < c) (hc' : c < 1) (hr : upper c ≤ r) :
    sectorCDF c r = 1 := by
  have hn : 0 ≤ r := (Real.sqrt_nonneg _).trans hr
  have hsub : triangle (lower c) (right c) 3 ⊆ disk r := by
    rintro ⟨u,v⟩ ⟨⟨hu,hub⟩,hv,hv'⟩
    change u ^ 2 + v ^ 2 ≤ r ^ 2
    have hu0 := (lower_nonneg hc.le).trans hu
    have hx := (sq_le_sq₀ hu0 (hu0.trans hub)).2 hub
    have hy := (sq_le_sq₀ hv (by linarith)).2
      (show v ≤ 3 * (right c - lower c) by linarith)
    have hr2 := (sq_le_sq₀ (Real.sqrt_nonneg _) hn).2 hr
    change (Real.sqrt (1+c^2))^2 ≤ r^2 at hr2
    rw [Real.sq_sqrt (by positivity)] at hr2
    linarith [right_radial c]
  have he : volume (orderedSublevel c r) = volume (ordered c) := by
    rw [← volume_rotate (orderedSublevel c r), ← volume_rotate (ordered c),
      image_orderedSublevel hc.le hn, image_ordered, inter_eq_left.mpr hsub]
  rw [sectorCDF, measureReal_def, he, ← measureReal_def, volume_ordered_real hc',
    div_self (by positivity)]

/-- The middle branch of the exact conditional area law. -/
theorem sectorCDF_between {c r : ℝ} (hc : 0 < c) (hc' : c < 1)
    (hl : lower c < r) (hu : r < upper c) :
    sectorCDF c r =
      12 * (3/2 * (((9*lower c + Real.sqrt (10*r^2-9*(lower c)^2))/10) - lower c)^2 +
        arcPrimitive r (min (right c) r) -
        arcPrimitive r ((9*lower c + Real.sqrt (10*r^2-9*(lower c)^2))/10)) / (1-c)^2 := by
  have ha := lower_nonneg hc.le
  have hab : lower c < right c := sub_pos.mp (by rw [right_sub_lower]; positivity)
  have hr : 0 ≤ r := ha.trans hl.le
  have hrad : r ^ 2 < right c ^ 2 + (3 * (right c - lower c)) ^ 2 := by
    have hh := (sq_lt_sq₀ hr (Real.sqrt_nonneg _)).2 hu
    change r^2 < (Real.sqrt (1+c^2))^2 at hh
    rwa [Real.sq_sqrt (by positivity), ← right_radial] at hh
  have hm : volume.real (orderedSublevel c r) =
      volume.real (triangle (lower c) (right c) 3 ∩ disk r) := by
    rw [measureReal_def, ← volume_rotate, image_orderedSublevel hc.le hr]
    rfl
  rw [sectorCDF, hm, volume_triangle_inter_disk ha (by norm_num : (0 : ℝ) < 3) hl hab hrad,
    volume_ordered_real hc']
  norm_num [crossing]
  field_simp


/-- Spectral score on the complete concurrence plane chart. -/
noncomputable def score (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (scoreSq p.1 (-p.2) (third c p))

theorem continuous_score (c : ℝ) : Continuous (score c) := by
  unfold score scoreSq third
  fun_prop

/-- Normalized projected area of spectral sublevel sets on the complete corner. -/
noncomputable def cdf (c r : ℝ) : ℝ :=
  volume.real (slice c ∩ {p | score c p ≤ r}) / volume.real (slice c)

theorem volume_slice {c : ℝ} (hc : c < 1) :
    volume (slice c) = ENNReal.ofReal ((1-c)^2 / 2) := by
  have h := volume_slice_inter c (S := univ) MeasurableSet.univ (by simp)
  simp only [inter_univ] at h
  rw [h, volume_ordered hc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

theorem cdf_eq_sectorCDF {c : ℝ} (hc : c < 1) (r : ℝ) : cdf c r = sectorCDF c r := by
  have h := volume_slice_inter c (S := {p | score c p ≤ r})
    (measurableSet_le (continuous_score c).measurable measurable_const) (by
      intro j p
      change score c (permute c j p) ≤ r ↔ score c p ≤ r
      unfold score
      rw [permute_score])
  change volume (slice c ∩ {p | score c p ≤ r}) = 6 * volume (orderedSublevel c r) at h
  have hd : volume (slice c) = 6 * volume (ordered c) := by
    simpa using volume_slice_inter c (S := univ) MeasurableSet.univ (by simp)
  rw [cdf, sectorCDF, measureReal_def, measureReal_def, measureReal_def, measureReal_def,
    h, hd, ENNReal.toReal_mul, ENNReal.toReal_mul, volume_ordered hc,
    ENNReal.toReal_ofReal (by positivity)]
  norm_num
  field_simp

/-- The full CDF for normalized area on a positive nondegenerate concurrence slice. -/
theorem cdf_exact {c : ℝ} (hc : 0 < c) (hc' : c < 1) (r : ℝ) :
    cdf c r =
      if r ≤ lower c then 0 else if upper c ≤ r then 1 else
        let k := (9*lower c + Real.sqrt (10*r^2-9*(lower c)^2))/10
        let m := min (right c) r
        12 * (3/2 * (k - lower c)^2 + arcPrimitive r m - arcPrimitive r k) / (1-c)^2 := by
  rw [cdf_eq_sectorCDF hc']
  split_ifs with hl hu
  · exact sectorCDF_of_le_lower hc hl
  · exact sectorCDF_of_upper_le hc hc' hu
  · exact sectorCDF_between hc hc' (lt_of_not_ge hl) (lt_of_not_ge hu)

end D5.S3.Quantum.Entanglement.BellDiagonalCHSH
