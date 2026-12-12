/- GID: D5/S3/Quantum/Analysis/Hankel/CarlemanSpectrumVariation
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/Hankel/CarlemanSpectrumVariation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Total variation of the squared Carleman multiplier across all real frequencies. -/

import D5.S3.Quantum.Analysis.Hankel.CarlemanFourier
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! Monotonicity and total variation of the squared Carleman multiplier. -/

open Real Set
open scoped ENNReal

namespace D5.S3.Quantum.Analysis.Hankel

set_option autoImplicit false

private theorem spectrum_even (x : ℝ) : carlemanSpectrum (-x) = carlemanSpectrum x := by
  simp only [carlemanSpectrum, mul_neg, cosh_neg]

private theorem carlemanSpectrum_antitone : AntitoneOn carlemanSpectrum (Ici 0) := by
  intro x hx y hy hxy
  have hpos (t : ℝ) (ht : t ∈ Ici 0) : 0 ≤ π*t := mul_nonneg pi_pos.le ht
  have hcosh : cosh (π*x) ≤ cosh (π*y) := by
    rw [cosh_le_cosh, abs_of_nonneg (hpos x hx), abs_of_nonneg (hpos y hy)]
    exact mul_le_mul_of_nonneg_left hxy pi_pos.le
  unfold carlemanSpectrum
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cosh_pos _).le hcosh 2) (by norm_num)

private theorem carlemanSpectrum_monotone : MonotoneOn carlemanSpectrum (Iic 0) := by
  intro x hx y hy hxy
  rw [← spectrum_even x, ← spectrum_even y]
  exact carlemanSpectrum_antitone (mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp hy)))
    (mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp hx))) (neg_le_neg hxy)

private theorem spectrum_pos (x : ℝ) : 0 < carlemanSpectrum x := by
  unfold carlemanSpectrum
  positivity

private theorem spectrum_le_quarter (x : ℝ) : carlemanSpectrum x ≤ 1/4 := by
  have hzero : carlemanSpectrum 0 = 1/4 := by norm_num [carlemanSpectrum]
  rw [← hzero]
  rcases le_total x 0 with hx | hx
  · exact carlemanSpectrum_monotone (mem_Iic.mpr hx) (mem_Iic.mpr le_rfl) hx
  · exact carlemanSpectrum_antitone (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx

private theorem variation_le_of_monotone_range {f : ℝ → ℝ} {s : Set ℝ}
    (hm : MonotoneOn f s) {lo hi : ℝ} (hlo : ∀ x ∈ s, lo ≤ f x)
    (hhi : ∀ x ∈ s, f x ≤ hi) : eVariationOn f s ≤ ENNReal.ofReal (hi-lo) := by
  rw [eVariationOn.eq_biSup_inter_Icc]
  simp only [mem_ofPred_eq, iSup_le_iff, and_imp, Prod.forall]
  intro a b as bs hab
  rw [hm.eVariationOn_eq as bs]
  exact ENNReal.ofReal_mono (sub_le_sub (hhi b bs) (hlo a as))

private theorem variation_neg (f : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x => -f x) s = eVariationOn f s := by
  simp [eVariationOn, edist_dist, Real.dist_eq, abs_sub_comm]

private theorem spectrum_variation_univ_le :
    eVariationOn carlemanSpectrum univ ≤ ENNReal.ofReal (1/2) := by
  have hL : eVariationOn carlemanSpectrum (Iic 0) ≤ ENNReal.ofReal (1/4) := by
    simpa only [sub_zero] using variation_le_of_monotone_range carlemanSpectrum_monotone
      (lo := 0) (hi := 1/4) (fun x _ => (spectrum_pos x).le) (fun x _ => spectrum_le_quarter x)
  have hR : eVariationOn carlemanSpectrum (Ici 0) ≤ ENNReal.ofReal (1/4) := by
    rw [← variation_neg]
    have hm : MonotoneOn (fun x => -carlemanSpectrum x) (Ici 0) :=
      fun x hx y hy hxy => neg_le_neg (carlemanSpectrum_antitone hx hy hxy)
    have h := variation_le_of_monotone_range hm (lo := -(1/4)) (hi := 0)
      (fun x _ => neg_le_neg (spectrum_le_quarter x))
      (fun x _ => neg_nonpos.mpr (spectrum_pos x).le)
    simpa only [sub_neg_eq_add, zero_add] using h
  have hjoin := eVariationOn.union carlemanSpectrum
    (s := Iic 0) (t := Ici 0) (x := 0)
    ⟨mem_Iic.mpr le_rfl, fun _ h => mem_Iic.mp h⟩ ⟨mem_Ici.mpr le_rfl, fun _ h => mem_Ici.mp h⟩
  rw [Iic_union_Ici_of_le (le_refl _)] at hjoin
  rw [hjoin]
  refine (add_le_add hL hR).trans_eq ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- The squared Carleman multiplier has variation at most one half on any set
of real frequencies, including the whole frequency axis. -/
theorem carlemanSpectrum_variation_le (s : Set ℝ) :
    eVariationOn carlemanSpectrum s ≤ ENNReal.ofReal (1/2) :=
  (eVariationOn.mono carlemanSpectrum (subset_univ s)).trans spectrum_variation_univ_le

end D5.S3.Quantum.Analysis.Hankel
