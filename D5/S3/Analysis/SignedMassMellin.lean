/- GID: D5/S3/Analysis/SignedMassMellin
   generality: G
   mirror-B: D5/B/S3/Analysis/SignedMassMellin
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.MeasureTheory.Integral.IntegralEqImproper]
   utility: none
   digest: A half-line Mellin integral detects the sign of a finite signed mass moment. -/

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Mellin scaling and positivity for a finite signed sum of mass dilations. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set
open scoped BigOperators

namespace D5.S3.Analysis.SignedMassMellin

/-- The positive-half-line Mellin integrand of the profile at threshold (x). -/
noncomputable def weightedProfile (r : ℝ → ℝ) (p x s : ℝ) : ℝ :=
  s ^ (p - 1) * r (x / s)

/-- The Mellin normalization at unit threshold. -/
noncomputable def normalization (r : ℝ → ℝ) (p : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), weightedProfile r p 1 s

private theorem scaled_profile (r : ℝ → ℝ) (p x : ℝ) (hx : 0 < x) :
    EqOn (fun s => weightedProfile r p x (x * s))
      (fun s => x ^ (p - 1) * weightedProfile r p 1 s) (Ioi (0 : ℝ)) := by
  intro s hs
  have hs' : 0 < s := hs
  simp only [weightedProfile]
  rw [Real.mul_rpow hx.le hs'.le, show x / (x * s) = 1 / s by field_simp]
  ring

private theorem integrable_scaled (r : ℝ → ℝ) (p x : ℝ)
    (hx : 0 ≤ x) (hzero : r 0 = 0)
    (hint : IntegrableOn (weightedProfile r p 1) (Ioi (0 : ℝ))) :
    IntegrableOn (weightedProfile r p x) (Ioi (0 : ℝ)) := by
  rcases hx.eq_or_lt with rfl | hx
  · have hz : weightedProfile r p 0 = 0 := by ext; simp [weightedProfile, hzero]
    rw [hz]
    exact integrable_zero ℝ ℝ _
  · have hscaled : IntegrableOn (fun s => weightedProfile r p x (x * s)) (Ioi 0) := by
      rw [integrableOn_congr_fun (scaled_profile r p x hx) measurableSet_Ioi]
      exact hint.const_mul _
    simpa only [mul_zero] using
      (integrableOn_Ioi_comp_mul_left_iff (weightedProfile r p x) 0 hx).mp hscaled

private theorem integral_scaled (r : ℝ → ℝ) (p x : ℝ)
    (hp : 0 < p) (hx : 0 ≤ x) (hzero : r 0 = 0) :
    (∫ s in Ioi (0 : ℝ), weightedProfile r p x s) = x ^ p * normalization r p := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [weightedProfile, hzero, Real.zero_rpow hp.ne']
  · have hm := integral_comp_mul_left_Ioi' (weightedProfile r p x) 0 hx
    rw [mul_zero] at hm
    have hpow : x * x ^ (p - 1) = x ^ p := by
      calc
        x * x ^ (p - 1) = x ^ (1 : ℝ) * x ^ (p - 1) := by rw [Real.rpow_one]
        _ = x ^ p := by rw [← Real.rpow_add hx, show 1 + (p - 1) = p by ring]
    rw [← hm, setIntegral_congr_fun measurableSet_Ioi (scaled_profile r p x hx),
      integral_const_mul, smul_eq_mul, ← mul_assoc, hpow, normalization]

/-- The weighted integral of a finite signed dilation profile is the unit normalization times its
signed power moment. A positive normalization and a nonnegative, nonzero continuous profile
give a strictly positive power moment. -/
theorem signed_mass_mellin {ι : Type*} (I : Finset ι) (r : ℝ → ℝ) (p : ℝ)
    (x c : ι → ℝ) (hp : 0 < p) (hx : ∀ i ∈ I, 0 ≤ x i) (hzero : r 0 = 0)
    (hint : IntegrableOn (weightedProfile r p 1) (Ioi (0 : ℝ))) :
    let w := fun s => ∑ i ∈ I, c i * r (x i / s)
    let F := fun s : ℝ => s ^ (p - 1) * w s
    IntegrableOn F (Ioi (0 : ℝ)) ∧
      (∫ s in Ioi (0 : ℝ), F s) = normalization r p * (∑ i ∈ I, c i * x i ^ p) ∧
      (ContinuousOn w (Ioi (0 : ℝ)) → (∀ s > 0, 0 ≤ w s) →
        (∃ s > 0, 0 < w s) → 0 < normalization r p → 0 < ∑ i ∈ I, c i * x i ^ p) := by
  dsimp only
  let w : ℝ → ℝ := fun s => ∑ i ∈ I, c i * r (x i / s)
  let F : ℝ → ℝ := fun s => s ^ (p - 1) * w s
  let G : ι → ℝ → ℝ := fun i s => c i * weightedProfile r p (x i) s
  have hG (i : ι) (hi : i ∈ I) : IntegrableOn (G i) (Ioi (0 : ℝ)) :=
    (integrable_scaled r p (x i) (hx i hi) hzero hint).const_mul _
  have hFG : F = fun s => ∑ i ∈ I, G i s := by
    funext s
    simp only [F, w, G, weightedProfile, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hIF : IntegrableOn F (Ioi (0 : ℝ)) := by
    rw [hFG]
    exact integrable_finsetSum I hG
  have heq : (∫ s in Ioi (0 : ℝ), F s) =
      normalization r p * (∑ i ∈ I, c i * x i ^ p) := by
    rw [hFG, integral_finsetSum I hG, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [G, integral_const_mul, integral_scaled r p (x i) hp (hx i hi) hzero]
    ring
  refine ⟨hIF, heq, ?_⟩
  intro hc hn hpos hC
  obtain ⟨s, hs, hws⟩ := hpos
  have hFs : 0 < F s := mul_pos (Real.rpow_pos_of_pos hs _) hws
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] F :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => mul_nonneg
      (Real.rpow_nonneg (show 0 < t from ht).le _) (hn t ht)
  have hFc : ContinuousOn F (Ioi (0 : ℝ)) := by
    refine ContinuousOn.mul (fun t ht => ?_) hc
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (show 0 < t from ht).ne')).continuousWithinAt
  let U := Ioi (0 : ℝ) ∩ F ⁻¹' Ioi (0 : ℝ)
  have hU : IsOpen U := hFc.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
  have hUs : s ∈ U := ⟨hs, hFs⟩
  have hUsubset : U ⊆ Function.support F ∩ Ioi (0 : ℝ) :=
    fun _ ht => ⟨(show 0 < F _ from ht.2).ne', ht.1⟩
  have hposInt := (setIntegral_pos_iff_support_of_nonneg_ae hnonneg hIF).2
    ((hU.measure_pos volume ⟨s, hUs⟩).trans_le (measure_mono hUsubset))
  rw [heq] at hposInt
  exact pos_of_mul_pos_right hposInt hC.le

end D5.S3.Analysis.SignedMassMellin
