/- GID: D5/S3/Geometry/ProbabilityTransport/BoundedDensityDifference
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/BoundedDensityDifference
   mirror-E: none(waiver:noncomputational-measure-construction)
   anchors: []
   utility: none
   digest: Which signed profiles are differences of two bounded probability densities. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Differences of probability densities in a common interval -/

public section

open MeasureTheory Filter

namespace CostTransport

/-- A signed density is the difference of two normalized densities in a
common interval if its positive part fits both normalization budgets. -/
theorem exists_bounded_density_difference_iff {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (h : X → ℝ)
    (hm : Measurable h) {lo upp : ℝ} :
    (∃ p q : X → ℝ, Measurable p ∧ Measurable q ∧
      (∫ x, p x ∂P) = 1 ∧ (∫ x, q x ∂P) = 1 ∧
      (∀ᵐ x ∂P, (lo ≤ p x ∧ p x ≤ upp) ∧ (lo ≤ q x ∧ q x ≤ upp)) ∧
      (∀ᵐ x ∂P, p x - q x = h x)) ↔
    (∫ x, h x ∂P) = 0 ∧ (∀ᵐ x ∂P, |h x| ≤ upp - lo) ∧
      (∫ x, max (h x) 0 ∂P) ≤ min (1 - lo) (upp - 1) := by
  constructor
  · rintro ⟨p, q, hmp, hmq, hp1, hq1, hbounds, hdiff⟩
    have within_bound {f : X → ℝ} (hf : Measurable f)
        (hb : ∀ᵐ x ∂P, lo ≤ f x ∧ f x ≤ upp) : Integrable f P := by
      apply (integrable_const (max |lo| |upp|)).mono' hf.aestronglyMeasurable
      filter_upwards [hb] with x hx
      rw [Real.norm_eq_abs, abs_le]
      have hlo' : -max |lo| |upp| ≤ lo := by
        linarith [neg_abs_le lo, le_max_left |lo| |upp|]
      have hupp' : upp ≤ max |lo| |upp| := (le_abs_self _).trans (le_max_right _ _)
      exact ⟨hlo'.trans hx.1, hx.2.trans hupp'⟩
    have hp := within_bound hmp (hbounds.mono (fun _ hx => hx.1))
    have hq := within_bound hmq (hbounds.mono (fun _ hx => hx.2))
    have hi : Integrable h P := (hp.sub hq).congr hdiff
    have hpos : Integrable (fun x => max (h x) 0) P :=
      hi.sup (integrable_const 0)
    refine ⟨?_, ?_, le_min ?_ ?_⟩
    · have he : h =ᵐ[P] (fun x => p x - q x) :=
        hdiff.mono (fun _ hx => hx.symm)
      rw [integral_congr_ae he, integral_sub hp hq, hp1, hq1, sub_self]
    · filter_upwards [hbounds, hdiff] with x hx he
      rcases hx with ⟨⟨hlp, hpu⟩, ⟨hlq, hqu⟩⟩
      rw [← he, abs_le]
      constructor <;> linarith
    · calc
        (∫ x, max (h x) 0 ∂P) ≤ ∫ x, p x - lo ∂P := by
          apply integral_mono_ae hpos (hp.sub (integrable_const lo))
          filter_upwards [hbounds, hdiff] with x hx he
          rw [← he]
          exact max_le (sub_le_sub_left hx.2.1 _) (sub_nonneg.mpr hx.1.1)
        _ = 1 - lo := by simp [integral_sub hp (integrable_const lo), hp1]
    · calc
        (∫ x, max (h x) 0 ∂P) ≤ ∫ x, upp - q x ∂P := by
          apply integral_mono_ae hpos ((integrable_const upp).sub hq)
          filter_upwards [hbounds, hdiff] with x hx he
          rw [← he]
          exact max_le (sub_le_sub_right hx.1.2 _) (sub_nonneg.mpr hx.2.2)
        _ = upp - 1 := by simp [integral_sub (integrable_const upp) hq, hq1]
  · rintro ⟨hmean, hcap, hmass⟩
    have hi : Integrable h P := (integrable_const (upp - lo)).mono'
      hm.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hcap)
    have hpos : Integrable (fun x => max (h x) 0) P :=
      hi.sup (integrable_const 0)
    let m := ∫ x, max (h x) 0 ∂P
    let room := upp - lo - 2 * m
    let needed := 1 - lo - m
    have hneeded : 0 ≤ needed := sub_nonneg.mpr (hmass.trans (min_le_left _ _))
    have hfit : needed ≤ room := by
      dsimp [needed, room]
      linarith [hmass.trans (min_le_right (1 - lo) (upp - 1))]
    obtain ⟨weight, hweight0, hweight1, hweight⟩ :
        ∃ weight : ℝ, 0 ≤ weight ∧ weight ≤ 1 ∧ weight * room = needed := by
      by_cases hroom : room = 0
      · have : needed = 0 := by linarith
        exact ⟨0, le_rfl, zero_le_one, by simp [this]⟩
      · have hr : 0 < room := lt_of_le_of_ne (hneeded.trans hfit) (Ne.symm hroom)
        exact ⟨needed / room, div_nonneg hneeded hr.le, (div_le_one hr).mpr hfit,
          div_mul_cancel₀ _ hroom⟩
    let common (x : X) := lo + weight * (upp - lo - |h x|)
    let p (x : X) := common x + max (h x) 0
    let q (x : X) := p x - h x
    have hd : Integrable (fun x => upp - lo - |h x|) P :=
      (integrable_const _).sub hi.abs
    have hc : Integrable common P := (integrable_const lo).add (hd.const_mul weight)
    have hp : Integrable p P := hc.add hpos
    have hq : Integrable q P := hp.sub hi
    have hgap : (∫ x, upp - lo - |h x| ∂P) = room := by
      rw [integral_sub (integrable_const _) hi.abs,
        integral_abs_eq_two_mul_integral_posPart_sub_integral hi, hmean]
      simp [room, m, PosPart.posPart]
    have hp1 : (∫ x, p x ∂P) = 1 := by
      unfold p common
      rw [integral_add hc hpos, integral_add (integrable_const lo) (hd.const_mul weight),
        integral_const_mul, hgap, hweight]
      simp [needed, m]
      ring
    have hq1 : (∫ x, q x ∂P) = 1 := by
      unfold q
      rw [integral_sub hp hi, hp1, hmean, sub_zero]
    refine ⟨p, q, by dsimp [p, common]; fun_prop, by dsimp [q, p, common]; fun_prop,
      hp1, hq1, ?_, ?_⟩
    · filter_upwards [hcap] with x hx
      have hwidth : 0 ≤ upp - lo - |h x| := sub_nonneg.mpr hx
      have hlow : lo ≤ common x := le_add_of_nonneg_right (mul_nonneg hweight0 hwidth)
      have hhigh : common x ≤ upp - |h x| := by
        have := mul_le_of_le_one_left hwidth hweight1
        dsimp [common]
        linarith
      dsimp [p, q]
      rcases le_total 0 (h x) with hs | hs
      · rw [max_eq_left hs]
        rw [abs_of_nonneg hs] at hhigh
        constructor <;> constructor <;> linarith
      · rw [max_eq_right hs]
        rw [abs_of_nonpos hs] at hhigh
        constructor <;> constructor <;> linarith
    · exact Eventually.of_forall (fun x => by dsimp [q]; ring)

end CostTransport
