/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceShareConcavity
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceShareConcavity
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Order.Filter.Extr]
   utility: none
   digest: The attained anchor-share cost is strictly concave except at the saturation tie. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSaturation
import Mathlib.Order.Filter.Extr

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShareConcavity

open Set
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceCrossover
  (allocationCost discount endpoint endpoint_sub)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSaturation
  (anchorShareSaturationTolerance allocation_attains_at_outer_endpoint
    weighted_anchor_share_saturation)

private theorem chord_share_mem {p₁ p₂ a : ℝ} (hp₁ : p₁ ∈ Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Icc (0 : ℝ) 1) (ha : a ∈ Ioo (0 : ℝ) 1) :
    (1 - a) * p₁ + a * p₂ ∈ Icc (0 : ℝ) 1 := by
  have ha₁ : 0 ≤ 1 - a := sub_nonneg.mpr ha.2.le
  exact ⟨add_nonneg (mul_nonneg ha₁ hp₁.1) (mul_nonneg ha.1.le hp₂.1),
    calc
      (1 - a) * p₁ + a * p₂ ≤ (1 - a) * 1 + a * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hp₁.2 ha₁)
          (mul_le_mul_of_nonneg_left hp₂.2 ha.1.le)
      _ = 1 := by ring⟩

private theorem endpoint_chord {γ η t p₁ p₂ a : ℝ} {z : ℝ × ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hp₁ : p₁ ∈ Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Icc (0 : ℝ) 1) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hz : z ∈ legalRatios) (hy : z.2 = 1) :
    allocationCost γ η t ((1 - a) * p₁ + a * p₂) z =
      (1 - a) * allocationCost γ η t p₁ z + a * allocationCost γ η t p₂ z := by
  let q := γ * η ^ 3
  let p := (1 - a) * p₁ + a * p₂
  have hx : z.1 ∈ Ioo (0 : ℝ) 1 := ⟨hz.1, hz.2.1.trans_eq hy⟩
  have hq : 0 ≤ q := mul_nonneg hγ.le (pow_nonneg hη.le 3)
  have hp : p ∈ Icc (0 : ℝ) 1 := chord_share_mem hp₁ hp₂ ha
  have h₁ : endpoint γ q t p₁ z.1 =
      endpoint γ q t p z.1 + q * (p - p₁) * discount t z.1 := by
    linarith only [endpoint_sub ht hp₁ hp hq hγ.le hx]
  have h₂ : endpoint γ q t p₂ z.1 =
      endpoint γ q t p z.1 + q * (p - p₂) * discount t z.1 := by
    linarith only [endpoint_sub ht hp₂ hp hq hγ.le hx]
  unfold allocationCost
  rw [hy]
  change endpoint γ q t p z.1 =
    (1 - a) * endpoint γ q t p₁ z.1 + a * endpoint γ q t p₂ z.1
  rw [h₁, h₂]
  dsimp only [p]
  ring

/-- Every strict chord lies below the attained value except at the saturation tie. -/
theorem weighted_anchor_share_chord :
    ∀ η ∈ Ioc (0 : ℝ) 1, ∃ T ∈ Ioc (0 : ℝ) 1,
      (T < 1 ↔ η < anchorShareSaturationTolerance) ∧
      ∀ {γ t p₁ p₂ a : ℝ}, 0 < γ → t ∈ Ioc (0 : ℝ) 1 →
        p₁ ∈ Icc (0 : ℝ) 1 → p₂ ∈ Icc (0 : ℝ) 1 → p₁ < p₂ → a ∈ Ioo (0 : ℝ) 1 →
        let p := (1 - a) * p₁ + a * p₂
        let readCost := fun input : ℝ × (ℝ × ℝ) =>
          allocationCost γ η t input.1 input.2
        let cost := fun r z => readCost (r, z)
        ∀ {z₁ z₂ z : ℝ × ℝ}, z₁ ∈ legalRatios → z₂ ∈ legalRatios → z ∈ legalRatios →
          IsMinOn (cost p₁) legalRatios z₁ → IsMinOn (cost p₂) legalRatios z₂ →
          IsMinOn (cost p) legalRatios z →
          let chord := (1 - a) * cost p₁ z₁ + a * cost p₂ z₂
          chord ≤ cost p z ∧
            (chord = cost p z ↔ η ≤ anchorShareSaturationTolerance ∧ t = T) := by
  intro η hη
  obtain ⟨T, hT, hTlt, hphase⟩ := weighted_anchor_share_saturation.2 η hη
  refine ⟨T, hT, hTlt, ?_⟩
  intro γ t p₁ p₂ a hγ ht hp₁ hp₂ hlt ha p readCost cost z₁ z₂ z hz₁ hz₂ hz hm₁ hm₂ hm chord
  have hp : p ∈ Icc (0 : ℝ) 1 := chord_share_mem hp₁ hp₂ ha
  have hy := (allocation_attains_at_outer_endpoint hγ hη ht hp).2 z hz hm
  have hy₁ := (allocation_attains_at_outer_endpoint hγ hη ht hp₁).2 z₁ hz₁ hm₁
  have hy₂ := (allocation_attains_at_outer_endpoint hγ hη ht hp₂).2 z₂ hz₂ hm₂
  have hdefect : cost p z - chord =
      (1 - a) * (cost p₁ z - cost p₁ z₁) + a * (cost p₂ z - cost p₂ z₂) := by
    change allocationCost γ η t p z - chord = _
    rw [endpoint_chord hγ hη.1 ht hp₁ hp₂ ha hz hy]
    dsimp only [chord, cost, readCost]
    ring
  have hnonneg₁ : 0 ≤ cost p₁ z - cost p₁ z₁ := sub_nonneg.mpr (hm₁ hz)
  have hnonneg₂ : 0 ≤ cost p₂ z - cost p₂ z₂ := sub_nonneg.mpr (hm₂ hz)
  have ha₁ := sub_pos.mpr ha.2
  have hd₁ := mul_nonneg ha₁.le hnonneg₁
  have hd₂ := mul_nonneg ha.1.le hnonneg₂
  have hconcave : chord ≤ cost p z := by
    apply sub_nonneg.mp
    rw [hdefect]
    exact add_nonneg hd₁ hd₂
  refine ⟨hconcave, ?_⟩
  constructor
  · intro heq
    have hzero : (1 - a) * (cost p₁ z - cost p₁ z₁) +
        a * (cost p₂ z - cost p₂ z₂) = 0 := by
      rw [← hdefect, heq, sub_self]
    have hzero₁ : (1 - a) * (cost p₁ z - cost p₁ z₁) = 0 := by linarith
    have hzero₂ : a * (cost p₂ z - cost p₂ z₂) = 0 := by linarith
    have heq₁ := sub_eq_zero.mp ((mul_eq_zero.mp hzero₁).resolve_left ha₁.ne')
    have heq₂ := sub_eq_zero.mp ((mul_eq_zero.mp hzero₂).resolve_left ha.1.ne')
    have hmz₁ : IsMinOn (cost p₁) legalRatios z :=
      fun _ hw => heq₁.le.trans (hm₁ hw)
    have hmz₂ : IsMinOn (cost p₂) legalRatios z :=
      fun _ hw => heq₂.le.trans (hm₂ hw)
    exact ((hphase hγ ht).2 hp₁ hp₂ hlt hz hz hmz₁ hmz₂).2.2.1.mp rfl
  · intro hTie
    have hInner :=
      ((hphase hγ ht).2 hp₁ hp₂ hlt hz₁ hz₂ hm₁ hm₂).2.2.1.mpr hTie
    have hSame : z₂ = z₁ := Prod.ext hInner (hy₂.trans hy₁.symm)
    have hChord : cost p z₁ = chord := by
      change allocationCost γ η t p z₁ = _
      rw [endpoint_chord hγ hη.1 ht hp₁ hp₂ ha hz₁ hy₁]
      simp only [chord, cost, readCost, hSame]
    exact hconcave.antisymm ((hm hz₁).trans_eq hChord)

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShareConcavity
