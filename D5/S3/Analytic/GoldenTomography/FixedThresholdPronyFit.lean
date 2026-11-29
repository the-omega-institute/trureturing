/-
  D5/S3/Analytic/GoldenTomography/FixedThresholdPronyFit.lean
  digest: A mass-preserving one-pole fit matches an exterior threshold sweep,
    and the signed difference equals a weighted squared-deviation transform.
-/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Analytic.GoldenTomography.FixedThresholdPronyFit

open scoped BigOperators

private lemma threshold_sub_sign {response threshold x z slope : ℝ}
    (hslope : 0 < slope) (h : response - threshold = (x - z) * slope) :
    (threshold ≤ response ↔ z ≤ x) := by
  constructor
  · intro hresponse
    by_contra hzx
    have hneg : (x - z) * slope < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr (lt_of_not_ge hzx)) hslope
    linarith
  · intro hzx
    have hnonneg : 0 ≤ (x - z) * slope := mul_nonneg (sub_nonneg.mpr hzx) hslope.le
    linarith

/-- Reweight the residue of pole `t i` by `1 / (x - t i)` to obtain `w i`.
For the weighted mean `c`, the original response and the mass-preserving
one-pole fit compare identically against the crossing threshold at any exterior
frequency. Their numerical difference has a squared-deviation factor. -/
theorem fixed_threshold_prony_fit {ι : Type*} [Fintype ι] [Nonempty ι]
    (t w : ι → ℝ) (x z c : ℝ)
    (hw : ∀ i, 0 < w i) (hz : ∀ i, t i < z)
    (hcz : c < z) (hmean : ∑ i, w i * (t i - c) = 0) :
    let threshold := ∑ i, w i
    let response := ∑ i, w i * (x - t i) / (z - t i)
    let fit := (∑ i, w i * (x - t i)) / (z - c)
    (threshold ≤ response ↔ z ≤ x) ∧
      (threshold ≤ fit ↔ z ≤ x) ∧
      response - fit =
        (x - z) / (z - c) ^ 2 * ∑ i, w i * (t i - c) ^ 2 / (z - t i) := by
  classical
  dsimp only
  have hcz' : 0 < z - c := sub_pos.mpr hcz
  have hden (i : ι) : z - t i ≠ 0 := ne_of_gt (sub_pos.mpr (hz i))
  have hmass :
      (∑ i, w i * (x - t i)) = (∑ i, w i) * (x - c) := by
    calc
      (∑ i, w i * (x - t i)) =
          ∑ i, (w i * (x - c) - w i * (t i - c)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (∑ i, w i) * (x - c) := by
        rw [Finset.sum_sub_distrib, hmean, sub_zero, Finset.sum_mul]
  have hthreshold : 0 < ∑ i, w i :=
    Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have hresponse :
      (∑ i, w i * (x - t i) / (z - t i)) - (∑ i, w i) =
        (x - z) * ∑ i, w i / (z - t i) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hden i]
    <;> ring
  have hfit :
      (∑ i, w i * (x - t i)) / (z - c) - (∑ i, w i) =
        (x - z) * ((∑ i, w i) / (z - c)) := by
    rw [hmass]
    field_simp [ne_of_gt hcz']
    <;> ring
  have hreciprocal :
      (∑ i, w i / (z - t i)) - (∑ i, w i) / (z - c) =
        (1 / (z - c) ^ 2) * ∑ i, w i * (t i - c) ^ 2 / (z - t i) := by
    have hpoint (i : ι) :
        w i / (z - t i) - w i / (z - c) =
          (1 / (z - c) ^ 2) * (w i * (t i - c) + w i * (t i - c) ^ 2 / (z - t i)) := by
      field_simp [hden i, ne_of_gt hcz']
      <;> ring
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    calc
      (∑ i, (w i / (z - t i) - w i / (z - c))) =
          ∑ i, (1 / (z - c) ^ 2) *
            (w i * (t i - c) + w i * (t i - c) ^ 2 / (z - t i)) := by
        exact Finset.sum_congr rfl (fun i _ => hpoint i)
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, hmean, zero_add]
  refine ⟨threshold_sub_sign
      (Finset.sum_pos (fun i _ => div_pos (hw i) (sub_pos.mpr (hz i)))
        Finset.univ_nonempty) hresponse,
    threshold_sub_sign (div_pos hthreshold hcz') hfit, ?_⟩
  calc
    _ = ((∑ i, w i * (x - t i) / (z - t i)) - (∑ i, w i)) -
        ((∑ i, w i * (x - t i)) / (z - c) - (∑ i, w i)) := by ring
    _ = (x - z) * ((∑ i, w i / (z - t i)) - (∑ i, w i) / (z - c)) := by
      rw [hresponse, hfit, mul_sub]
    _ = _ := by rw [hreciprocal, ← mul_assoc, mul_one_div]

#print axioms fixed_threshold_prony_fit

end D5.S3.Analytic.GoldenTomography.FixedThresholdPronyFit
