/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/SevenMoments
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Near equality in dimension seven bounds the localized quartic and the band energy. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical

/-! # Near equality in the dimension-seven moments -/

namespace KLLChordalGap

open Finset
open scoped BigOperators

noncomputable def loc7 (t : ℝ) : ℝ := ((t ^ 2 - 1 / 9) / (8 / 9)) ^ 2

private theorem seven_parameters :
    kllS 7 = 1 / 3 ∧ kllC 7 = 27 / 32 ∧
      kllA 7 = 2 / 11 ∧ kllBound 7 = 5 / 2 := by
  norm_num [kllS, kllC, kllA, kllBound]

private theorem localized_identity (t : ℝ) :
    loc7 t = 1 / 28 + (H4 7 t + (32 / 99 : ℝ) * (t ^ 2 - 1 / 7)) / (64 / 81) := by
  unfold loc7 H4
  norm_num
  ring

theorem seven_band_pointwise (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - (if |t - 1 / 3| ≤ (11 / 250 : ℝ)
      then 1 - (250 / 11 : ℝ)^2 * (t - 1 / 3)^2 else 0) ≤
      loc7 t + (1600 : ℝ) * kllQ 7 t := by
  have ⟨hs, hc, _, _⟩ := seven_parameters
  rw [kllQ, hs, hc]
  have hp : 0 ≤ loc7 t := by unfold loc7; positivity
  split_ifs with hb
  · have hbt := (abs_le.mp hb).2
    have ht' : t ≤ 2 / 5 := by linarith
    have hfactor : (1 / 2 : ℝ) ≤ (1 - t) * (t + 1 + 2 * (1 / 3)) := by
      nlinarith [mul_nonneg ht (sub_nonneg.mpr ht')]
    have hmul := mul_le_mul_of_nonneg_right hfactor (sq_nonneg (t - 1 / 3))
    nlinarith [sq_nonneg (t - 1 / 3)]
  · have hsq : (11 / 250 : ℝ)^2 ≤ (t - 1 / 3)^2 := by
      have he := le_of_lt (lt_of_not_ge hb)
      nlinarith [sq_abs (t - 1 / 3), mul_nonneg
        (sub_nonneg.mpr he) (show 0 ≤ |t - 1 / 3| + (11 / 250 : ℝ) by positivity)]
    have hx : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hpoly : 1 - loc7 t ≤ (81 / 32 : ℝ) * (1 - t) * (t + 1 + 2 * (1 / 3)) := by
      unfold loc7
      have hpart : (1 + t) * (1 + t ^ 2 - 2 / 9) ≤
          2 * (t + 1 + 2 * (1 / 3)) := by
        have ht2 : t^2 ≤ 1 := by nlinarith [mul_nonneg ht hx]
        nlinarith [mul_le_mul_of_nonneg_left (show 1 + t^2 - 2/9 ≤ 2 by linarith)
          (show 0 ≤ 1+t by positivity)]
      have hpart' := mul_le_mul_of_nonneg_left hpart hx
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hsq
      (show 0 ≤ (1 - t) * (t + 1 + 2 * (1 / 3)) by positivity)
    nlinarith

/-- The localized pair polynomial and quartic loss bound the band objective
in dimension seven at the quantitative threshold. -/
theorem seven_band_energy {I : Type*} [Fintype I] (u : I → Fin 7 → ℝ) (ν : I → ℝ)
    (hν : ∀ i, 0 ≤ ν i) (hu : ∀ i, dot (u i) (u i) = 1)
    (h0 : (∑ i, ν i)^2 ≤ 7)
    (h2 : (∑ i, ∑ j, ν i * ν j * (dot (u i) (u j))^2) ≤ 1)
    (hnear : kllBound 7 - 1 / (4800 : ℝ)^2 ≤
      ∑ i, ∑ j, ν i * ν j * |dot (u i) (u j)|) :
    let S := (∑ i, ν i)^2
    let t := fun i j => |dot (u i) (u j)|
    699 / 100 ≤ S ∧
      (∑ i, ∑ j, ν i * ν j * (loc7 (t i j) +
        (4050 : ℝ) * kllQ 7 (t i j))) ≤ S / 28 + (4050 : ℝ) / 4800^2 := by
  dsimp only
  let S : ℝ := (∑ i, ν i)^2
  let t := fun i j => |dot (u i) (u j)|
  let T : ℝ := ∑ i, ∑ j, ν i * ν j * (dot (u i) (u j)) ^ 2
  let H : ℝ := ∑ i, ∑ j, ν i * ν j * H4 7 (dot (u i) (u j))
  let Q : ℝ := ∑ i, ∑ j, ν i * ν j * kllQ 7 (t i j)
  let P : ℝ := ∑ i, ∑ j, ν i * ν j * loc7 (t i j)
  have hS : S ≤ 7 := h0
  have hT : T ≤ 1 := h2
  have hH : 0 ≤ H := harmonic_nonneg u ν hu
  have hQ : 0 ≤ Q := sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hν i) (hν j))
      (kllQ_nonneg 7 (abs_nonneg _) (dot_abs_le_one _ _ (hu i) (hu j)))
  have hB := mul_nonneg (kllB_pos (by decide : 2 ≤ 7)).le (sub_nonneg.mpr hT)
  have hslack := spherical_slack_with_harmonic u ν
  change kllA 7 * (7 - S) + kllB 7 * (1 - T) + Q + kllC 7 * H = _ at hslack
  have hh : kllA 7 * (7 - S) + Q + kllC 7 * H ≤ 1 / (4800 : ℝ)^2 := by
    linarith only [hB, hslack, hnear]
  have ⟨_, hc, ha, _⟩ := seven_parameters
  rw [ha, hc] at hh
  have hp : P = S / 28 + (H + (32 / 99 : ℝ) * (T - S / 7)) / (64 / 81) := by
    have hpoint (i j : I) :
        ν i * ν j * loc7 (t i j) =
          ν i * ν j / 28 +
          (ν i * ν j * H4 7 (dot (u i) (u j)) +
            (32 / 99 : ℝ) * (ν i * ν j * (dot (u i) (u j)) ^ 2 -
              ν i * ν j / 7)) / (64 / 81) := by
      unfold t
      rw [localized_identity]
      have he : H4 7 |dot (u i) (u j)| = H4 7 (dot (u i) (u j)) := by
        unfold H4
        rw [show |dot (u i) (u j)| ^ 4 = (|dot (u i) (u j)| ^ 2)^2 by ring, sq_abs]
        ring
      rw [he, sq_abs]
      ring
    unfold P H T
    simp only [hpoint, sum_add_distrib, sum_sub_distrib, ← sum_div, ← mul_sum]
    have hsum : (∑ i, ν i * ∑ j, ν j) = S := by rw [← sum_mul, ← pow_two]
    rw [hsum]
  have h1 : 699 / 100 ≤ S := by linarith only [hQ, hH, hh]
  refine ⟨h1, ?_⟩
  have hm : (∑ i, ∑ j, ν i * ν j * (loc7 (t i j) + 4050 * kllQ 7 (t i j))) =
      P + 4050 * Q := by
    simp only [P, Q, mul_add, sum_add_distrib]
    congr 1
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [hm]
  linarith only [hp, hT, hh, hH, hS]

end KLLChordalGap
