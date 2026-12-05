/- GID: D5/S3/Combinatorics/Graph/Distances/ArmSplit
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/ArmSplit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Clipped transmission charges for path arms and their splits. -/

import D5.S3.Combinatorics.Graph.Distances.FiniteCutoffs

/-! # Clipped transmission charges for path arms and their splits. -/

open scoped BigOperators
open Finset

namespace D5.S3.Combinatorics.Graph.Distances.Transmission

def armSum (n alpha beta : ℚ) (a : ℕ) (H : ℚ) : ℚ :=
  ∑ j ∈ range a, (min (H + g n a - g n j) alpha - max 0 (upperTerm n beta a H j))

private theorem excess_eq_neg_armSum (n alpha beta H : ℚ) (a : ℕ) :
    excess n alpha beta a H = -armSum n alpha beta a H := by
  have hlower : ∀ j < a, lowerTerm n alpha a H (a - 1 - j) =
      alpha - (H + g n a - g n j) := by
    intro j hj
    have h := reverse_height n 0 H (show j + (a - 1 - j) + 1 = a by omega)
    unfold upperTerm at h
    unfold lowerTerm
    linarith
  have hsum : (∑ j ∈ range a, max 0 (lowerTerm n alpha a H j)) =
      ∑ j ∈ range a, max 0 (alpha - (H + g n a - g n j)) := by
    calc
      _ = ∑ j ∈ range a, max 0 (lowerTerm n alpha a H (a - 1 - j)) := by
        exact (sum_range_reflect (fun j => max 0 (lowerTerm n alpha a H j)) a).symm
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        rw [hlower j (mem_range.mp hj)]
  have hpoint (j : ℕ) : min (H + g n a - g n j) alpha =
      alpha - max 0 (alpha - (H + g n a - g n j)) := by
    rcases le_total (H + g n a - g n j) alpha with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h)]
      ring
    · rw [min_eq_right h, max_eq_left (sub_nonpos.mpr h), sub_zero]
  unfold excess armSum
  rw [hsum]
  simp only [hpoint, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  ring

private theorem excess_mean_le (ep kap H : ℚ) (r M s a : ℕ)
    (hep0 : 0 ≤ ep) (hep1 : ep ≤ 1) (hkap0 : 0 ≤ kap) (hkap1 : kap ≤ 1)
    (ha : 1 ≤ a) (has : a ≤ s) (hs : s ≤ r + M)
    (hab : (r : ℚ) * (r + kap) ≤ M * (M + ep - kap))
    (hH0 : 0 ≤ H) (hH : H ≤ q ep (↑(r + M - s : ℕ))) :
    max 0 (excess (2 * ((r : ℚ) + M) + ep) (r * (r + kap)) (M * (M + ep - kap)) a H) / a ≤
      max 0 (excess (2 * ((r : ℚ) + M) + ep) (r * (r + kap)) (M * (M + ep - kap)) s H) / s := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases he : a = s + 1
    · subst a
      rfl
    have has' : a ≤ s := by omega
    have hs' : s ≤ r + M := by omega
    have hH' : H ≤ q ep (↑(r + M - s : ℕ)) := by
      apply hH.trans (q_monotone ep hep0 _)
      omega
    refine (ih has' hs' hH').trans ?_
    have hcast : (↑(r + M - s : ℕ) : ℚ) - 1 = ↑(r + M - (s + 1) : ℕ) := by
      have ht : (r + M - s : ℕ) = (r + M - (s + 1) : ℕ) + 1 := by omega
      rw [ht, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    have hp := adjacent_excess ep kap H r M s (r + M - s) hep0 hep1 hkap0 hkap1
      (show 1 ≤ s by omega) (show 1 ≤ r + M - s by omega)
      (show s + (r + M - s) = r + M by omega) hab hH0 (by rw [hcast]; exact hH)
    rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < s by omega))
      (by exact_mod_cast (show 0 < s + 1 by omega))]
    push_cast
    linarith

private theorem excess_split (ep kap H : ℚ) (r M a b : ℕ)
    (hep0 : 0 ≤ ep) (hep1 : ep ≤ 1) (hkap0 : 0 ≤ kap) (hkap1 : kap ≤ 1)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : a + b ≤ r + M)
    (hab : (r : ℚ) * (r + kap) ≤ M * (M + ep - kap))
    (hH0 : 0 ≤ H) (hH : H ≤ q ep (↑(r + M - (a + b) : ℕ))) :
    max 0 (excess (2 * ((r : ℚ) + M) + ep) (r * (r + kap)) (M * (M + ep - kap)) a H) +
        max 0 (excess (2 * ((r : ℚ) + M) + ep) (r * (r + kap)) (M * (M + ep - kap)) b H) ≤
      max 0 (excess (2 * ((r : ℚ) + M) + ep) (r * (r + kap)) (M * (M + ep - kap)) (a + b) H) := by
  have h₁ := excess_mean_le ep kap H r M (a + b) a hep0 hep1 hkap0 hkap1 ha (by omega) hs hab hH0 hH
  have h₂ := excess_mean_le ep kap H r M (a + b) b hep0 hep1 hkap0 hkap1 hb (by omega) hs hab hH0 hH
  have hapos : (0 : ℚ) < a := by exact_mod_cast (show 0 < a by omega)
  have hbpos : (0 : ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  have habpos : (0 : ℚ) < ↑(a + b : ℕ) := by exact_mod_cast (show 0 < a + b by omega)
  rw [div_le_div_iff₀ hapos habpos] at h₁
  rw [div_le_div_iff₀ hbpos habpos] at h₂
  apply le_of_mul_le_mul_right _ habpos
  push_cast at *
  linarith

theorem tip_feasibility (ep : ℚ) (m s : ℕ) (hs : s ≤ m) :
    g (2 * (m : ℚ) + ep) m - g (2 * (m : ℚ) + ep) s =
      q ep (↑(m - s : ℕ)) := by
  rw [Nat.cast_sub hs]
  unfold g q
  ring

theorem arm_nonneg (ep kap : ℚ) (r M a : ℕ)
    (hep0 : 0 ≤ ep) (hep1 : ep ≤ 1) (hkap0 : 0 ≤ kap) (hkap1 : kap ≤ 1)
    (ha : a ≤ r + M) (hab : (r : ℚ) * (r + kap) ≤ M * (M + ep - kap)) :
    0 ≤ armSum (2 * ((r : ℚ) + M) + ep) (r * (r + kap)) (M * (M + ep - kap)) a 0 := by
  have hp := root_excess ep kap r M a (r + M - a) hep0 hep1 hkap0 hkap1 (by omega) hab
  rw [excess_eq_neg_armSum] at hp
  linarith

theorem arm_split (ep kap H : ℚ) (r M a b : ℕ)
    (hep0 : 0 ≤ ep) (hep1 : ep ≤ 1) (hkap0 : 0 ≤ kap) (hkap1 : kap ≤ 1)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : a + b ≤ r + M)
    (hab : (r : ℚ) * (r + kap) ≤ M * (M + ep - kap))
    (hH0 : 0 ≤ H)
    (hH : H ≤ g (2 * ((r : ℚ) + M) + ep) ((r : ℚ) + M) -
      g (2 * ((r : ℚ) + M) + ep) ↑(a + b : ℕ)) :
    min 0 (armSum (2 * ((r : ℚ) + M) + ep) (r * (r + kap)) (M * (M + ep - kap)) (a + b) H) ≤
      min 0 (armSum (2 * ((r : ℚ) + M) + ep) (r * (r + kap)) (M * (M + ep - kap)) a H) +
        min 0 (armSum (2 * ((r : ℚ) + M) + ep) (r * (r + kap)) (M * (M + ep - kap)) b H) := by
  have hf := tip_feasibility ep (r + M) (a + b) hs
  push_cast at hf
  -- The size of the merged arm is a natural-number sum.
  have hH' : H ≤ q ep (↑(r + M - (a + b) : ℕ)) := by
    push_cast at hH
    linarith
  have hp := excess_split ep kap H r M a b hep0 hep1 hkap0 hkap1 ha hb hs hab hH0 hH'
  have hclip (x : ℚ) : max 0 (-x) = -min 0 x := by
    rcases le_total x 0 with hx | hx
    · rw [min_eq_right hx, max_eq_right (neg_nonneg.mpr hx)]
    · rw [min_eq_left hx, max_eq_left (neg_nonpos.mpr hx), neg_zero]
  simp only [excess_eq_neg_armSum, hclip] at hp
  linarith

end D5.S3.Combinatorics.Graph.Distances.Transmission
