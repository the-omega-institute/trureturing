/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySix
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySix
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Attained Johnson–Ravi Problem 7.1 maxima at residue distance twenty-six. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixLoss

open Finset
open scoped BigOperators Classical

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues

open LowResidues.Endpoint

private theorem distance {t : ℕ} (hr : t % 81 = 26 ∨ t % 81 = 55) :
    min (t % 81) (81 - t % 81) = 26 := by
  rcases hr with h | h <;> rw [h] <;> decide

private theorem rank_of_small {n s : ℕ} (hs : 28 ≤ s) (hsmall : s < 3 ^ (n - 1)) :
    4 ≤ n := by
  by_contra! h
  have hp := Nat.pow_le_pow_right (by decide : 0 < 3) (show n - 1 ≤ 3 by omega)
  omega

private theorem upper_direct {n : ℕ} (A B : Finset (Ambient n))
    (hs : 28 ≤ A.card) (hsmall : A.card < 3 ^ (n - 1)) (ht : B.card < 3 ^ n)
    (hr : B.card % 81 = 26 ∨ B.card % 81 = 55) :
    shiftTripleCount A B ≤ A.card * B.card - 26 * (A.card - 26) := by
  have core := endpoint27_add_loss_of_le_twentyseven (q := 26) (by decide) (distance hr).symm
  apply upper_of_many_low A B hs (by decide)
    (fun S hS => loss_at_least_on_27_of_endpoint B S (rank_of_small hs hsmall) ht hS core)
  intro hlarge
  let loss (a : Ambient n) := B.card - shiftCount B a
  let L := A.filter fun a => loss a < 26
  change 27 < L.card at hlarge
  have hL : L ⊆ A := filter_subset _ _
  have hlo (a : Ambient n) (ha : a ∈ L) : loss a ≤ 25 :=
    Nat.le_of_lt_succ (mem_filter.mp ha).2
  have hscore := low_loss26 L B (by omega) hlo hr
  change 26 * (L.card - 26) ≤ ∑ a ∈ L, loss a at hscore
  have hrest : 26 * (A.card - L.card) ≤ ∑ a ∈ A \ L, loss a := by
    calc
      _ = ∑ _ ∈ A \ L, 26 := by simp [card_sdiff_of_subset hL, Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun a ha =>
        Nat.le_of_not_gt fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, h⟩)
  change 26 * (A.card - 26) ≤ ∑ a ∈ A, loss a
  rw [← sum_sdiff (f := loss) hL]
  have := card_le_card hL
  omega

/-- Attained natural maximum for Johnson–Ravi Problem 7.1 at residues 26 and 55. -/
theorem greatest_distance26 {n s t : ℕ}
    (hs : 28 ≤ s) (hs' : s ≤ 81) (hsmall : s < 3 ^ (n - 1)) (_ht₀ : 0 < t) (ht : t < 3 ^ n)
    (hr : t % 81 = 26 ∨ t % 81 = 55) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * t - 26 * (s - 26)) := by
  refine ⟨attainment (rank_of_small hs hsmall) hs hs' ht (by decide) (distance hr).symm, ?_⟩
  rintro k ⟨A, B, rfl, rfl, rfl⟩
  exact upper_direct A B hs hsmall ht hr

/-- Attained maximum in the signed form of Johnson–Ravi Problem 7.1. -/
theorem problem_7_1_distance26 {n s t : ℕ}
    (hs : 28 ≤ s) (hs' : s ≤ 81) (hsmall : s < 3 ^ (n - 1)) (ht₀ : 0 < t) (ht : t < 3 ^ n)
    (hr : t % 81 = 26 ∨ t % 81 = 55) :
    let r := t % 81
    IsGreatest
      {k : ℤ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        (((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card : ℤ) = k}
      ((s : ℤ) * ((t : ℤ) - r) + (r : ℤ) ^ 2 -
        (81 - (s : ℤ)) * max 0 (max ((r : ℤ) - 27) (2 * (r : ℤ) - 81))) := by
  dsimp only
  rw [publishedInteger_eq_cast_of_le_twentyseven_of_le (show 26 ≤ s by omega)
    rfl (distance hr).symm (by decide)]
  have hn := greatest_distance26 hs hs' hsmall ht₀ ht hr
  constructor
  · obtain ⟨A, B, hA, hB, hc⟩ := hn.1
    exact ⟨A, B, hA, hB, congrArg (fun z : ℕ => (z : ℤ)) hc⟩
  · rintro k ⟨A, B, hA, hB, rfl⟩
    exact_mod_cast hn.2 (show _ ∈ _ from ⟨A, B, hA, hB, rfl⟩)

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
