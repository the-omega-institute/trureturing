/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9TwoLeafIncidence
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two forbidden directions force more cubic incidences into mixed neighbours than their chosen banks can receive. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureFibreBudget

/-!
An opposite bank at a pure centre can send edges only to matching banks.
When two directions forbid one colour, the two components compete for
the combined chosen capacity at the remaining mixed neighbours.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TwoLeafIncidence

open Finset
open scoped BigOperators

open Classical in
/-- A mixed neighbour receives at most six incidences, counting both colours.
The budgets of the two opposite banks force more than this mixed capacity. -/
theorem impossible (L M : Finset (Fin 4)) (hL : L.card = 2) (hLM : Disjoint L M)
    (n mC mD : ℕ) (hn : 0 < n) (hn4 : n ≤ 4) (hm : 13 ≤ mC + mD)
    (h1 : 2 ≤ mC) (h2 : 2 ≤ n → 5 ≤ mC) (h3 : 3 ≤ n → 6 ≤ mC)
    (eC eD : Fin 4 → ℕ) (hc : 3 * mC ≤ (∑ i, eC i) + 3 * n)
    (hd : (∑ i, eD i) = 3 * mD)
    (hSourceC : ∀ i, eC i ≤ mC) (hSourceD : ∀ i, eD i ≤ mD)
    (hNoC : ∀ i ∈ L, eC i = 0)
    (hNoD : ∀ i ∉ L, i ∉ M → eD i = 0)
    (hMixed : ∀ i ∈ M, eC i + eD i ≤ 6) : False := by
  let R := (univ \ L) \ M
  have hMsub : M ⊆ univ \ L := fun i hi =>
    mem_sdiff.mpr ⟨mem_univ _, fun hil => disjoint_left.mp hLM hil hi⟩
  have hOutside : (univ \ L).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ L), card_univ, Fintype.card_fin, hL]
  have hM2 : M.card ≤ 2 := (card_le_card hMsub).trans_eq hOutside
  have hR : R.card = 2 - M.card := by
    rw [show R = (univ \ L) \ M from rfl, card_sdiff_of_subset hMsub, hOutside]
  have hsum (f : Fin 4 → ℕ) :
      (∑ i ∈ R, f i) + (∑ i ∈ M, f i) + (∑ i ∈ L, f i) = ∑ i, f i := by
    rw [show (∑ i ∈ R, f i) + (∑ i ∈ M, f i) = ∑ i ∈ univ \ L, f i from sum_sdiff hMsub]
    exact sum_sdiff (subset_univ L)
  have hLC : (∑ i ∈ L, eC i) = 0 := sum_eq_zero hNoC
  have hRD : (∑ i ∈ R, eD i) = 0 :=
    sum_eq_zero fun i hi => hNoD i (mem_sdiff.mp (mem_sdiff.mp hi).1).2 (mem_sdiff.mp hi).2
  have sum_le_cap (f : Fin 4 → ℕ) (S : Finset (Fin 4)) (cap : ℕ)
      (h : ∀ i ∈ S, f i ≤ cap) : (∑ i ∈ S, f i) ≤ S.card * cap := calc
    _ ≤ ∑ _i ∈ S, cap := sum_le_sum h
    _ = _ := by simp
  have hRC := sum_le_cap eC R mC (fun i _ => hSourceC i)
  have hLD := sum_le_cap eD L mD (fun i _ => hSourceD i)
  have hBoth := sum_le_cap (fun i => eC i + eD i) M 6 hMixed
  rw [sum_add_distrib] at hBoth
  rw [hR] at hRC
  rw [hL] at hLD
  have hsumC := hsum eC
  have hsumD := hsum eD
  have hCases : n = 1 ∨ (n = 2 ∧ 5 ≤ mC) ∨ (3 ≤ n ∧ 6 ≤ mC) := by
    by_cases h : n ≤ 2
    · by_cases hz : n = 1
      · exact Or.inl hz
      · exact Or.inr (Or.inl ⟨by omega, h2 (by omega)⟩)
    · exact Or.inr (Or.inr ⟨by omega, h3 (by omega)⟩)
  interval_cases M.card <;> simp only [Nat.sub_zero, Nat.reduceSub, zero_mul, one_mul, mul_one] at hRC hBoth
  · omega
  · rcases hCases with h | ⟨h, hb⟩ | ⟨h, hb⟩ <;> omega
  · rcases hCases with h | ⟨h, hb⟩ | ⟨h, hb⟩ <;> omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TwoLeafIncidence
