/- GID: D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The explicit parity tournament rules out every positive exponential base below the golden ratio. -/

import D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity.Parity
import D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity.OddCompositions
import D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity.FibGrowth
import Mathlib.Data.Finset.Powerset

/-!
# The optimal exponential base for equal-indegree-parity subsets

The explicit parity tournament has at least `Nat.fib (N - 1)` equal-parity
subsets at every odd order `N`. It therefore rules out every smaller positive
base in Question 9.2(c) of Sikora and Kuc, *A parity identity for tournaments
and the inducibility of carousels*.
-/

namespace EqualIndegreeParity

open scoped goldenRatio

/-- All vertices of the selected set have the same induced indegree parity. -/
def HasEqualIndegreeParity {N : ℕ} (s : Finset (Fin N)) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s,
    Parity.inducedIndegree s u % 2 = Parity.inducedIndegree s v % 2

instance instDecidableHasEqualIndegreeParity {N : ℕ} (s : Finset (Fin N)) : Decidable (HasEqualIndegreeParity s) := by
  unfold HasEqualIndegreeParity
  infer_instance

/-- The equal-indegree-parity subsets of the explicit tournament on `Fin N`,
including the empty set. -/
def equalParitySubsets (N : ℕ) : Finset (Finset (Fin N)) :=
  (Finset.univ : Finset (Fin N)).powerset.filter HasEqualIndegreeParity

private theorem mem_equalParitySubsets {N : ℕ} {s : Finset (Fin N)} :
    s ∈ equalParitySubsets N ↔ HasEqualIndegreeParity s := by
  simp [equalParitySubsets]

private theorem boundaries_mem_equalParitySubsets {m : ℕ} (c : OddComposition m)
    (hm : m % 2 = 0) : c.boundaries ∈ equalParitySubsets (m + 1) := by
  have hodd := c.boundaries_card_odd hm
  let k := c.boundaries.card / 2
  have hcard : c.boundaries.card = 2 * k + 1 := by
    dsimp [k]
    omega
  have hparity (i : Fin (2 * k + 1)) :
      (c.boundaries.orderEmbOfFin hcard i).val % 2 = i.val % 2 := by
    simpa only [Finset.orderEmbOfFin_apply, Fin.getElem_fin, Fin.val_cast] using
      c.orderEmbOfFin_mod_two (Fin.cast hcard.symm i)
  have halt : Parity.AlternatingParity (c.boundaries.orderEmbOfFin hcard) := by
    intro j
    rw [hparity, hparity]
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  have hregular := Parity.regular_of_sorted_alternating hcard halt
  rw [mem_equalParitySubsets]
  intro u hu v hv
  rw [hregular u hu, hregular v hv]

/-- Each odd order has the shifted Fibonacci lower bound on the number of
equal-indegree-parity subsets in the explicit parity tournament. -/
theorem fib_sub_one_le_card_equalParitySubsets (N : ℕ) (hodd : Odd N) :
    Nat.fib (N - 1) ≤ (equalParitySubsets N).card := by
  rw [Nat.odd_iff] at hodd
  cases N with
  | zero => simp at hodd
  | succ m =>
    change Nat.fib m ≤ (equalParitySubsets (m + 1)).card
    by_cases hm : 0 < m
    · exact OddComposition.fib_le_card_of_mem hm _
        (fun c => boundaries_mem_equalParitySubsets c (by omega))
    · have hm0 : m = 0 := by omega
      simp [hm0]

/-- For any positive base below the golden ratio and any real coefficient,
an explicit odd-order parity tournament exceeds the proposed exponential bound. -/
theorem exists_odd_card_equalParitySubsets_gt_mul_pow {b : ℝ} (hb : 0 < b)
    (hba : b < φ) (C : ℝ) :
    ∃ N : ℕ, 3 ≤ N ∧ Odd N ∧ C * b ^ N < ((equalParitySubsets N).card : ℝ) := by
  obtain ⟨N, hN, hodd, hgrowth⟩ :=
    FibGrowth.exists_odd_mul_pow_lt_fib_sub_one hb hba C
  refine ⟨N, hN, hodd, hgrowth.trans_le ?_⟩
  exact_mod_cast fib_sub_one_le_card_equalParitySubsets N hodd

end EqualIndegreeParity
