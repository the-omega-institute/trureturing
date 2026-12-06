/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; premises=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.eight_coefficient,D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightNumerical.eight_cumulative
   digest: The two-weight convolution computes exact support counts and their cumulative values through order sixteen. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.WeightedConvolution

namespace AndresRezan.ConnectedCensus
open scoped BigOperators

def weights : List (ℕ × ℕ) :=
  [(2, 4), (2, 3), (6, 6), (6, 8), (6, 8), (4, 4), (8, 8), (4, 5), (8, 10), (4, 5), (6, 5), (6, 5), (8, 5), (6, 6), (6, 6), (6, 6), (8, 6), (8, 6), (8, 6), (8, 6), (6, 7), (6, 7), (6, 7), (6, 7), (8, 7), (8, 7), (8, 7), (8, 7), (8, 7), (8, 7), (8, 7), (8, 7), (8, 7), (8, 8), (8, 8), (8, 8), (8, 8), (8, 8), (8, 8), (8, 8), (8, 8), (8, 8), (8, 8), (8, 9), (8, 9), (8, 9), (8, 9), (8, 9), (8, 9), (8, 9), (8, 9), (8, 9)]

def deficitEightCount (n : ℕ) : ℕ :=
  [0, 0, 0, 0, 0, 1, 5, 14, 28, 45, 58, 67, 73, 76, 77, 78, 79][min n 16]?.getD 0

def supportHistogram (v : ℕ) : ℕ :=
  [0, 0, 0, 0, 0, 1, 4, 9, 14, 17, 13, 9, 6, 3, 1, 1, 1][v]?.getD 0

private theorem list_range_sum (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- The same coefficient recurrence, limiting the copy index to feasible edge costs. -/
def coefficientFast : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], e, v => if e = 0 ∧ v = 0 then 1 else 0
  | w :: ws, e, v =>
    ((List.range (e / w.1 + 1)).map fun k =>
      if k * w.1 ≤ e ∧ k * w.2 ≤ v
      then coefficientFast ws (e - k * w.1) (v - k * w.2)
      else 0).sum

theorem coefficientFast_eq (ws : List (ℕ × ℕ)) (hp : ∀ w ∈ ws, 0 < w.1)
    (e v : ℕ) : coefficientFast ws e v = WeightedConvolution.coefficient ws e v := by
  induction ws generalizing e v with
  | nil => rfl
  | cons w ws ih =>
    have hw : 0 < w.1 := hp w (by simp)
    have htail : ∀ a ∈ ws, 0 < a.1 := fun a ha => hp a (by simp [ha])
    rw [coefficientFast, list_range_sum, WeightedConvolution.coefficient]
    simp only [ih htail]
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.div_le_self e w.1)))
    intro k _ hk
    have hn : ¬ k * w.1 ≤ e := by
      intro h
      exact hk (Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hw).mpr h)))
    simp [hn]

private theorem weights_positive : ∀ w ∈ weights, 0 < w.1 := by
  intro w hw
  have h : weights.all (fun a => decide (0 < a.1)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h w hw)

private theorem fast_coefficient_values : ∀ v : Fin 17,
    coefficientFast weights 8 v.val = supportHistogram v.val := by decide +kernel

theorem eight_coefficient : ∀ v : Fin 17,
    WeightedConvolution.coefficient weights 8 v.val = supportHistogram v.val := by
  intro v
  rw [← coefficientFast_eq weights weights_positive]
  exact fast_coefficient_values v

private theorem histogram_cumulative : ∀ n : Fin 17,
    (∑ v ∈ Finset.range (n.val + 1), supportHistogram v) = deficitEightCount n.val := by decide +kernel

theorem eight_cumulative (n : Fin 17) :
    WeightedConvolution.cumulative weights 8 n.val = deficitEightCount n.val := by
  unfold WeightedConvolution.cumulative
  calc
    _ = ∑ v ∈ Finset.range (n.val + 1), supportHistogram v := by
      apply Finset.sum_congr rfl
      intro v hv
      exact eight_coefficient ⟨v, by have := Finset.mem_range.mp hv; omega⟩
    _ = _ := histogram_cumulative n


end AndresRezan.ConnectedCensus
