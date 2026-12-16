/- GID: D5/S3/Combinatorics/SquareTilings/StageHistories
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop stage histories for the enumeration of square tilings of the binary cube. -/

import Mathlib

/-! Develop stage histories for the enumeration of square tilings of the binary cube. -/

namespace GKW

open scoped BigOperators

namespace GKWSquareStage

variable {State Choice : Type*} [DecidableEq Choice]

noncomputable def admissibleHistories (available : ℕ → State → Finset Choice)
    (advance : State → Choice → State) : ℕ → State → Finset (List Choice)
  | 0, _ => {[]}
  | n + 1, s =>
    (available n s).biUnion fun c =>
      (admissibleHistories available advance n (advance s c)).map
        ⟨List.cons c, fun _ _ h => (List.cons.inj h).2⟩

def historyWeight (stageWeight : ℕ → State → Choice → ℝ)
    (advance : State → Choice → State) : State → List Choice → ℝ
  | _, [] => 1
  | s, c :: tail => stageWeight tail.length s c * historyWeight stageWeight advance (advance s c) tail

theorem admissibleHistories_length (available : ℕ → State → Finset Choice)
    (advance : State → Choice → State) (n : ℕ) (s : State)
    {history : List Choice} (h : history ∈ admissibleHistories available advance n s) :
    history.length = n := by
  induction n generalizing s history with
  | zero => simpa [admissibleHistories] using h
  | succ n ih =>
    simp only [admissibleHistories, Finset.mem_biUnion, Finset.mem_map] at h
    obtain ⟨c, _, tail, ht, rfl⟩ := h
    change (c :: tail).length = n + 1
    simp [ih _ ht]

theorem historyWeight_sum_step (available : ℕ → State → Finset Choice)
    (advance : State → Choice → State) (stageWeight : ℕ → State → Choice → ℝ)
    (n : ℕ) (s : State) :
    (∑ history ∈ admissibleHistories available advance (n + 1) s,
      historyWeight stageWeight advance s history) =
    ∑ c ∈ available n s, stageWeight n s c *
      ∑ tail ∈ admissibleHistories available advance n (advance s c),
        historyWeight stageWeight advance (advance s c) tail := by
  classical
  rw [admissibleHistories, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_map, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro tail ht
    change stageWeight tail.length s c * historyWeight stageWeight advance (advance s c) tail =
      stageWeight n s c * historyWeight stageWeight advance (advance s c) tail
    rw [admissibleHistories_length available advance n (advance s c) ht]
  · intro c _ d _ hcd
    apply Finset.disjoint_left.mpr
    intro history hc hd
    obtain ⟨tail, _, rfl⟩ := Finset.mem_map.mp hc
    obtain ⟨tail', _, h⟩ := Finset.mem_map.mp hd
    exact hcd (List.cons.inj h).1.symm

theorem historyWeight_sum_lower (available : ℕ → State → Finset Choice)
    (advance : State → Choice → State) (stageWeight : ℕ → State → Choice → ℝ)
    (valid : ℕ → State → Prop) (lower : ℕ → ℝ)
    (stages : ℕ)
    (hlower : ∀ i < stages, 0 ≤ lower i)
    (hweight : ∀ i < stages, ∀ s c, c ∈ available i s → 0 ≤ stageWeight i s c)
    (hnext : ∀ i < stages, ∀ s c, valid (i + 1) s → c ∈ available i s → valid i (advance s c))
    (hsum : ∀ i < stages, ∀ s, valid (i + 1) s → lower i ≤ ∑ c ∈ available i s, stageWeight i s c)
    (n : ℕ) (hn : n ≤ stages) (s : State) (hs : valid n s) :
    (∏ i ∈ Finset.range n, lower i) ≤
      ∑ history ∈ admissibleHistories available advance n s, historyWeight stageWeight advance s history := by
  induction n generalizing s with
  | zero => simp [admissibleHistories, historyWeight]
  | succ n ih =>
    have hn' : n < stages := by omega
    rw [Finset.prod_range_succ, historyWeight_sum_step]
    calc
      _ ≤ (∏ i ∈ Finset.range n, lower i) * (∑ c ∈ available n s, stageWeight n s c) :=
        mul_le_mul_of_nonneg_left (hsum n hn' s hs)
          (Finset.prod_nonneg fun j hj => hlower j ((Finset.mem_range.mp hj).trans hn'))
      _ = ∑ c ∈ available n s, stageWeight n s c * (∏ i ∈ Finset.range n, lower i) := by
        rw [← Finset.sum_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
        (ih hn'.le (advance s c) (hnext n hn' s c hs hc)) (hweight n hn' s c hc)

theorem admissibleHistories_count_lower (available : ℕ → State → Finset Choice)
    (advance : State → Choice → State) (stageWeight : ℕ → State → Choice → ℝ)
    (valid : ℕ → State → Prop) (lower : ℕ → ℝ)
    (n : ℕ)
    (hlower : ∀ i < n, 0 ≤ lower i)
    (hweight : ∀ i < n, ∀ s c, c ∈ available i s → 0 ≤ stageWeight i s c)
    (hnext : ∀ i < n, ∀ s c, valid (i + 1) s → c ∈ available i s → valid i (advance s c))
    (hsum : ∀ i < n, ∀ s, valid (i + 1) s → lower i ≤ ∑ c ∈ available i s, stageWeight i s c)
    (s : State) (hs : valid n s) {maxWeight : ℝ}
    (hcap : ∀ history ∈ admissibleHistories available advance n s,
      historyWeight stageWeight advance s history ≤ maxWeight) :
    (∏ i ∈ Finset.range n, lower i) ≤
      ((admissibleHistories available advance n s).card : ℝ) * maxWeight := by
  apply (historyWeight_sum_lower available advance stageWeight valid lower n
    hlower hweight hnext hsum n le_rfl s hs).trans
  calc
    _ ≤ ∑ _ ∈ admissibleHistories available advance n s, maxWeight :=
      Finset.sum_le_sum fun history hh => hcap history hh
    _ = _ := by simp

end GKWSquareStage

end GKW
