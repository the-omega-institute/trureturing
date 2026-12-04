/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/PatternMinimum
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Computes the least score and all tied patterns over a bounded family. -/

import D5.S3.Combinatorics.Graph.UnicyclicMinimization.CycleCount
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Max

open Finset SimpleGraph

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score

/-- The cycle size is at most the deficit. The excess over size `k` bounds
each leaf multiplicity by `d - k + 1`. -/
abbrev PatternCode (d : ℕ) :=
  Σ m : Fin (d - 2), Fin (d - (m.val + 3) + 2) × Fin (d - (m.val + 3) + 2) ×
    (Fin (m.val + 2) → Fin (d - (m.val + 3) + 2))

namespace PatternCode

variable {d : ℕ}

def pattern (a : PatternCode d) : Pattern a.1.val :=
  ⟨a.2.1.val, a.2.2.1.val, fun i => (a.2.2.2 i).val⟩

def feasible (c : ℕ) (a : PatternCode d) : Prop :=
  a.pattern.Fits d ∧ a.pattern.activeCount ≤ c

instance (c : ℕ) (a : PatternCode d) : Decidable (a.feasible c) :=
  inferInstanceAs (Decidable (_ ∧ _))

end PatternCode

/-- All labelled feasible patterns with deficit `d` and `c` cut vertices. -/
def feasiblePatterns (c d : ℕ) : Finset (PatternCode d) :=
  univ.filter (PatternCode.feasible c)

@[simp] theorem mem_feasiblePatterns {c d : ℕ} {a : PatternCode d} :
    a ∈ feasiblePatterns c d ↔ a.pattern.Fits d ∧ a.pattern.activeCount ≤ c := by
  simp [feasiblePatterns, PatternCode.feasible]

/-- Every fitting pattern has a bounded code, with its cycle-size index preserved. -/
theorem Pattern.exists_code {d m : ℕ} (p : Pattern m) (h : p.Fits d) :
    ∃ (a : PatternCode d) (ha : m = a.1.val), ha ▸ p = a.pattern := by
  obtain ⟨hq, hbudget⟩ := p.fits_iff.mp h
  have hm : m < d - 2 := by omega
  have hp : p.rootLeaves < d - (m + 3) + 2 := by omega
  have he : p.endLeaves < d - (m + 3) + 2 := by omega
  have hl (i : Fin (m + 2)) : p.leaves i < d - (m + 3) + 2 := by
    have hi := single_le_sum (f := fun j => p.leaves j - 1)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  refine ⟨⟨⟨m, hm⟩, ⟨p.rootLeaves, hp⟩, ⟨p.endLeaves, he⟩,
    fun i => ⟨p.leaves i, hl i⟩⟩, rfl, ?_⟩
  cases p
  rfl

/-- For a positive cut count, a triangle with one active root realizes each
deficit at least three. -/
theorem feasiblePatterns_nonempty_iff {c d : ℕ} :
    (feasiblePatterns c d).Nonempty ↔ 1 ≤ c ∧ 3 ≤ d := by
  constructor
  · rintro ⟨a, ha⟩
    have h := (mem_feasiblePatterns.mp ha).2
    change 1 + _ ≤ c at h
    have hd := a.1.isLt
    omega
  · rintro ⟨hc, hd⟩
    let a : PatternCode d := ⟨⟨0, by omega⟩, ⟨0, by omega⟩,
      ⟨d - 2, by change d - 2 < d - 3 + 2; omega⟩, fun _ => ⟨0, by omega⟩⟩
    refine ⟨a, mem_feasiblePatterns.mpr ⟨a.pattern.fits_iff.mpr ?_, ?_⟩⟩
    · have hq : 0 < d - 2 := by omega
      have hf : 3 + (d - 2 - 1) = d := by omega
      simpa [a, PatternCode.pattern] using And.intro hq hf
    · simpa [a, PatternCode.pattern, Pattern.activeCount] using hc

/-- Finite set of all attainable scores in the concentrated family. -/
def candidateScores (c d : ℕ) : Finset ℕ :=
  (feasiblePatterns c d).image fun a => a.pattern.intervalScore c

/-- The minimum connected-set count for the positive-cut construction family.
The value is zero when the family is empty. -/
def minimumScore (c d : ℕ) : ℕ :=
  if h : (candidateScores c d).Nonempty then (candidateScores c d).min' h else 0

/-- Exact score spectrum of the bounded enumeration. -/
theorem mem_candidateScores_iff {c d s : ℕ} :
    s ∈ candidateScores c d ↔
      ∃ (m : ℕ) (p : Pattern m), p.Fits d ∧ p.activeCount ≤ c ∧ p.score c = s := by
  simp only [candidateScores, mem_image, mem_feasiblePatterns, Pattern.intervalScore_eq_score]
  constructor
  · rintro ⟨a, ⟨hd, hc⟩, hs⟩
    exact ⟨a.1.val, a.pattern, hd, hc, hs⟩
  · rintro ⟨m, p, hd, hc, rfl⟩
    obtain ⟨a, ha, hp⟩ := p.exists_code hd
    have transport (m' : ℕ) (h : m = m') :
        let q : Pattern m' := h ▸ p
        q.Fits d ∧ q.activeCount ≤ c ∧ q.score c = p.score c := by
      subst m'
      exact ⟨hd, hc, rfl⟩
    have h := transport a.1.val ha
    dsimp at h
    rw [hp] at h
    exact ⟨a, ⟨h.1, h.2.1⟩, h.2.2⟩

/-- The computed minimum is attained by a feasible code. -/
theorem minimumScore_mem {c d : ℕ} (hc : 1 ≤ c) (hd : 3 ≤ d) :
    minimumScore c d ∈ candidateScores c d := by
  have h := ((feasiblePatterns_nonempty_iff.mpr ⟨hc, hd⟩).image
    fun (a : PatternCode d) => a.pattern.intervalScore c)
  change (candidateScores c d).Nonempty at h
  rw [minimumScore, dite_eq_left h]
  exact min'_mem _ h

/-- Every feasible pattern has score at least the explicitly computed minimum. -/
theorem Pattern.minimumScore_le {m c d : ℕ} (p : Pattern m) (hd : p.Fits d)
    (hc : p.activeCount ≤ c) : minimumScore c d ≤ p.score c := by
  have hs := mem_candidateScores_iff.mpr ⟨m, p, hd, hc, rfl⟩
  have h : (candidateScores c d).Nonempty := ⟨_, hs⟩
  rw [minimumScore, dite_eq_left h]
  exact min'_le _ _ hs

/-- All labelled patterns attaining the computed minimum, including ties. -/
def minimizingPatterns (c d : ℕ) : Finset (PatternCode d) :=
  (feasiblePatterns c d).filter fun a => a.pattern.intervalScore c = minimumScore c d

/-- Enumeration membership is equivalent to feasibility and exact score equality. -/
@[simp] theorem mem_minimizingPatterns {c d : ℕ} {a : PatternCode d} :
    a ∈ minimizingPatterns c d ↔
      a.pattern.Fits d ∧ a.pattern.activeCount ≤ c ∧ a.pattern.score c = minimumScore c d := by
  simp [minimizingPatterns, Pattern.intervalScore_eq_score, and_assoc]

/-- A feasible graph attains the minimum exactly when its parameters occur in
the finite list of minimizing patterns. -/
theorem Pattern.graph_eq_minimumScore_iff_mem {m c d : ℕ} (p : Pattern m)
    (hd : p.Fits d) (hc : p.activeCount ≤ c) :
    connectedSetCount (p.graph c) = minimumScore c d ↔
      ∃ (a : PatternCode d) (ha : m = a.1.val),
        ha ▸ p = a.pattern ∧ a ∈ minimizingPatterns c d := by
  rw [p.connectedSetCount_graph]
  constructor
  · intro he
    obtain ⟨a, ha, hp⟩ := p.exists_code hd
    refine ⟨a, ha, hp, mem_minimizingPatterns.mpr ?_⟩
    have transport (m' : ℕ) (h : m = m') :
        let q : Pattern m' := h ▸ p
        q.Fits d ∧ q.activeCount ≤ c ∧ q.score c = minimumScore c d := by
      subst m'
      exact ⟨hd, hc, he⟩
    simpa only [hp] using transport a.1.val ha
  · rintro ⟨a, ha, hp, hmem⟩
    have he := (mem_minimizingPatterns.mp hmem).2.2
    have transport (m' : ℕ) (h : m = m') : (h ▸ p : Pattern m').score c = p.score c := by
      subst m'
      rfl
    rw [← transport a.1.val ha, hp]
    exact he

/-- The computed minimum is realized by a connected unicyclic construction
of order `d + c` and cut count `c`. -/
theorem exists_minimumScore_graph {c d : ℕ} (hc : 1 ≤ c) (hd : 3 ≤ d) :
    ∃ (m : ℕ) (p : Pattern m), p.Fits d ∧ p.activeCount ≤ c ∧
      (p.graph c).Connected ∧ Nat.card (p.graph c).edgeSet = d + c ∧
      Nat.card (p.Vertex c) = d + c ∧ cutCount (p.graph c) = c ∧
      connectedSetCount (p.graph c) = minimumScore c d := by
  obtain ⟨m, p, hp, hpc, hs⟩ := mem_candidateScores_iff.mp (minimumScore_mem hc hd)
  obtain ⟨hconn, he⟩ := p.graph_connected_edgeCount hp hpc
  obtain ⟨hv, hcut⟩ := p.graph_order_cutCount hp hpc
  exact ⟨m, p, hp, hpc, hconn, he, hv, hcut, (p.connectedSetCount_graph c).trans hs⟩

/-- The general finite formula specializes to the closed square formula. -/
theorem minimumScore_five_noncut {c : ℕ} (hc : 5 ≤ c) :
    minimumScore c 5 = c.choose 2 + 10 * c + 26 := by
  have hd : squarePattern.Fits 5 := by decide +kernel
  have hactive : squarePattern.activeCount ≤ c := (by decide : squarePattern.activeCount ≤ 5).trans hc
  have hsq := ((score_five_noncut squarePattern hd hc).2).mpr (by decide +kernel)
  have hmin := minimumScore_mem (c := c) (d := 5) (by omega) (by decide)
  obtain ⟨m, p, hp, -, hs⟩ := mem_candidateScores_iff.mp hmin
  apply le_antisymm
  · rw [← hsq]
    exact squarePattern.minimumScore_le hd hactive
  · rw [← hs]
    exact (score_five_noncut p hp hc).1

/-- Exact count for the two portions of the construction family.
At zero cuts the feasible graph family is the bare cycle of order `d`. -/
def familyMinimumScore (c d : ℕ) : ℕ :=
  if c = 0 then d * (d - 1) + 1 else minimumScore c d

theorem connectedSetCount_cycle_eq_familyMinimumScore (m : ℕ) :
    connectedSetCount (cycleGraph (m + 3)) = familyMinimumScore 0 (m + 3) := by
  rw [connectedSetCount_cycle, familyMinimumScore, ite_eq_left rfl]
  rfl

end D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score
