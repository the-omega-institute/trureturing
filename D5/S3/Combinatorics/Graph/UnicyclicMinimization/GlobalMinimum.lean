/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/GlobalMinimum
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/UnicyclicMinimization/GlobalMinimum
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Computes the global minimum and classifies equality for every feasible order and cut count. -/

import D5.S3.Combinatorics.Graph.UnicyclicMinimization.MinimizerReduction
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.PatternMinimum

open SimpleGraph
open D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score (Pattern PatternCode minimizingPatterns minimumScore familyMinimumScore
  mem_minimizingPatterns bareCycle_attains exists_minimumScore_graph)

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization

universe u

/-- The class in Problem 4.1 has order `n` and exactly `c` cut vertices. -/
def InClass {V : Type*} [Finite V] (G : SimpleGraph V) (n c : ℕ) : Prop :=
  IsUnicyclic G ∧ Nat.card V = n ∧ cutCount G = c

/-- The isomorphism classes represented by the bare cycle or the minimizing pattern codes. -/
def EqualityCase {V : Type*} (G : SimpleGraph V) (n c : ℕ) : Prop :=
  if c = 0 then Nonempty (G ≃g cycleGraph n)
  else ∃ a : PatternCode (n - c), a ∈ minimizingPatterns c (n - c) ∧
    Nonempty (G ≃g a.pattern.graph c)

private theorem feasible_of_inClass {V : Type*} [Finite V] {G : SimpleGraph V}
    {n c : ℕ} (hG : InClass G n c) : c + 3 ≤ n := by
  obtain ⟨hu, hn, hc⟩ := hG
  by_cases hz : c = 0
  · obtain ⟨m, hm, _⟩ := zero_cut_cycle hu (hc.trans hz)
    omega
  · have hcn : c ≤ n := by
      rw [← hc, ← hn]
      exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    obtain ⟨W, hW, H, hU, hN, hC, hmin⟩ := exists_minimizer hu
    obtain ⟨m, p, hp, _, _⟩ := minimizer_pattern hU hmin
      (show Nat.card W = (n - c) + c by omega) (hC.trans hc) (by omega)
    have hbudget := (p.fits_iff.mp hp).2
    omega

/-- For every `n ≥ c + 3`, the formula is attained by a graph in the required class. -/
theorem global_attainment {n c : ℕ} (h : c + 3 ≤ n) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), InClass G n c ∧
      connectedSetCount G = familyMinimumScore c (n - c) := by
  by_cases hz : c = 0
  · subst c
    rcases (show ∃ m : ℕ, n = m + 3 from ⟨n - 3, by omega⟩) with ⟨m, rfl⟩
    obtain ⟨hconn, he, hn, hc, _⟩ := bareCycle_attains m
    exact ⟨_, inferInstance, cycleGraph (m + 3), ⟨⟨hconn, he.trans hn.symm⟩, hn, hc⟩,
      by
        rw [Nat.sub_zero]
        exact D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.connectedSetCount_cycle_eq_familyMinimumScore m⟩
  · obtain ⟨m, p, _, _, hconn, he, hn, hc, hs⟩ :=
      exists_minimumScore_graph (c := c) (d := n - c) (by omega) (by omega)
    exact ⟨_, inferInstance, p.graph c, ⟨⟨hconn, he.trans hn.symm⟩, by omega, hc⟩,
      by rw [familyMinimumScore, ite_eq_right hz, hs]⟩

/-- This is the entire feasible domain. -/
theorem class_nonempty_iff (n c : ℕ) :
    (∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), InClass G n c) ↔ c + 3 ≤ n := by
  constructor
  · rintro ⟨V, hV, G, hG⟩
    exact feasible_of_inClass hG
  · intro h
    obtain ⟨V, hV, G, hG, _⟩ := global_attainment h
    exact ⟨V, hV, G, hG⟩

private theorem positive_bound_and_equality {V : Type u} [Finite V] {G : SimpleGraph V}
    {d c : ℕ} (hu : IsUnicyclic G) (hn : Nat.card V = d + c) (hc : cutCount G = c)
    (hd : 3 ≤ d) (hpos : 0 < c) :
    minimumScore c d ≤ connectedSetCount G ∧
      (connectedSetCount G = minimumScore c d ↔
        ∃ a : PatternCode d, a ∈ minimizingPatterns c d ∧
          Nonempty (G ≃g a.pattern.graph c)) := by
  have lower {W : Type u} [Finite W] (H : SimpleGraph W) (hU : IsUnicyclic H)
      (hN : Nat.card W = d + c) (hC : cutCount H = c) :
      minimumScore c d ≤ connectedSetCount H := by
    obtain ⟨m, p, _, hp, ha, _, _, _, _, hbound⟩ := least_pattern_attains hd hpos
    exact (p.minimumScore_le hp ha).trans (hbound W H hU hN hC)
  refine ⟨lower G hu hn hc, ?_⟩
  constructor
  · intro hs
    have hmin : IsMinimizer G := by
      intro W _ H hU hN hC
      rw [hs]
      exact lower H hU (hN.trans hn) (hC.trans hc)
    obtain ⟨m, p, hp, ha, ⟨e⟩⟩ := minimizer_pattern hu hmin hn hc hpos
    have hscore := (connectedSetCount_iso e).symm.trans hs
    obtain ⟨a, ha', hp', hmem⟩ := (p.graph_eq_minimumScore_iff_mem hp ha).mp hscore
    subst m
    exact ⟨a, hmem, ⟨hp' ▸ e⟩⟩
  · rintro ⟨a, ha, ⟨e⟩⟩
    rw [connectedSetCount_iso e, a.pattern.connectedSetCount_graph]
    exact (mem_minimizingPatterns.mp ha).2.2

/-- Sharp global bound and all equality cases for every graph in the source class. -/
theorem result {V : Type*} [Finite V] {G : SimpleGraph V}
    {n c : ℕ} (hG : InClass G n c) :
    familyMinimumScore c (n - c) ≤ connectedSetCount G ∧
      (connectedSetCount G = familyMinimumScore c (n - c) ↔ EqualityCase G n c) := by
  have hfeas := feasible_of_inClass hG
  obtain ⟨hu, hn, hc⟩ := hG
  by_cases hz : c = 0
  · obtain ⟨m, hm, ⟨e⟩⟩ := zero_cut_cycle hu (hc.trans hz)
    have hs := (connectedSetCount_iso e).trans
      (D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.connectedSetCount_cycle_eq_familyMinimumScore m)
    rw [hz, hn.symm.trans hm, Nat.sub_zero, EqualityCase, ite_eq_left rfl]
    exact ⟨hs.ge, ⟨fun _ => ⟨e⟩, fun _ => hs⟩⟩
  · have h := positive_bound_and_equality (d := n - c) hu (by omega) hc (by omega) (by omega)
    simpa only [familyMinimumScore, EqualityCase, ite_eq_right hz] using h

/-- The global formula agrees with the closed deficit-five score.
The graph equivalence follows from the arbitrary-graph deficit-five bound. -/
theorem global_five_noncut {V : Type*} [Finite V] {G : SimpleGraph V} {c : ℕ}
    (hG : InClass G (5 + c) c) (h5 : 5 ≤ c) :
    familyMinimumScore c ((5 + c) - c) = c.choose 2 + 10 * c + 26 ∧
      (EqualityCase G (5 + c) c ↔ Nonempty (G ≃g D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.squarePattern.graph c)) := by
  have hz : c ≠ 0 := by omega
  have hformula : familyMinimumScore c ((5 + c) - c) = c.choose 2 + 10 * c + 26 := by
    rw [familyMinimumScore, ite_eq_right hz, Nat.add_sub_cancel,
      D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score.minimumScore_five_noncut h5]
  refine ⟨hformula, ?_⟩
  rw [← (result hG).2, hformula]
  exact (five_noncut_bound hG.1 hG.2.1 hG.2.2 h5).2

end D5.S3.Combinatorics.Graph.UnicyclicMinimization
