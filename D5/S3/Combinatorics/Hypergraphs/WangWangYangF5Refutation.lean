/- GID: D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.claim; result=D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.result; claim=D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.claim
   digest: A repeated five-vertex star refutes the two-colored F5 bound. -/

import D5.S3.Combinatorics.Hypergraphs.ZhangThresholdIndependenceRefutation
import Mathlib.Data.Finset.Powerset

/-!
Wang, Wang, and Yang, EJC 33(4), #P4.18, Section 5, Conjecture 23
(arXiv:2507.04579v2, Conjecture 5.2), DOI 10.37236/14444.
-/

namespace D5.S3.Combinatorics.Hypergraphs.WangWangYangF5Refutation

open ZhangThresholdIndependenceRefutation (KHypergraph)
open scoped BigOperators

/-- The three edges of F5 select copies from exactly two of the color layers. -/
def HasTwoColoredF5 {n p : ℕ} (H : Fin p → KHypergraph 3 (Fin n)) : Prop :=
  ∃ (f : Fin 5 ↪ Fin n) (i j k : Fin p),
    ({i, j, k} : Finset (Fin p)).card = 2 ∧
    ({0, 1, 2} : Finset (Fin 5)).map f ∈ (H i).edges ∧
    ({0, 1, 3} : Finset (Fin 5)).map f ∈ (H j).edges ∧
    ({2, 3, 4} : Finset (Fin 5)).map f ∈ (H k).edges

/-- Conjecture 23 bounds the sum of edge counts over the layers for `0 < n` and `2 ≤ p`. -/
def claim : Prop :=
  ∀ (n p : ℕ) (H : Fin p → KHypergraph 3 (Fin n)),
    0 < n → 2 ≤ p → ¬ HasTwoColoredF5 H →
      (∑ i, (H i).edges.card) ≤
        max (n.choose 3) (p * (n / 3) * ((n + 1) / 3) * ((n + 2) / 3))

private def star : KHypergraph 3 (Fin 5) where
  edges := (Finset.univ.powersetCard 3).filter fun e => 0 ∈ e
  uniform _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

private theorem repeated_star_free : ¬ HasTwoColoredF5 (fun _ : Fin 2 => star) := by
  rintro ⟨f, i, j, k, _, h₁, h₂, h₃⟩
  obtain ⟨a, ha, ha₀⟩ := Finset.mem_map.mp (Finset.mem_filter.mp h₁).2
  obtain ⟨b, hb, hb₀⟩ := Finset.mem_map.mp (Finset.mem_filter.mp h₂).2
  obtain ⟨c, hc, hc₀⟩ := Finset.mem_map.mp (Finset.mem_filter.mp h₃).2
  have hab : a = b := f.injective (ha₀.trans hb₀.symm)
  have hac : a = c := f.injective (ha₀.trans hc₀.symm)
  have emptyIntersection : ∀ v : Fin 5,
      v ∈ ({0, 1, 2} : Finset (Fin 5)) → v ∈ ({0, 1, 3} : Finset (Fin 5)) →
      v ∈ ({2, 3, 4} : Finset (Fin 5)) → False := by decide
  exact emptyIntersection a ha (hab ▸ hb) (hac ▸ hc)

/-- Both copies of the star give twelve colored edges, exceeding both bounds. -/
theorem result : ¬ claim := by
  intro h
  have bound := h 5 2 (fun _ => star) (by decide) (by decide) repeated_star_free
  have violatesBound : ¬ ((∑ _ : Fin 2, star.edges.card) ≤
      max (Nat.choose 5 3) (2 * (5 / 3) * ((5 + 1) / 3) * ((5 + 2) / 3))) := by decide
  exact violatesBound bound

end D5.S3.Combinatorics.Hypergraphs.WangWangYangF5Refutation
