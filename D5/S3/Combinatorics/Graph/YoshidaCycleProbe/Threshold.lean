import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.CatalogCover
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.CatalogReadout

/-! The ordinary and target Ramsey thresholds for the six-cycle.

For the chain interpretation, see Yoshida, arXiv:2612.02508v2, Definition 1.1.
-/

namespace YoshidaCycleProbe

/-- Every red–blue coloring of the complete graph on eight vertices has
a Yoshida Ramsey chain whose last link is a six-cycle. -/
theorem k8_hasChain (c : Coloring 8) : HasChain c := by
  obtain ⟨i, hi, h⟩ := cover8 c
  exact catalog8_hasChain i hi h

private theorem avoider_restrict {n : ℕ} (hn : n ≤ 7) :
    ¬ HasCycle (avoider ∘ Sym2.map (Fin.castLEEmb hn)) := by
  let f : Fin n ↪ Fin 7 := Fin.castLEEmb hn
  rintro ⟨g, b, hb⟩
  refine k7_avoids_cycle ⟨g.trans f, b, fun e he => ?_⟩
  change e ∈ ((SimpleGraph.cycleGraph 6).map (f ∘ g)).edgeSet at he
  rw [← SimpleGraph.map_map, SimpleGraph.edgeSet_map] at he
  obtain ⟨e, he, rfl⟩ := he
  exact hb e he

/-- Eight is the least order forcing a monochromatic six-cycle, and also the
least order forcing a Ramsey chain ending in one. -/
theorem c6_thresholds :
    IsLeast {n : ℕ | ∀ c : Coloring n, HasCycle c} 8 ∧
    IsLeast {n : ℕ | ∀ c : Coloring n, HasChain c} 8 := by
  have lower (n : ℕ) (h : ∀ c : Coloring n, HasCycle c) : 8 ≤ n := by
    by_contra hn
    have hle : n ≤ 7 := by omega
    exact avoider_restrict hle (h _)
  exact ⟨⟨fun c => chain_has_cycle (k8_hasChain c), fun n h => lower n h⟩,
    ⟨k8_hasChain, fun n h => lower n (fun c => chain_has_cycle (h c))⟩⟩

/--
info: 'YoshidaCycleProbe.k8_hasChain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms k8_hasChain

/--
info: 'YoshidaCycleProbe.c6_thresholds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms c6_thresholds

end YoshidaCycleProbe
