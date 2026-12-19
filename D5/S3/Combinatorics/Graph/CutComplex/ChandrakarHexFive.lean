/- GID: D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHexFive
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CutComplex/ChandrakarHexFive
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Shellability of the five-cut complex of Chandrakar’s labelled hexagonal grids. -/

import D5.S3.Combinatorics.Graph.CutComplex.ChandrakarHex
import D5.S3.Combinatorics.Graph.CutComplex.FiveCutShelling
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Five-cut shellability of Chandrakar's labelled hexagonal grids

The two intervals of one-based labels in Definition 2.1 of
arXiv:2512.21755v3 give a two-coloring of the graph.
-/

set_option autoImplicit false

namespace ChandrakarHex

private def bicoloring (m n : ℕ) : (hex m n).Coloring Bool :=
  SimpleGraph.Coloring.mk (fun v => decide (label v ≤ half m n)) <| by
    intro u v huv
    rcases (adj_iff u v).mp huv with h | h
    · obtain ⟨hu, hv⟩ := edge_sides h
      simp [hu, not_le_of_gt hv]
    · obtain ⟨hv, hu⟩ := edge_sides h
      simp [hv, not_le_of_gt hu]

private theorem noFiveCycleAt {m n : ℕ} (w : Vertex m n) :
    ¬ HexFive.HasFiveCycleAt (hex m n) w := by
  rintro ⟨a, b, c, d, _, hwa, hab, hbc, hcd, hdw⟩
  let p : (hex m n).Walk w w := .cons hwa (.cons hab (.cons hbc (.cons hcd (.cons hdw .nil))))
  have hEven := ((bicoloring m n).even_length_iff_congr p).mpr Iff.rfl
  change Even (5 : ℕ) at hEven
  exact (by decide : ¬ Even (5 : ℕ)) hEven

/-- Question 5.1 for five deleted vertices and all positive grid sizes. The
shelling uses the paper's convention for the void complex. -/
theorem hasCutShelling_five {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    HexFour.HasCutShelling (hex m n) 5 :=
  HexFive.hasCutShelling_five_of_maxDegree_le_three (hex m n)
    (maxDegree_le_three m n) (noFourCycle hm hn) noFiveCycleAt

end ChandrakarHex
