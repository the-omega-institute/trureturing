/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/HigherForcing
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target10/Upper.forces_eleven; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target10/Upper.forces_eleven
   digest: Derive target forcing at order eleven from checked catalog trees. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.PrefixTree

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven

open YoshidaCycleProbe YoshidaTen
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaEdgeColoring YoshidaTargetRamsey YoshidaSeven.ChainWitness

/-- A checked prefix tree for each catalog root supplies a chain in every order-eleven coloring. -/
theorem forces_eleven_of_trees {t : Nat} {E : Edges t}
    (hne : ∀ i, (E i).1 ≠ (E i).2) (he : Function.Injective (edge E))
    {table : PatternTable} (patterns : PatternsChecked E table) (roots : Nat → Tree 3)
    (checked : ∀ i < 6178, checkTree table 3 8 (catalog8 i) (roots i) = true) :
    TargetForces (graph E hne) 11 := by
  classical
  intro R
  obtain ⟨i, hi, s9, hs9, s10, hs10, s11, hs11, relabel⟩ :=
    normalize_eleven (edgeColoring R)
  have covered := checkTree_sound hne patterns (catalog8_bound i) (checked i hi)
  obtain ⟨row, hrow⟩ := covered s9 hs9 s10 hs10 s11 hs11
  exact checkWitness_sound E hne he R hrow relabel

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven
