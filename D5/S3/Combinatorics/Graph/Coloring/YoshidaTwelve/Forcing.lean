/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Forcing
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.forces_twelve; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.forces_twelve
   digest: Transfer a depth-four prefix cover to target forcing on twelve vertices. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.PrefixTree

/-! Transfer depth-four catalog coverage to every twelve-vertex coloring. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve

open YoshidaCycleProbe YoshidaTen YoshidaEleven
open YoshidaEdgeColoring YoshidaTargetRamsey YoshidaSeven.ChainWitness

private theorem normalize_twelve (c : Coloring 12) :
    ∃ i < 6178, ∃ s9 < 256, ∃ s10 < 512, ∃ s11 < 1024, ∃ s12 < 2048,
      Relabels c (packedColoring 12
        (appendMask 55 (appendMask 45 (appendMask 36 (appendMask 28 (catalog8 i) s9) s10) s11)
          s12)) := by
  obtain ⟨i, hi, s9, hs9, s10, hs10, s11, hs11, h11⟩ :=
    normalize_eleven (c ∘ Sym2.map Fin.castSucc)
  have h9bound : appendMask 28 (catalog8 i) s9 < 2 ^ 36 :=
    YoshidaTen.appendMask_bound (n := 8) (YoshidaTen.catalog_bound i) hs9
  have h10bound : appendMask 36 (appendMask 28 (catalog8 i) s9) s10 < 2 ^ 45 :=
    YoshidaTen.appendMask_bound (n := 9) h9bound hs10
  have h11bound :
      appendMask 45 (appendMask 36 (appendMask 28 (catalog8 i) s9) s10) s11 < 2 ^ 55 :=
    YoshidaTen.appendMask_bound (n := 10) h10bound hs11
  obtain ⟨s12, hs12, h12⟩ :=
    YoshidaTen.normalize_extension (YoshidaEleven.edgePartition 11) h11bound h11
  exact ⟨i, hi, s9, hs9, s10, hs10, s11, hs11, s12, hs12, h12⟩

/-- A depth-four cover over the order-eight catalog forces a chain in every order-twelve coloring. -/
theorem forces_twelve_of_prefixes {t : Nat} {E : Edges t}
    (hne : ∀ i, (E i).1 ≠ (E i).2)
    (covered : ∀ i < 6178, AllExtensions (HasWitness E) 8 (catalog8 i) 4) :
    TargetForces (graph E hne) 12 := by
  classical
  intro R
  obtain ⟨i, hi, s9, hs9, s10, hs10, s11, hs11, s12, hs12, relabel⟩ :=
    normalize_twelve (edgeColoring R)
  obtain ⟨row, hrow⟩ := covered i hi s9 hs9 s10 hs10 s11 hs11 s12 hs12
  obtain ⟨_, zeroRow⟩ := covered i hi 0 (by decide) 0 (by decide) 0 (by decide) 0 (by decide)
  exact checkWitness_sound E hne (edge_injective_of_checkWitness zeroRow) R hrow relabel

set_option linter.style.longLine.maxLineLength 106

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve
