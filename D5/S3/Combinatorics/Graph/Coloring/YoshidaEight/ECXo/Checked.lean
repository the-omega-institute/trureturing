/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Checked
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight.ecxo_exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Checked.catalogWitness_checked
   digest: Prove the chain upper bound of eight for the graph ECXo. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo.Patterns00
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo.Patterns01
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo.Patterns02
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo.Patterns03
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo.Patterns04
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo.Catalog00
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo.Catalog01
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo.Catalog02
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo.Catalog03
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo.Catalog04

/-! Prove the chain upper bound of eight for the graph ECXo. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness YoshidaChainProjection

private theorem PatternsCombined0To576 : ∀ i, 0 ≤ i → i < 576 → checkPatternAt i = true :=
  replay_split PatternsShard0 PatternsShard1

private theorem PatternsCombined864To1166 : ∀ i, 864 ≤ i → i < 1166 → checkPatternAt i = true :=
  replay_split PatternsShard3 PatternsShard4

private theorem PatternsCombined576To1166 : ∀ i, 576 ≤ i → i < 1166 → checkPatternAt i = true :=
  replay_split PatternsShard2 PatternsCombined864To1166

private theorem PatternsCombined0To1166 : ∀ i, 0 ≤ i → i < 1166 → checkPatternAt i = true :=
  replay_split PatternsCombined0To576 PatternsCombined576To1166

private theorem CatalogCombined0To3072 : ∀ i, 0 ≤ i → i < 3072 → checkCatalogAt i = true :=
  replay_split CatalogShard0 CatalogShard1

private theorem CatalogCombined4608To6178 : ∀ i, 4608 ≤ i → i < 6178 → checkCatalogAt i = true :=
  replay_split CatalogShard3 CatalogShard4

private theorem CatalogCombined3072To6178 : ∀ i, 3072 ≤ i → i < 6178 → checkCatalogAt i = true :=
  replay_split CatalogShard2 CatalogCombined4608To6178

private theorem CatalogCombined0To6178 : ∀ i, 0 ≤ i → i < 6178 → checkCatalogAt i = true :=
  replay_split CatalogCombined0To3072 CatalogCombined3072To6178

def witness (i : Nat) : ChainRow 6 8 := decodeChain 3 (pattern (group i)).word

theorem catalogWitness_checked (i : Nat) (hi : i < 6178) :
    checkWitness cEdges (catalog8 i) (witness i) = true :=
  checkCatalogRow_sound (fun g hg => PatternsCombined0To1166 g (Nat.zero_le g) hg)
    (CatalogCombined0To6178 i (Nat.zero_le i) hi)

theorem forces : TargetForces cTarget 8 :=
  forces_of_catalog c_ne c_distinct witness catalogWitness_checked

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 193

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo
