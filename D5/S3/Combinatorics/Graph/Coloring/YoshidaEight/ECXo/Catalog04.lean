/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Catalog04
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Checked.catalogWitness_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Catalog04.CatalogShard4
   digest: Replay a range of catalog assignments for ECXo. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo.Data

/-! Replay a range of catalog assignments for ECXo. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness YoshidaChainProjection

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 8192

private theorem CatalogBlock6144 : ∀ i, 6144 ≤ i → i < 6178 → checkCatalogAt i = true :=
  checkBlock_sound (start := 6144) (count := 34) rfl

theorem CatalogShard4 : ∀ i, 6144 ≤ i → i < 6178 → checkCatalogAt i = true := CatalogBlock6144

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 211

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo
