/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Catalog03
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Checked.catalogWitness_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Catalog03.CatalogRange4672To4800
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

private theorem CatalogBlock4608 : ∀ i, 4608 ≤ i → i < 4672 → checkCatalogAt i = true :=
  checkBlock_sound (start := 4608) (count := 64) rfl

private theorem CatalogBlock4672 : ∀ i, 4672 ≤ i → i < 4736 → checkCatalogAt i = true :=
  checkBlock_sound (start := 4672) (count := 64) rfl

private theorem CatalogBlock4736 : ∀ i, 4736 ≤ i → i < 4800 → checkCatalogAt i = true :=
  checkBlock_sound (start := 4736) (count := 64) rfl

private theorem CatalogBlock4800 : ∀ i, 4800 ≤ i → i < 4864 → checkCatalogAt i = true :=
  checkBlock_sound (start := 4800) (count := 64) rfl

private theorem CatalogBlock4864 : ∀ i, 4864 ≤ i → i < 4928 → checkCatalogAt i = true :=
  checkBlock_sound (start := 4864) (count := 64) rfl

private theorem CatalogBlock4928 : ∀ i, 4928 ≤ i → i < 4992 → checkCatalogAt i = true :=
  checkBlock_sound (start := 4928) (count := 64) rfl

private theorem CatalogBlock4992 : ∀ i, 4992 ≤ i → i < 5056 → checkCatalogAt i = true :=
  checkBlock_sound (start := 4992) (count := 64) rfl

private theorem CatalogBlock5056 : ∀ i, 5056 ≤ i → i < 5120 → checkCatalogAt i = true :=
  checkBlock_sound (start := 5056) (count := 64) rfl

private theorem CatalogBlock5120 : ∀ i, 5120 ≤ i → i < 5184 → checkCatalogAt i = true :=
  checkBlock_sound (start := 5120) (count := 64) rfl

private theorem CatalogBlock5184 : ∀ i, 5184 ≤ i → i < 5248 → checkCatalogAt i = true :=
  checkBlock_sound (start := 5184) (count := 64) rfl

private theorem CatalogBlock5248 : ∀ i, 5248 ≤ i → i < 5312 → checkCatalogAt i = true :=
  checkBlock_sound (start := 5248) (count := 64) rfl

private theorem CatalogBlock5312 : ∀ i, 5312 ≤ i → i < 5376 → checkCatalogAt i = true :=
  checkBlock_sound (start := 5312) (count := 64) rfl

private theorem CatalogBlock5376 : ∀ i, 5376 ≤ i → i < 5440 → checkCatalogAt i = true :=
  checkBlock_sound (start := 5376) (count := 64) rfl

private theorem CatalogBlock5440 : ∀ i, 5440 ≤ i → i < 5504 → checkCatalogAt i = true :=
  checkBlock_sound (start := 5440) (count := 64) rfl

private theorem CatalogBlock5504 : ∀ i, 5504 ≤ i → i < 5568 → checkCatalogAt i = true :=
  checkBlock_sound (start := 5504) (count := 64) rfl

private theorem CatalogBlock5568 : ∀ i, 5568 ≤ i → i < 5632 → checkCatalogAt i = true :=
  checkBlock_sound (start := 5568) (count := 64) rfl

private theorem CatalogBlock5632 : ∀ i, 5632 ≤ i → i < 5696 → checkCatalogAt i = true :=
  checkBlock_sound (start := 5632) (count := 64) rfl

private theorem CatalogBlock5696 : ∀ i, 5696 ≤ i → i < 5760 → checkCatalogAt i = true :=
  checkBlock_sound (start := 5696) (count := 64) rfl

private theorem CatalogBlock5760 : ∀ i, 5760 ≤ i → i < 5824 → checkCatalogAt i = true :=
  checkBlock_sound (start := 5760) (count := 64) rfl

private theorem CatalogBlock5824 : ∀ i, 5824 ≤ i → i < 5888 → checkCatalogAt i = true :=
  checkBlock_sound (start := 5824) (count := 64) rfl

private theorem CatalogBlock5888 : ∀ i, 5888 ≤ i → i < 5952 → checkCatalogAt i = true :=
  checkBlock_sound (start := 5888) (count := 64) rfl

private theorem CatalogBlock5952 : ∀ i, 5952 ≤ i → i < 6016 → checkCatalogAt i = true :=
  checkBlock_sound (start := 5952) (count := 64) rfl

private theorem CatalogBlock6016 : ∀ i, 6016 ≤ i → i < 6080 → checkCatalogAt i = true :=
  checkBlock_sound (start := 6016) (count := 64) rfl

private theorem CatalogBlock6080 : ∀ i, 6080 ≤ i → i < 6144 → checkCatalogAt i = true :=
  checkBlock_sound (start := 6080) (count := 64) rfl

theorem CatalogRange4672To4800 : ∀ i, 4672 ≤ i → i < 4800 → checkCatalogAt i = true :=
  replay_split CatalogBlock4672 CatalogBlock4736

theorem CatalogRange4608To4800 : ∀ i, 4608 ≤ i → i < 4800 → checkCatalogAt i = true :=
  replay_split CatalogBlock4608 CatalogRange4672To4800

theorem CatalogRange4864To4992 : ∀ i, 4864 ≤ i → i < 4992 → checkCatalogAt i = true :=
  replay_split CatalogBlock4864 CatalogBlock4928

theorem CatalogRange4800To4992 : ∀ i, 4800 ≤ i → i < 4992 → checkCatalogAt i = true :=
  replay_split CatalogBlock4800 CatalogRange4864To4992

theorem CatalogRange4608To4992 : ∀ i, 4608 ≤ i → i < 4992 → checkCatalogAt i = true :=
  replay_split CatalogRange4608To4800 CatalogRange4800To4992

theorem CatalogRange5056To5184 : ∀ i, 5056 ≤ i → i < 5184 → checkCatalogAt i = true :=
  replay_split CatalogBlock5056 CatalogBlock5120

theorem CatalogRange4992To5184 : ∀ i, 4992 ≤ i → i < 5184 → checkCatalogAt i = true :=
  replay_split CatalogBlock4992 CatalogRange5056To5184

theorem CatalogRange5248To5376 : ∀ i, 5248 ≤ i → i < 5376 → checkCatalogAt i = true :=
  replay_split CatalogBlock5248 CatalogBlock5312

theorem CatalogRange5184To5376 : ∀ i, 5184 ≤ i → i < 5376 → checkCatalogAt i = true :=
  replay_split CatalogBlock5184 CatalogRange5248To5376

theorem CatalogRange4992To5376 : ∀ i, 4992 ≤ i → i < 5376 → checkCatalogAt i = true :=
  replay_split CatalogRange4992To5184 CatalogRange5184To5376

theorem CatalogRange4608To5376 : ∀ i, 4608 ≤ i → i < 5376 → checkCatalogAt i = true :=
  replay_split CatalogRange4608To4992 CatalogRange4992To5376

theorem CatalogRange5440To5568 : ∀ i, 5440 ≤ i → i < 5568 → checkCatalogAt i = true :=
  replay_split CatalogBlock5440 CatalogBlock5504

theorem CatalogRange5376To5568 : ∀ i, 5376 ≤ i → i < 5568 → checkCatalogAt i = true :=
  replay_split CatalogBlock5376 CatalogRange5440To5568

theorem CatalogRange5632To5760 : ∀ i, 5632 ≤ i → i < 5760 → checkCatalogAt i = true :=
  replay_split CatalogBlock5632 CatalogBlock5696

theorem CatalogRange5568To5760 : ∀ i, 5568 ≤ i → i < 5760 → checkCatalogAt i = true :=
  replay_split CatalogBlock5568 CatalogRange5632To5760

theorem CatalogRange5376To5760 : ∀ i, 5376 ≤ i → i < 5760 → checkCatalogAt i = true :=
  replay_split CatalogRange5376To5568 CatalogRange5568To5760

theorem CatalogRange5824To5952 : ∀ i, 5824 ≤ i → i < 5952 → checkCatalogAt i = true :=
  replay_split CatalogBlock5824 CatalogBlock5888

theorem CatalogRange5760To5952 : ∀ i, 5760 ≤ i → i < 5952 → checkCatalogAt i = true :=
  replay_split CatalogBlock5760 CatalogRange5824To5952

theorem CatalogRange6016To6144 : ∀ i, 6016 ≤ i → i < 6144 → checkCatalogAt i = true :=
  replay_split CatalogBlock6016 CatalogBlock6080

theorem CatalogRange5952To6144 : ∀ i, 5952 ≤ i → i < 6144 → checkCatalogAt i = true :=
  replay_split CatalogBlock5952 CatalogRange6016To6144

theorem CatalogRange5760To6144 : ∀ i, 5760 ≤ i → i < 6144 → checkCatalogAt i = true :=
  replay_split CatalogRange5760To5952 CatalogRange5952To6144

theorem CatalogRange5376To6144 : ∀ i, 5376 ≤ i → i < 6144 → checkCatalogAt i = true :=
  replay_split CatalogRange5376To5760 CatalogRange5760To6144

theorem CatalogShard3 : ∀ i, 4608 ≤ i → i < 6144 → checkCatalogAt i = true :=
  replay_split CatalogRange4608To5376 CatalogRange5376To6144

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 220

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo
