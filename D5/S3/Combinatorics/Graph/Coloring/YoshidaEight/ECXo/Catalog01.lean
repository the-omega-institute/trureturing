/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Catalog01
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Checked.catalogWitness_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Catalog01.CatalogRange1600To1728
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

private theorem CatalogBlock1536 : ∀ i, 1536 ≤ i → i < 1600 → checkCatalogAt i = true :=
  checkBlock_sound (start := 1536) (count := 64) rfl

private theorem CatalogBlock1600 : ∀ i, 1600 ≤ i → i < 1664 → checkCatalogAt i = true :=
  checkBlock_sound (start := 1600) (count := 64) rfl

private theorem CatalogBlock1664 : ∀ i, 1664 ≤ i → i < 1728 → checkCatalogAt i = true :=
  checkBlock_sound (start := 1664) (count := 64) rfl

private theorem CatalogBlock1728 : ∀ i, 1728 ≤ i → i < 1792 → checkCatalogAt i = true :=
  checkBlock_sound (start := 1728) (count := 64) rfl

private theorem CatalogBlock1792 : ∀ i, 1792 ≤ i → i < 1856 → checkCatalogAt i = true :=
  checkBlock_sound (start := 1792) (count := 64) rfl

private theorem CatalogBlock1856 : ∀ i, 1856 ≤ i → i < 1920 → checkCatalogAt i = true :=
  checkBlock_sound (start := 1856) (count := 64) rfl

private theorem CatalogBlock1920 : ∀ i, 1920 ≤ i → i < 1984 → checkCatalogAt i = true :=
  checkBlock_sound (start := 1920) (count := 64) rfl

private theorem CatalogBlock1984 : ∀ i, 1984 ≤ i → i < 2048 → checkCatalogAt i = true :=
  checkBlock_sound (start := 1984) (count := 64) rfl

private theorem CatalogBlock2048 : ∀ i, 2048 ≤ i → i < 2112 → checkCatalogAt i = true :=
  checkBlock_sound (start := 2048) (count := 64) rfl

private theorem CatalogBlock2112 : ∀ i, 2112 ≤ i → i < 2176 → checkCatalogAt i = true :=
  checkBlock_sound (start := 2112) (count := 64) rfl

private theorem CatalogBlock2176 : ∀ i, 2176 ≤ i → i < 2240 → checkCatalogAt i = true :=
  checkBlock_sound (start := 2176) (count := 64) rfl

private theorem CatalogBlock2240 : ∀ i, 2240 ≤ i → i < 2304 → checkCatalogAt i = true :=
  checkBlock_sound (start := 2240) (count := 64) rfl

private theorem CatalogBlock2304 : ∀ i, 2304 ≤ i → i < 2368 → checkCatalogAt i = true :=
  checkBlock_sound (start := 2304) (count := 64) rfl

private theorem CatalogBlock2368 : ∀ i, 2368 ≤ i → i < 2432 → checkCatalogAt i = true :=
  checkBlock_sound (start := 2368) (count := 64) rfl

private theorem CatalogBlock2432 : ∀ i, 2432 ≤ i → i < 2496 → checkCatalogAt i = true :=
  checkBlock_sound (start := 2432) (count := 64) rfl

private theorem CatalogBlock2496 : ∀ i, 2496 ≤ i → i < 2560 → checkCatalogAt i = true :=
  checkBlock_sound (start := 2496) (count := 64) rfl

private theorem CatalogBlock2560 : ∀ i, 2560 ≤ i → i < 2624 → checkCatalogAt i = true :=
  checkBlock_sound (start := 2560) (count := 64) rfl

private theorem CatalogBlock2624 : ∀ i, 2624 ≤ i → i < 2688 → checkCatalogAt i = true :=
  checkBlock_sound (start := 2624) (count := 64) rfl

private theorem CatalogBlock2688 : ∀ i, 2688 ≤ i → i < 2752 → checkCatalogAt i = true :=
  checkBlock_sound (start := 2688) (count := 64) rfl

private theorem CatalogBlock2752 : ∀ i, 2752 ≤ i → i < 2816 → checkCatalogAt i = true :=
  checkBlock_sound (start := 2752) (count := 64) rfl

private theorem CatalogBlock2816 : ∀ i, 2816 ≤ i → i < 2880 → checkCatalogAt i = true :=
  checkBlock_sound (start := 2816) (count := 64) rfl

private theorem CatalogBlock2880 : ∀ i, 2880 ≤ i → i < 2944 → checkCatalogAt i = true :=
  checkBlock_sound (start := 2880) (count := 64) rfl

private theorem CatalogBlock2944 : ∀ i, 2944 ≤ i → i < 3008 → checkCatalogAt i = true :=
  checkBlock_sound (start := 2944) (count := 64) rfl

private theorem CatalogBlock3008 : ∀ i, 3008 ≤ i → i < 3072 → checkCatalogAt i = true :=
  checkBlock_sound (start := 3008) (count := 64) rfl

theorem CatalogRange1600To1728 : ∀ i, 1600 ≤ i → i < 1728 → checkCatalogAt i = true :=
  replay_split CatalogBlock1600 CatalogBlock1664

theorem CatalogRange1536To1728 : ∀ i, 1536 ≤ i → i < 1728 → checkCatalogAt i = true :=
  replay_split CatalogBlock1536 CatalogRange1600To1728

theorem CatalogRange1792To1920 : ∀ i, 1792 ≤ i → i < 1920 → checkCatalogAt i = true :=
  replay_split CatalogBlock1792 CatalogBlock1856

theorem CatalogRange1728To1920 : ∀ i, 1728 ≤ i → i < 1920 → checkCatalogAt i = true :=
  replay_split CatalogBlock1728 CatalogRange1792To1920

theorem CatalogRange1536To1920 : ∀ i, 1536 ≤ i → i < 1920 → checkCatalogAt i = true :=
  replay_split CatalogRange1536To1728 CatalogRange1728To1920

theorem CatalogRange1984To2112 : ∀ i, 1984 ≤ i → i < 2112 → checkCatalogAt i = true :=
  replay_split CatalogBlock1984 CatalogBlock2048

theorem CatalogRange1920To2112 : ∀ i, 1920 ≤ i → i < 2112 → checkCatalogAt i = true :=
  replay_split CatalogBlock1920 CatalogRange1984To2112

theorem CatalogRange2176To2304 : ∀ i, 2176 ≤ i → i < 2304 → checkCatalogAt i = true :=
  replay_split CatalogBlock2176 CatalogBlock2240

theorem CatalogRange2112To2304 : ∀ i, 2112 ≤ i → i < 2304 → checkCatalogAt i = true :=
  replay_split CatalogBlock2112 CatalogRange2176To2304

theorem CatalogRange1920To2304 : ∀ i, 1920 ≤ i → i < 2304 → checkCatalogAt i = true :=
  replay_split CatalogRange1920To2112 CatalogRange2112To2304

theorem CatalogRange1536To2304 : ∀ i, 1536 ≤ i → i < 2304 → checkCatalogAt i = true :=
  replay_split CatalogRange1536To1920 CatalogRange1920To2304

theorem CatalogRange2368To2496 : ∀ i, 2368 ≤ i → i < 2496 → checkCatalogAt i = true :=
  replay_split CatalogBlock2368 CatalogBlock2432

theorem CatalogRange2304To2496 : ∀ i, 2304 ≤ i → i < 2496 → checkCatalogAt i = true :=
  replay_split CatalogBlock2304 CatalogRange2368To2496

theorem CatalogRange2560To2688 : ∀ i, 2560 ≤ i → i < 2688 → checkCatalogAt i = true :=
  replay_split CatalogBlock2560 CatalogBlock2624

theorem CatalogRange2496To2688 : ∀ i, 2496 ≤ i → i < 2688 → checkCatalogAt i = true :=
  replay_split CatalogBlock2496 CatalogRange2560To2688

theorem CatalogRange2304To2688 : ∀ i, 2304 ≤ i → i < 2688 → checkCatalogAt i = true :=
  replay_split CatalogRange2304To2496 CatalogRange2496To2688

theorem CatalogRange2752To2880 : ∀ i, 2752 ≤ i → i < 2880 → checkCatalogAt i = true :=
  replay_split CatalogBlock2752 CatalogBlock2816

theorem CatalogRange2688To2880 : ∀ i, 2688 ≤ i → i < 2880 → checkCatalogAt i = true :=
  replay_split CatalogBlock2688 CatalogRange2752To2880

theorem CatalogRange2944To3072 : ∀ i, 2944 ≤ i → i < 3072 → checkCatalogAt i = true :=
  replay_split CatalogBlock2944 CatalogBlock3008

theorem CatalogRange2880To3072 : ∀ i, 2880 ≤ i → i < 3072 → checkCatalogAt i = true :=
  replay_split CatalogBlock2880 CatalogRange2944To3072

theorem CatalogRange2688To3072 : ∀ i, 2688 ≤ i → i < 3072 → checkCatalogAt i = true :=
  replay_split CatalogRange2688To2880 CatalogRange2880To3072

theorem CatalogRange2304To3072 : ∀ i, 2304 ≤ i → i < 3072 → checkCatalogAt i = true :=
  replay_split CatalogRange2304To2688 CatalogRange2688To3072

theorem CatalogShard1 : ∀ i, 1536 ≤ i → i < 3072 → checkCatalogAt i = true :=
  replay_split CatalogRange1536To2304 CatalogRange2304To3072

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 220

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo
