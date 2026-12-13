/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Catalog00
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Checked.catalogWitness_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Catalog00.CatalogRange64To192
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

private theorem CatalogBlock0 : ∀ i, 0 ≤ i → i < 64 → checkCatalogAt i = true :=
  checkBlock_sound (start := 0) (count := 64) rfl

private theorem CatalogBlock64 : ∀ i, 64 ≤ i → i < 128 → checkCatalogAt i = true :=
  checkBlock_sound (start := 64) (count := 64) rfl

private theorem CatalogBlock128 : ∀ i, 128 ≤ i → i < 192 → checkCatalogAt i = true :=
  checkBlock_sound (start := 128) (count := 64) rfl

private theorem CatalogBlock192 : ∀ i, 192 ≤ i → i < 256 → checkCatalogAt i = true :=
  checkBlock_sound (start := 192) (count := 64) rfl

private theorem CatalogBlock256 : ∀ i, 256 ≤ i → i < 320 → checkCatalogAt i = true :=
  checkBlock_sound (start := 256) (count := 64) rfl

private theorem CatalogBlock320 : ∀ i, 320 ≤ i → i < 384 → checkCatalogAt i = true :=
  checkBlock_sound (start := 320) (count := 64) rfl

private theorem CatalogBlock384 : ∀ i, 384 ≤ i → i < 448 → checkCatalogAt i = true :=
  checkBlock_sound (start := 384) (count := 64) rfl

private theorem CatalogBlock448 : ∀ i, 448 ≤ i → i < 512 → checkCatalogAt i = true :=
  checkBlock_sound (start := 448) (count := 64) rfl

private theorem CatalogBlock512 : ∀ i, 512 ≤ i → i < 576 → checkCatalogAt i = true :=
  checkBlock_sound (start := 512) (count := 64) rfl

private theorem CatalogBlock576 : ∀ i, 576 ≤ i → i < 640 → checkCatalogAt i = true :=
  checkBlock_sound (start := 576) (count := 64) rfl

private theorem CatalogBlock640 : ∀ i, 640 ≤ i → i < 704 → checkCatalogAt i = true :=
  checkBlock_sound (start := 640) (count := 64) rfl

private theorem CatalogBlock704 : ∀ i, 704 ≤ i → i < 768 → checkCatalogAt i = true :=
  checkBlock_sound (start := 704) (count := 64) rfl

private theorem CatalogBlock768 : ∀ i, 768 ≤ i → i < 832 → checkCatalogAt i = true :=
  checkBlock_sound (start := 768) (count := 64) rfl

private theorem CatalogBlock832 : ∀ i, 832 ≤ i → i < 896 → checkCatalogAt i = true :=
  checkBlock_sound (start := 832) (count := 64) rfl

private theorem CatalogBlock896 : ∀ i, 896 ≤ i → i < 960 → checkCatalogAt i = true :=
  checkBlock_sound (start := 896) (count := 64) rfl

private theorem CatalogBlock960 : ∀ i, 960 ≤ i → i < 1024 → checkCatalogAt i = true :=
  checkBlock_sound (start := 960) (count := 64) rfl

private theorem CatalogBlock1024 : ∀ i, 1024 ≤ i → i < 1088 → checkCatalogAt i = true :=
  checkBlock_sound (start := 1024) (count := 64) rfl

private theorem CatalogBlock1088 : ∀ i, 1088 ≤ i → i < 1152 → checkCatalogAt i = true :=
  checkBlock_sound (start := 1088) (count := 64) rfl

private theorem CatalogBlock1152 : ∀ i, 1152 ≤ i → i < 1216 → checkCatalogAt i = true :=
  checkBlock_sound (start := 1152) (count := 64) rfl

private theorem CatalogBlock1216 : ∀ i, 1216 ≤ i → i < 1280 → checkCatalogAt i = true :=
  checkBlock_sound (start := 1216) (count := 64) rfl

private theorem CatalogBlock1280 : ∀ i, 1280 ≤ i → i < 1344 → checkCatalogAt i = true :=
  checkBlock_sound (start := 1280) (count := 64) rfl

private theorem CatalogBlock1344 : ∀ i, 1344 ≤ i → i < 1408 → checkCatalogAt i = true :=
  checkBlock_sound (start := 1344) (count := 64) rfl

private theorem CatalogBlock1408 : ∀ i, 1408 ≤ i → i < 1472 → checkCatalogAt i = true :=
  checkBlock_sound (start := 1408) (count := 64) rfl

private theorem CatalogBlock1472 : ∀ i, 1472 ≤ i → i < 1536 → checkCatalogAt i = true :=
  checkBlock_sound (start := 1472) (count := 64) rfl

theorem CatalogRange64To192 : ∀ i, 64 ≤ i → i < 192 → checkCatalogAt i = true :=
  replay_split CatalogBlock64 CatalogBlock128

theorem CatalogRange0To192 : ∀ i, 0 ≤ i → i < 192 → checkCatalogAt i = true :=
  replay_split CatalogBlock0 CatalogRange64To192

theorem CatalogRange256To384 : ∀ i, 256 ≤ i → i < 384 → checkCatalogAt i = true :=
  replay_split CatalogBlock256 CatalogBlock320

theorem CatalogRange192To384 : ∀ i, 192 ≤ i → i < 384 → checkCatalogAt i = true :=
  replay_split CatalogBlock192 CatalogRange256To384

theorem CatalogRange0To384 : ∀ i, 0 ≤ i → i < 384 → checkCatalogAt i = true :=
  replay_split CatalogRange0To192 CatalogRange192To384

theorem CatalogRange448To576 : ∀ i, 448 ≤ i → i < 576 → checkCatalogAt i = true :=
  replay_split CatalogBlock448 CatalogBlock512

theorem CatalogRange384To576 : ∀ i, 384 ≤ i → i < 576 → checkCatalogAt i = true :=
  replay_split CatalogBlock384 CatalogRange448To576

theorem CatalogRange640To768 : ∀ i, 640 ≤ i → i < 768 → checkCatalogAt i = true :=
  replay_split CatalogBlock640 CatalogBlock704

theorem CatalogRange576To768 : ∀ i, 576 ≤ i → i < 768 → checkCatalogAt i = true :=
  replay_split CatalogBlock576 CatalogRange640To768

theorem CatalogRange384To768 : ∀ i, 384 ≤ i → i < 768 → checkCatalogAt i = true :=
  replay_split CatalogRange384To576 CatalogRange576To768

theorem CatalogRange0To768 : ∀ i, 0 ≤ i → i < 768 → checkCatalogAt i = true :=
  replay_split CatalogRange0To384 CatalogRange384To768

theorem CatalogRange832To960 : ∀ i, 832 ≤ i → i < 960 → checkCatalogAt i = true :=
  replay_split CatalogBlock832 CatalogBlock896

theorem CatalogRange768To960 : ∀ i, 768 ≤ i → i < 960 → checkCatalogAt i = true :=
  replay_split CatalogBlock768 CatalogRange832To960

theorem CatalogRange1024To1152 : ∀ i, 1024 ≤ i → i < 1152 → checkCatalogAt i = true :=
  replay_split CatalogBlock1024 CatalogBlock1088

theorem CatalogRange960To1152 : ∀ i, 960 ≤ i → i < 1152 → checkCatalogAt i = true :=
  replay_split CatalogBlock960 CatalogRange1024To1152

theorem CatalogRange768To1152 : ∀ i, 768 ≤ i → i < 1152 → checkCatalogAt i = true :=
  replay_split CatalogRange768To960 CatalogRange960To1152

theorem CatalogRange1216To1344 : ∀ i, 1216 ≤ i → i < 1344 → checkCatalogAt i = true :=
  replay_split CatalogBlock1216 CatalogBlock1280

theorem CatalogRange1152To1344 : ∀ i, 1152 ≤ i → i < 1344 → checkCatalogAt i = true :=
  replay_split CatalogBlock1152 CatalogRange1216To1344

theorem CatalogRange1408To1536 : ∀ i, 1408 ≤ i → i < 1536 → checkCatalogAt i = true :=
  replay_split CatalogBlock1408 CatalogBlock1472

theorem CatalogRange1344To1536 : ∀ i, 1344 ≤ i → i < 1536 → checkCatalogAt i = true :=
  replay_split CatalogBlock1344 CatalogRange1408To1536

theorem CatalogRange1152To1536 : ∀ i, 1152 ≤ i → i < 1536 → checkCatalogAt i = true :=
  replay_split CatalogRange1152To1344 CatalogRange1344To1536

theorem CatalogRange768To1536 : ∀ i, 768 ≤ i → i < 1536 → checkCatalogAt i = true :=
  replay_split CatalogRange768To1152 CatalogRange1152To1536

theorem CatalogShard0 : ∀ i, 0 ≤ i → i < 1536 → checkCatalogAt i = true :=
  replay_split CatalogRange0To768 CatalogRange768To1536

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 217

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo
