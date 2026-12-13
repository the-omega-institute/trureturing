/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Catalog02
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Checked.catalogWitness_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Catalog02.CatalogRange3136To3264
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

private theorem CatalogBlock3072 : ∀ i, 3072 ≤ i → i < 3136 → checkCatalogAt i = true :=
  checkBlock_sound (start := 3072) (count := 64) rfl

private theorem CatalogBlock3136 : ∀ i, 3136 ≤ i → i < 3200 → checkCatalogAt i = true :=
  checkBlock_sound (start := 3136) (count := 64) rfl

private theorem CatalogBlock3200 : ∀ i, 3200 ≤ i → i < 3264 → checkCatalogAt i = true :=
  checkBlock_sound (start := 3200) (count := 64) rfl

private theorem CatalogBlock3264 : ∀ i, 3264 ≤ i → i < 3328 → checkCatalogAt i = true :=
  checkBlock_sound (start := 3264) (count := 64) rfl

private theorem CatalogBlock3328 : ∀ i, 3328 ≤ i → i < 3392 → checkCatalogAt i = true :=
  checkBlock_sound (start := 3328) (count := 64) rfl

private theorem CatalogBlock3392 : ∀ i, 3392 ≤ i → i < 3456 → checkCatalogAt i = true :=
  checkBlock_sound (start := 3392) (count := 64) rfl

private theorem CatalogBlock3456 : ∀ i, 3456 ≤ i → i < 3520 → checkCatalogAt i = true :=
  checkBlock_sound (start := 3456) (count := 64) rfl

private theorem CatalogBlock3520 : ∀ i, 3520 ≤ i → i < 3584 → checkCatalogAt i = true :=
  checkBlock_sound (start := 3520) (count := 64) rfl

private theorem CatalogBlock3584 : ∀ i, 3584 ≤ i → i < 3648 → checkCatalogAt i = true :=
  checkBlock_sound (start := 3584) (count := 64) rfl

private theorem CatalogBlock3648 : ∀ i, 3648 ≤ i → i < 3712 → checkCatalogAt i = true :=
  checkBlock_sound (start := 3648) (count := 64) rfl

private theorem CatalogBlock3712 : ∀ i, 3712 ≤ i → i < 3776 → checkCatalogAt i = true :=
  checkBlock_sound (start := 3712) (count := 64) rfl

private theorem CatalogBlock3776 : ∀ i, 3776 ≤ i → i < 3840 → checkCatalogAt i = true :=
  checkBlock_sound (start := 3776) (count := 64) rfl

private theorem CatalogBlock3840 : ∀ i, 3840 ≤ i → i < 3904 → checkCatalogAt i = true :=
  checkBlock_sound (start := 3840) (count := 64) rfl

private theorem CatalogBlock3904 : ∀ i, 3904 ≤ i → i < 3968 → checkCatalogAt i = true :=
  checkBlock_sound (start := 3904) (count := 64) rfl

private theorem CatalogBlock3968 : ∀ i, 3968 ≤ i → i < 4032 → checkCatalogAt i = true :=
  checkBlock_sound (start := 3968) (count := 64) rfl

private theorem CatalogBlock4032 : ∀ i, 4032 ≤ i → i < 4096 → checkCatalogAt i = true :=
  checkBlock_sound (start := 4032) (count := 64) rfl

private theorem CatalogBlock4096 : ∀ i, 4096 ≤ i → i < 4160 → checkCatalogAt i = true :=
  checkBlock_sound (start := 4096) (count := 64) rfl

private theorem CatalogBlock4160 : ∀ i, 4160 ≤ i → i < 4224 → checkCatalogAt i = true :=
  checkBlock_sound (start := 4160) (count := 64) rfl

private theorem CatalogBlock4224 : ∀ i, 4224 ≤ i → i < 4288 → checkCatalogAt i = true :=
  checkBlock_sound (start := 4224) (count := 64) rfl

private theorem CatalogBlock4288 : ∀ i, 4288 ≤ i → i < 4352 → checkCatalogAt i = true :=
  checkBlock_sound (start := 4288) (count := 64) rfl

private theorem CatalogBlock4352 : ∀ i, 4352 ≤ i → i < 4416 → checkCatalogAt i = true :=
  checkBlock_sound (start := 4352) (count := 64) rfl

private theorem CatalogBlock4416 : ∀ i, 4416 ≤ i → i < 4480 → checkCatalogAt i = true :=
  checkBlock_sound (start := 4416) (count := 64) rfl

private theorem CatalogBlock4480 : ∀ i, 4480 ≤ i → i < 4544 → checkCatalogAt i = true :=
  checkBlock_sound (start := 4480) (count := 64) rfl

private theorem CatalogBlock4544 : ∀ i, 4544 ≤ i → i < 4608 → checkCatalogAt i = true :=
  checkBlock_sound (start := 4544) (count := 64) rfl

theorem CatalogRange3136To3264 : ∀ i, 3136 ≤ i → i < 3264 → checkCatalogAt i = true :=
  replay_split CatalogBlock3136 CatalogBlock3200

theorem CatalogRange3072To3264 : ∀ i, 3072 ≤ i → i < 3264 → checkCatalogAt i = true :=
  replay_split CatalogBlock3072 CatalogRange3136To3264

theorem CatalogRange3328To3456 : ∀ i, 3328 ≤ i → i < 3456 → checkCatalogAt i = true :=
  replay_split CatalogBlock3328 CatalogBlock3392

theorem CatalogRange3264To3456 : ∀ i, 3264 ≤ i → i < 3456 → checkCatalogAt i = true :=
  replay_split CatalogBlock3264 CatalogRange3328To3456

theorem CatalogRange3072To3456 : ∀ i, 3072 ≤ i → i < 3456 → checkCatalogAt i = true :=
  replay_split CatalogRange3072To3264 CatalogRange3264To3456

theorem CatalogRange3520To3648 : ∀ i, 3520 ≤ i → i < 3648 → checkCatalogAt i = true :=
  replay_split CatalogBlock3520 CatalogBlock3584

theorem CatalogRange3456To3648 : ∀ i, 3456 ≤ i → i < 3648 → checkCatalogAt i = true :=
  replay_split CatalogBlock3456 CatalogRange3520To3648

theorem CatalogRange3712To3840 : ∀ i, 3712 ≤ i → i < 3840 → checkCatalogAt i = true :=
  replay_split CatalogBlock3712 CatalogBlock3776

theorem CatalogRange3648To3840 : ∀ i, 3648 ≤ i → i < 3840 → checkCatalogAt i = true :=
  replay_split CatalogBlock3648 CatalogRange3712To3840

theorem CatalogRange3456To3840 : ∀ i, 3456 ≤ i → i < 3840 → checkCatalogAt i = true :=
  replay_split CatalogRange3456To3648 CatalogRange3648To3840

theorem CatalogRange3072To3840 : ∀ i, 3072 ≤ i → i < 3840 → checkCatalogAt i = true :=
  replay_split CatalogRange3072To3456 CatalogRange3456To3840

theorem CatalogRange3904To4032 : ∀ i, 3904 ≤ i → i < 4032 → checkCatalogAt i = true :=
  replay_split CatalogBlock3904 CatalogBlock3968

theorem CatalogRange3840To4032 : ∀ i, 3840 ≤ i → i < 4032 → checkCatalogAt i = true :=
  replay_split CatalogBlock3840 CatalogRange3904To4032

theorem CatalogRange4096To4224 : ∀ i, 4096 ≤ i → i < 4224 → checkCatalogAt i = true :=
  replay_split CatalogBlock4096 CatalogBlock4160

theorem CatalogRange4032To4224 : ∀ i, 4032 ≤ i → i < 4224 → checkCatalogAt i = true :=
  replay_split CatalogBlock4032 CatalogRange4096To4224

theorem CatalogRange3840To4224 : ∀ i, 3840 ≤ i → i < 4224 → checkCatalogAt i = true :=
  replay_split CatalogRange3840To4032 CatalogRange4032To4224

theorem CatalogRange4288To4416 : ∀ i, 4288 ≤ i → i < 4416 → checkCatalogAt i = true :=
  replay_split CatalogBlock4288 CatalogBlock4352

theorem CatalogRange4224To4416 : ∀ i, 4224 ≤ i → i < 4416 → checkCatalogAt i = true :=
  replay_split CatalogBlock4224 CatalogRange4288To4416

theorem CatalogRange4480To4608 : ∀ i, 4480 ≤ i → i < 4608 → checkCatalogAt i = true :=
  replay_split CatalogBlock4480 CatalogBlock4544

theorem CatalogRange4416To4608 : ∀ i, 4416 ≤ i → i < 4608 → checkCatalogAt i = true :=
  replay_split CatalogBlock4416 CatalogRange4480To4608

theorem CatalogRange4224To4608 : ∀ i, 4224 ≤ i → i < 4608 → checkCatalogAt i = true :=
  replay_split CatalogRange4224To4416 CatalogRange4416To4608

theorem CatalogRange3840To4608 : ∀ i, 3840 ≤ i → i < 4608 → checkCatalogAt i = true :=
  replay_split CatalogRange3840To4224 CatalogRange4224To4608

theorem CatalogShard2 : ∀ i, 3072 ≤ i → i < 4608 → checkCatalogAt i = true :=
  replay_split CatalogRange3072To3840 CatalogRange3840To4608

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 220

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo
