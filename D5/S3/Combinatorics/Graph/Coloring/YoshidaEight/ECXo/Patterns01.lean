/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Patterns01
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Checked.catalogWitness_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Patterns01.PatternsRange288To306
   digest: Replay a range of distinct chain patterns for ECXo. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo.Data

/-! Replay a range of distinct chain patterns for ECXo. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness YoshidaChainProjection

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 8192

private theorem PatternsBlock288 : ∀ i, 288 ≤ i → i < 297 → checkPatternAt i = true :=
  checkBlock_sound (start := 288) (count := 9) rfl

private theorem PatternsBlock297 : ∀ i, 297 ≤ i → i < 306 → checkPatternAt i = true :=
  checkBlock_sound (start := 297) (count := 9) rfl

private theorem PatternsBlock306 : ∀ i, 306 ≤ i → i < 315 → checkPatternAt i = true :=
  checkBlock_sound (start := 306) (count := 9) rfl

private theorem PatternsBlock315 : ∀ i, 315 ≤ i → i < 324 → checkPatternAt i = true :=
  checkBlock_sound (start := 315) (count := 9) rfl

private theorem PatternsBlock324 : ∀ i, 324 ≤ i → i < 333 → checkPatternAt i = true :=
  checkBlock_sound (start := 324) (count := 9) rfl

private theorem PatternsBlock333 : ∀ i, 333 ≤ i → i < 342 → checkPatternAt i = true :=
  checkBlock_sound (start := 333) (count := 9) rfl

private theorem PatternsBlock342 : ∀ i, 342 ≤ i → i < 351 → checkPatternAt i = true :=
  checkBlock_sound (start := 342) (count := 9) rfl

private theorem PatternsBlock351 : ∀ i, 351 ≤ i → i < 360 → checkPatternAt i = true :=
  checkBlock_sound (start := 351) (count := 9) rfl

private theorem PatternsBlock360 : ∀ i, 360 ≤ i → i < 369 → checkPatternAt i = true :=
  checkBlock_sound (start := 360) (count := 9) rfl

private theorem PatternsBlock369 : ∀ i, 369 ≤ i → i < 378 → checkPatternAt i = true :=
  checkBlock_sound (start := 369) (count := 9) rfl

private theorem PatternsBlock378 : ∀ i, 378 ≤ i → i < 387 → checkPatternAt i = true :=
  checkBlock_sound (start := 378) (count := 9) rfl

private theorem PatternsBlock387 : ∀ i, 387 ≤ i → i < 396 → checkPatternAt i = true :=
  checkBlock_sound (start := 387) (count := 9) rfl

private theorem PatternsBlock396 : ∀ i, 396 ≤ i → i < 405 → checkPatternAt i = true :=
  checkBlock_sound (start := 396) (count := 9) rfl

private theorem PatternsBlock405 : ∀ i, 405 ≤ i → i < 414 → checkPatternAt i = true :=
  checkBlock_sound (start := 405) (count := 9) rfl

private theorem PatternsBlock414 : ∀ i, 414 ≤ i → i < 423 → checkPatternAt i = true :=
  checkBlock_sound (start := 414) (count := 9) rfl

private theorem PatternsBlock423 : ∀ i, 423 ≤ i → i < 432 → checkPatternAt i = true :=
  checkBlock_sound (start := 423) (count := 9) rfl

private theorem PatternsBlock432 : ∀ i, 432 ≤ i → i < 441 → checkPatternAt i = true :=
  checkBlock_sound (start := 432) (count := 9) rfl

private theorem PatternsBlock441 : ∀ i, 441 ≤ i → i < 450 → checkPatternAt i = true :=
  checkBlock_sound (start := 441) (count := 9) rfl

private theorem PatternsBlock450 : ∀ i, 450 ≤ i → i < 459 → checkPatternAt i = true :=
  checkBlock_sound (start := 450) (count := 9) rfl

private theorem PatternsBlock459 : ∀ i, 459 ≤ i → i < 468 → checkPatternAt i = true :=
  checkBlock_sound (start := 459) (count := 9) rfl

private theorem PatternsBlock468 : ∀ i, 468 ≤ i → i < 477 → checkPatternAt i = true :=
  checkBlock_sound (start := 468) (count := 9) rfl

private theorem PatternsBlock477 : ∀ i, 477 ≤ i → i < 486 → checkPatternAt i = true :=
  checkBlock_sound (start := 477) (count := 9) rfl

private theorem PatternsBlock486 : ∀ i, 486 ≤ i → i < 495 → checkPatternAt i = true :=
  checkBlock_sound (start := 486) (count := 9) rfl

private theorem PatternsBlock495 : ∀ i, 495 ≤ i → i < 504 → checkPatternAt i = true :=
  checkBlock_sound (start := 495) (count := 9) rfl

private theorem PatternsBlock504 : ∀ i, 504 ≤ i → i < 513 → checkPatternAt i = true :=
  checkBlock_sound (start := 504) (count := 9) rfl

private theorem PatternsBlock513 : ∀ i, 513 ≤ i → i < 522 → checkPatternAt i = true :=
  checkBlock_sound (start := 513) (count := 9) rfl

private theorem PatternsBlock522 : ∀ i, 522 ≤ i → i < 531 → checkPatternAt i = true :=
  checkBlock_sound (start := 522) (count := 9) rfl

private theorem PatternsBlock531 : ∀ i, 531 ≤ i → i < 540 → checkPatternAt i = true :=
  checkBlock_sound (start := 531) (count := 9) rfl

private theorem PatternsBlock540 : ∀ i, 540 ≤ i → i < 549 → checkPatternAt i = true :=
  checkBlock_sound (start := 540) (count := 9) rfl

private theorem PatternsBlock549 : ∀ i, 549 ≤ i → i < 558 → checkPatternAt i = true :=
  checkBlock_sound (start := 549) (count := 9) rfl

private theorem PatternsBlock558 : ∀ i, 558 ≤ i → i < 567 → checkPatternAt i = true :=
  checkBlock_sound (start := 558) (count := 9) rfl

private theorem PatternsBlock567 : ∀ i, 567 ≤ i → i < 576 → checkPatternAt i = true :=
  checkBlock_sound (start := 567) (count := 9) rfl

theorem PatternsRange288To306 : ∀ i, 288 ≤ i → i < 306 → checkPatternAt i = true :=
  replay_split PatternsBlock288 PatternsBlock297

theorem PatternsRange306To324 : ∀ i, 306 ≤ i → i < 324 → checkPatternAt i = true :=
  replay_split PatternsBlock306 PatternsBlock315

theorem PatternsRange288To324 : ∀ i, 288 ≤ i → i < 324 → checkPatternAt i = true :=
  replay_split PatternsRange288To306 PatternsRange306To324

theorem PatternsRange324To342 : ∀ i, 324 ≤ i → i < 342 → checkPatternAt i = true :=
  replay_split PatternsBlock324 PatternsBlock333

theorem PatternsRange342To360 : ∀ i, 342 ≤ i → i < 360 → checkPatternAt i = true :=
  replay_split PatternsBlock342 PatternsBlock351

theorem PatternsRange324To360 : ∀ i, 324 ≤ i → i < 360 → checkPatternAt i = true :=
  replay_split PatternsRange324To342 PatternsRange342To360

theorem PatternsRange288To360 : ∀ i, 288 ≤ i → i < 360 → checkPatternAt i = true :=
  replay_split PatternsRange288To324 PatternsRange324To360

theorem PatternsRange360To378 : ∀ i, 360 ≤ i → i < 378 → checkPatternAt i = true :=
  replay_split PatternsBlock360 PatternsBlock369

theorem PatternsRange378To396 : ∀ i, 378 ≤ i → i < 396 → checkPatternAt i = true :=
  replay_split PatternsBlock378 PatternsBlock387

theorem PatternsRange360To396 : ∀ i, 360 ≤ i → i < 396 → checkPatternAt i = true :=
  replay_split PatternsRange360To378 PatternsRange378To396

theorem PatternsRange396To414 : ∀ i, 396 ≤ i → i < 414 → checkPatternAt i = true :=
  replay_split PatternsBlock396 PatternsBlock405

theorem PatternsRange414To432 : ∀ i, 414 ≤ i → i < 432 → checkPatternAt i = true :=
  replay_split PatternsBlock414 PatternsBlock423

theorem PatternsRange396To432 : ∀ i, 396 ≤ i → i < 432 → checkPatternAt i = true :=
  replay_split PatternsRange396To414 PatternsRange414To432

theorem PatternsRange360To432 : ∀ i, 360 ≤ i → i < 432 → checkPatternAt i = true :=
  replay_split PatternsRange360To396 PatternsRange396To432

theorem PatternsRange288To432 : ∀ i, 288 ≤ i → i < 432 → checkPatternAt i = true :=
  replay_split PatternsRange288To360 PatternsRange360To432

theorem PatternsRange432To450 : ∀ i, 432 ≤ i → i < 450 → checkPatternAt i = true :=
  replay_split PatternsBlock432 PatternsBlock441

theorem PatternsRange450To468 : ∀ i, 450 ≤ i → i < 468 → checkPatternAt i = true :=
  replay_split PatternsBlock450 PatternsBlock459

theorem PatternsRange432To468 : ∀ i, 432 ≤ i → i < 468 → checkPatternAt i = true :=
  replay_split PatternsRange432To450 PatternsRange450To468

theorem PatternsRange468To486 : ∀ i, 468 ≤ i → i < 486 → checkPatternAt i = true :=
  replay_split PatternsBlock468 PatternsBlock477

theorem PatternsRange486To504 : ∀ i, 486 ≤ i → i < 504 → checkPatternAt i = true :=
  replay_split PatternsBlock486 PatternsBlock495

theorem PatternsRange468To504 : ∀ i, 468 ≤ i → i < 504 → checkPatternAt i = true :=
  replay_split PatternsRange468To486 PatternsRange486To504

theorem PatternsRange432To504 : ∀ i, 432 ≤ i → i < 504 → checkPatternAt i = true :=
  replay_split PatternsRange432To468 PatternsRange468To504

theorem PatternsRange504To522 : ∀ i, 504 ≤ i → i < 522 → checkPatternAt i = true :=
  replay_split PatternsBlock504 PatternsBlock513

theorem PatternsRange522To540 : ∀ i, 522 ≤ i → i < 540 → checkPatternAt i = true :=
  replay_split PatternsBlock522 PatternsBlock531

theorem PatternsRange504To540 : ∀ i, 504 ≤ i → i < 540 → checkPatternAt i = true :=
  replay_split PatternsRange504To522 PatternsRange522To540

theorem PatternsRange540To558 : ∀ i, 540 ≤ i → i < 558 → checkPatternAt i = true :=
  replay_split PatternsBlock540 PatternsBlock549

theorem PatternsRange558To576 : ∀ i, 558 ≤ i → i < 576 → checkPatternAt i = true :=
  replay_split PatternsBlock558 PatternsBlock567

theorem PatternsRange540To576 : ∀ i, 540 ≤ i → i < 576 → checkPatternAt i = true :=
  replay_split PatternsRange540To558 PatternsRange558To576

theorem PatternsRange504To576 : ∀ i, 504 ≤ i → i < 576 → checkPatternAt i = true :=
  replay_split PatternsRange504To540 PatternsRange540To576

theorem PatternsRange432To576 : ∀ i, 432 ≤ i → i < 576 → checkPatternAt i = true :=
  replay_split PatternsRange432To504 PatternsRange504To576

theorem PatternsShard1 : ∀ i, 288 ≤ i → i < 576 → checkPatternAt i = true :=
  replay_split PatternsRange288To432 PatternsRange432To576

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 220

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo
