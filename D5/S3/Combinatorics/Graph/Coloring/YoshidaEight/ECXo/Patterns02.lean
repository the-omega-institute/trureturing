/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Patterns02
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Checked.catalogWitness_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Patterns02.PatternsRange576To594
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

private theorem PatternsBlock576 : ∀ i, 576 ≤ i → i < 585 → checkPatternAt i = true :=
  checkBlock_sound (start := 576) (count := 9) rfl

private theorem PatternsBlock585 : ∀ i, 585 ≤ i → i < 594 → checkPatternAt i = true :=
  checkBlock_sound (start := 585) (count := 9) rfl

private theorem PatternsBlock594 : ∀ i, 594 ≤ i → i < 603 → checkPatternAt i = true :=
  checkBlock_sound (start := 594) (count := 9) rfl

private theorem PatternsBlock603 : ∀ i, 603 ≤ i → i < 612 → checkPatternAt i = true :=
  checkBlock_sound (start := 603) (count := 9) rfl

private theorem PatternsBlock612 : ∀ i, 612 ≤ i → i < 621 → checkPatternAt i = true :=
  checkBlock_sound (start := 612) (count := 9) rfl

private theorem PatternsBlock621 : ∀ i, 621 ≤ i → i < 630 → checkPatternAt i = true :=
  checkBlock_sound (start := 621) (count := 9) rfl

private theorem PatternsBlock630 : ∀ i, 630 ≤ i → i < 639 → checkPatternAt i = true :=
  checkBlock_sound (start := 630) (count := 9) rfl

private theorem PatternsBlock639 : ∀ i, 639 ≤ i → i < 648 → checkPatternAt i = true :=
  checkBlock_sound (start := 639) (count := 9) rfl

private theorem PatternsBlock648 : ∀ i, 648 ≤ i → i < 657 → checkPatternAt i = true :=
  checkBlock_sound (start := 648) (count := 9) rfl

private theorem PatternsBlock657 : ∀ i, 657 ≤ i → i < 666 → checkPatternAt i = true :=
  checkBlock_sound (start := 657) (count := 9) rfl

private theorem PatternsBlock666 : ∀ i, 666 ≤ i → i < 675 → checkPatternAt i = true :=
  checkBlock_sound (start := 666) (count := 9) rfl

private theorem PatternsBlock675 : ∀ i, 675 ≤ i → i < 684 → checkPatternAt i = true :=
  checkBlock_sound (start := 675) (count := 9) rfl

private theorem PatternsBlock684 : ∀ i, 684 ≤ i → i < 693 → checkPatternAt i = true :=
  checkBlock_sound (start := 684) (count := 9) rfl

private theorem PatternsBlock693 : ∀ i, 693 ≤ i → i < 702 → checkPatternAt i = true :=
  checkBlock_sound (start := 693) (count := 9) rfl

private theorem PatternsBlock702 : ∀ i, 702 ≤ i → i < 711 → checkPatternAt i = true :=
  checkBlock_sound (start := 702) (count := 9) rfl

private theorem PatternsBlock711 : ∀ i, 711 ≤ i → i < 720 → checkPatternAt i = true :=
  checkBlock_sound (start := 711) (count := 9) rfl

private theorem PatternsBlock720 : ∀ i, 720 ≤ i → i < 729 → checkPatternAt i = true :=
  checkBlock_sound (start := 720) (count := 9) rfl

private theorem PatternsBlock729 : ∀ i, 729 ≤ i → i < 738 → checkPatternAt i = true :=
  checkBlock_sound (start := 729) (count := 9) rfl

private theorem PatternsBlock738 : ∀ i, 738 ≤ i → i < 747 → checkPatternAt i = true :=
  checkBlock_sound (start := 738) (count := 9) rfl

private theorem PatternsBlock747 : ∀ i, 747 ≤ i → i < 756 → checkPatternAt i = true :=
  checkBlock_sound (start := 747) (count := 9) rfl

private theorem PatternsBlock756 : ∀ i, 756 ≤ i → i < 765 → checkPatternAt i = true :=
  checkBlock_sound (start := 756) (count := 9) rfl

private theorem PatternsBlock765 : ∀ i, 765 ≤ i → i < 774 → checkPatternAt i = true :=
  checkBlock_sound (start := 765) (count := 9) rfl

private theorem PatternsBlock774 : ∀ i, 774 ≤ i → i < 783 → checkPatternAt i = true :=
  checkBlock_sound (start := 774) (count := 9) rfl

private theorem PatternsBlock783 : ∀ i, 783 ≤ i → i < 792 → checkPatternAt i = true :=
  checkBlock_sound (start := 783) (count := 9) rfl

private theorem PatternsBlock792 : ∀ i, 792 ≤ i → i < 801 → checkPatternAt i = true :=
  checkBlock_sound (start := 792) (count := 9) rfl

private theorem PatternsBlock801 : ∀ i, 801 ≤ i → i < 810 → checkPatternAt i = true :=
  checkBlock_sound (start := 801) (count := 9) rfl

private theorem PatternsBlock810 : ∀ i, 810 ≤ i → i < 819 → checkPatternAt i = true :=
  checkBlock_sound (start := 810) (count := 9) rfl

private theorem PatternsBlock819 : ∀ i, 819 ≤ i → i < 828 → checkPatternAt i = true :=
  checkBlock_sound (start := 819) (count := 9) rfl

private theorem PatternsBlock828 : ∀ i, 828 ≤ i → i < 837 → checkPatternAt i = true :=
  checkBlock_sound (start := 828) (count := 9) rfl

private theorem PatternsBlock837 : ∀ i, 837 ≤ i → i < 846 → checkPatternAt i = true :=
  checkBlock_sound (start := 837) (count := 9) rfl

private theorem PatternsBlock846 : ∀ i, 846 ≤ i → i < 855 → checkPatternAt i = true :=
  checkBlock_sound (start := 846) (count := 9) rfl

private theorem PatternsBlock855 : ∀ i, 855 ≤ i → i < 864 → checkPatternAt i = true :=
  checkBlock_sound (start := 855) (count := 9) rfl

theorem PatternsRange576To594 : ∀ i, 576 ≤ i → i < 594 → checkPatternAt i = true :=
  replay_split PatternsBlock576 PatternsBlock585

theorem PatternsRange594To612 : ∀ i, 594 ≤ i → i < 612 → checkPatternAt i = true :=
  replay_split PatternsBlock594 PatternsBlock603

theorem PatternsRange576To612 : ∀ i, 576 ≤ i → i < 612 → checkPatternAt i = true :=
  replay_split PatternsRange576To594 PatternsRange594To612

theorem PatternsRange612To630 : ∀ i, 612 ≤ i → i < 630 → checkPatternAt i = true :=
  replay_split PatternsBlock612 PatternsBlock621

theorem PatternsRange630To648 : ∀ i, 630 ≤ i → i < 648 → checkPatternAt i = true :=
  replay_split PatternsBlock630 PatternsBlock639

theorem PatternsRange612To648 : ∀ i, 612 ≤ i → i < 648 → checkPatternAt i = true :=
  replay_split PatternsRange612To630 PatternsRange630To648

theorem PatternsRange576To648 : ∀ i, 576 ≤ i → i < 648 → checkPatternAt i = true :=
  replay_split PatternsRange576To612 PatternsRange612To648

theorem PatternsRange648To666 : ∀ i, 648 ≤ i → i < 666 → checkPatternAt i = true :=
  replay_split PatternsBlock648 PatternsBlock657

theorem PatternsRange666To684 : ∀ i, 666 ≤ i → i < 684 → checkPatternAt i = true :=
  replay_split PatternsBlock666 PatternsBlock675

theorem PatternsRange648To684 : ∀ i, 648 ≤ i → i < 684 → checkPatternAt i = true :=
  replay_split PatternsRange648To666 PatternsRange666To684

theorem PatternsRange684To702 : ∀ i, 684 ≤ i → i < 702 → checkPatternAt i = true :=
  replay_split PatternsBlock684 PatternsBlock693

theorem PatternsRange702To720 : ∀ i, 702 ≤ i → i < 720 → checkPatternAt i = true :=
  replay_split PatternsBlock702 PatternsBlock711

theorem PatternsRange684To720 : ∀ i, 684 ≤ i → i < 720 → checkPatternAt i = true :=
  replay_split PatternsRange684To702 PatternsRange702To720

theorem PatternsRange648To720 : ∀ i, 648 ≤ i → i < 720 → checkPatternAt i = true :=
  replay_split PatternsRange648To684 PatternsRange684To720

theorem PatternsRange576To720 : ∀ i, 576 ≤ i → i < 720 → checkPatternAt i = true :=
  replay_split PatternsRange576To648 PatternsRange648To720

theorem PatternsRange720To738 : ∀ i, 720 ≤ i → i < 738 → checkPatternAt i = true :=
  replay_split PatternsBlock720 PatternsBlock729

theorem PatternsRange738To756 : ∀ i, 738 ≤ i → i < 756 → checkPatternAt i = true :=
  replay_split PatternsBlock738 PatternsBlock747

theorem PatternsRange720To756 : ∀ i, 720 ≤ i → i < 756 → checkPatternAt i = true :=
  replay_split PatternsRange720To738 PatternsRange738To756

theorem PatternsRange756To774 : ∀ i, 756 ≤ i → i < 774 → checkPatternAt i = true :=
  replay_split PatternsBlock756 PatternsBlock765

theorem PatternsRange774To792 : ∀ i, 774 ≤ i → i < 792 → checkPatternAt i = true :=
  replay_split PatternsBlock774 PatternsBlock783

theorem PatternsRange756To792 : ∀ i, 756 ≤ i → i < 792 → checkPatternAt i = true :=
  replay_split PatternsRange756To774 PatternsRange774To792

theorem PatternsRange720To792 : ∀ i, 720 ≤ i → i < 792 → checkPatternAt i = true :=
  replay_split PatternsRange720To756 PatternsRange756To792

theorem PatternsRange792To810 : ∀ i, 792 ≤ i → i < 810 → checkPatternAt i = true :=
  replay_split PatternsBlock792 PatternsBlock801

theorem PatternsRange810To828 : ∀ i, 810 ≤ i → i < 828 → checkPatternAt i = true :=
  replay_split PatternsBlock810 PatternsBlock819

theorem PatternsRange792To828 : ∀ i, 792 ≤ i → i < 828 → checkPatternAt i = true :=
  replay_split PatternsRange792To810 PatternsRange810To828

theorem PatternsRange828To846 : ∀ i, 828 ≤ i → i < 846 → checkPatternAt i = true :=
  replay_split PatternsBlock828 PatternsBlock837

theorem PatternsRange846To864 : ∀ i, 846 ≤ i → i < 864 → checkPatternAt i = true :=
  replay_split PatternsBlock846 PatternsBlock855

theorem PatternsRange828To864 : ∀ i, 828 ≤ i → i < 864 → checkPatternAt i = true :=
  replay_split PatternsRange828To846 PatternsRange846To864

theorem PatternsRange792To864 : ∀ i, 792 ≤ i → i < 864 → checkPatternAt i = true :=
  replay_split PatternsRange792To828 PatternsRange828To864

theorem PatternsRange720To864 : ∀ i, 720 ≤ i → i < 864 → checkPatternAt i = true :=
  replay_split PatternsRange720To792 PatternsRange792To864

theorem PatternsShard2 : ∀ i, 576 ≤ i → i < 864 → checkPatternAt i = true :=
  replay_split PatternsRange576To720 PatternsRange720To864

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 220

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo
