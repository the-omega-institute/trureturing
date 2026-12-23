/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/Elo/Patterns03
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/Elo/Checked.catalogWitness_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/Elo/Patterns03.PatternsRange864To882
   digest: Replay a range of distinct chain patterns for E?lo. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.Elo.Data

/-! Replay a range of distinct chain patterns for E?lo. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.Elo

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness YoshidaChainProjection

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 8192

private theorem PatternsBlock864 : ∀ i, 864 ≤ i → i < 873 → checkPatternAt i = true :=
  checkBlock_sound (start := 864) (count := 9) rfl

private theorem PatternsBlock873 : ∀ i, 873 ≤ i → i < 882 → checkPatternAt i = true :=
  checkBlock_sound (start := 873) (count := 9) rfl

private theorem PatternsBlock882 : ∀ i, 882 ≤ i → i < 891 → checkPatternAt i = true :=
  checkBlock_sound (start := 882) (count := 9) rfl

private theorem PatternsBlock891 : ∀ i, 891 ≤ i → i < 900 → checkPatternAt i = true :=
  checkBlock_sound (start := 891) (count := 9) rfl

private theorem PatternsBlock900 : ∀ i, 900 ≤ i → i < 909 → checkPatternAt i = true :=
  checkBlock_sound (start := 900) (count := 9) rfl

private theorem PatternsBlock909 : ∀ i, 909 ≤ i → i < 918 → checkPatternAt i = true :=
  checkBlock_sound (start := 909) (count := 9) rfl

private theorem PatternsBlock918 : ∀ i, 918 ≤ i → i < 927 → checkPatternAt i = true :=
  checkBlock_sound (start := 918) (count := 9) rfl

private theorem PatternsBlock927 : ∀ i, 927 ≤ i → i < 936 → checkPatternAt i = true :=
  checkBlock_sound (start := 927) (count := 9) rfl

private theorem PatternsBlock936 : ∀ i, 936 ≤ i → i < 945 → checkPatternAt i = true :=
  checkBlock_sound (start := 936) (count := 9) rfl

private theorem PatternsBlock945 : ∀ i, 945 ≤ i → i < 954 → checkPatternAt i = true :=
  checkBlock_sound (start := 945) (count := 9) rfl

private theorem PatternsBlock954 : ∀ i, 954 ≤ i → i < 963 → checkPatternAt i = true :=
  checkBlock_sound (start := 954) (count := 9) rfl

private theorem PatternsBlock963 : ∀ i, 963 ≤ i → i < 972 → checkPatternAt i = true :=
  checkBlock_sound (start := 963) (count := 9) rfl

private theorem PatternsBlock972 : ∀ i, 972 ≤ i → i < 981 → checkPatternAt i = true :=
  checkBlock_sound (start := 972) (count := 9) rfl

private theorem PatternsBlock981 : ∀ i, 981 ≤ i → i < 990 → checkPatternAt i = true :=
  checkBlock_sound (start := 981) (count := 9) rfl

private theorem PatternsBlock990 : ∀ i, 990 ≤ i → i < 999 → checkPatternAt i = true :=
  checkBlock_sound (start := 990) (count := 9) rfl

private theorem PatternsBlock999 : ∀ i, 999 ≤ i → i < 1008 → checkPatternAt i = true :=
  checkBlock_sound (start := 999) (count := 9) rfl

private theorem PatternsBlock1008 : ∀ i, 1008 ≤ i → i < 1017 → checkPatternAt i = true :=
  checkBlock_sound (start := 1008) (count := 9) rfl

private theorem PatternsBlock1017 : ∀ i, 1017 ≤ i → i < 1026 → checkPatternAt i = true :=
  checkBlock_sound (start := 1017) (count := 9) rfl

private theorem PatternsBlock1026 : ∀ i, 1026 ≤ i → i < 1027 → checkPatternAt i = true :=
  checkBlock_sound (start := 1026) (count := 1) rfl

theorem PatternsRange864To882 : ∀ i, 864 ≤ i → i < 882 → checkPatternAt i = true :=
  replay_split PatternsBlock864 PatternsBlock873

theorem PatternsRange882To900 : ∀ i, 882 ≤ i → i < 900 → checkPatternAt i = true :=
  replay_split PatternsBlock882 PatternsBlock891

theorem PatternsRange864To900 : ∀ i, 864 ≤ i → i < 900 → checkPatternAt i = true :=
  replay_split PatternsRange864To882 PatternsRange882To900

theorem PatternsRange900To918 : ∀ i, 900 ≤ i → i < 918 → checkPatternAt i = true :=
  replay_split PatternsBlock900 PatternsBlock909

theorem PatternsRange927To945 : ∀ i, 927 ≤ i → i < 945 → checkPatternAt i = true :=
  replay_split PatternsBlock927 PatternsBlock936

theorem PatternsRange918To945 : ∀ i, 918 ≤ i → i < 945 → checkPatternAt i = true :=
  replay_split PatternsBlock918 PatternsRange927To945

theorem PatternsRange900To945 : ∀ i, 900 ≤ i → i < 945 → checkPatternAt i = true :=
  replay_split PatternsRange900To918 PatternsRange918To945

theorem PatternsRange864To945 : ∀ i, 864 ≤ i → i < 945 → checkPatternAt i = true :=
  replay_split PatternsRange864To900 PatternsRange900To945

theorem PatternsRange945To963 : ∀ i, 945 ≤ i → i < 963 → checkPatternAt i = true :=
  replay_split PatternsBlock945 PatternsBlock954

theorem PatternsRange972To990 : ∀ i, 972 ≤ i → i < 990 → checkPatternAt i = true :=
  replay_split PatternsBlock972 PatternsBlock981

theorem PatternsRange963To990 : ∀ i, 963 ≤ i → i < 990 → checkPatternAt i = true :=
  replay_split PatternsBlock963 PatternsRange972To990

theorem PatternsRange945To990 : ∀ i, 945 ≤ i → i < 990 → checkPatternAt i = true :=
  replay_split PatternsRange945To963 PatternsRange963To990

theorem PatternsRange990To1008 : ∀ i, 990 ≤ i → i < 1008 → checkPatternAt i = true :=
  replay_split PatternsBlock990 PatternsBlock999

theorem PatternsRange1017To1027 : ∀ i, 1017 ≤ i → i < 1027 → checkPatternAt i = true :=
  replay_split PatternsBlock1017 PatternsBlock1026

theorem PatternsRange1008To1027 : ∀ i, 1008 ≤ i → i < 1027 → checkPatternAt i = true :=
  replay_split PatternsBlock1008 PatternsRange1017To1027

theorem PatternsRange990To1027 : ∀ i, 990 ≤ i → i < 1027 → checkPatternAt i = true :=
  replay_split PatternsRange990To1008 PatternsRange1008To1027

theorem PatternsRange945To1027 : ∀ i, 945 ≤ i → i < 1027 → checkPatternAt i = true :=
  replay_split PatternsRange945To990 PatternsRange990To1027

theorem PatternsShard3 : ∀ i, 864 ≤ i → i < 1027 → checkPatternAt i = true :=
  replay_split PatternsRange864To945 PatternsRange945To1027

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 218

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.Elo
