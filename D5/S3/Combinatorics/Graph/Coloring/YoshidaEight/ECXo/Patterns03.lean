/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Patterns03
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Checked.catalogWitness_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/ECXo/Patterns03.PatternsRange864To882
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

private theorem PatternsBlock1026 : ∀ i, 1026 ≤ i → i < 1035 → checkPatternAt i = true :=
  checkBlock_sound (start := 1026) (count := 9) rfl

private theorem PatternsBlock1035 : ∀ i, 1035 ≤ i → i < 1044 → checkPatternAt i = true :=
  checkBlock_sound (start := 1035) (count := 9) rfl

private theorem PatternsBlock1044 : ∀ i, 1044 ≤ i → i < 1053 → checkPatternAt i = true :=
  checkBlock_sound (start := 1044) (count := 9) rfl

private theorem PatternsBlock1053 : ∀ i, 1053 ≤ i → i < 1062 → checkPatternAt i = true :=
  checkBlock_sound (start := 1053) (count := 9) rfl

private theorem PatternsBlock1062 : ∀ i, 1062 ≤ i → i < 1071 → checkPatternAt i = true :=
  checkBlock_sound (start := 1062) (count := 9) rfl

private theorem PatternsBlock1071 : ∀ i, 1071 ≤ i → i < 1080 → checkPatternAt i = true :=
  checkBlock_sound (start := 1071) (count := 9) rfl

private theorem PatternsBlock1080 : ∀ i, 1080 ≤ i → i < 1089 → checkPatternAt i = true :=
  checkBlock_sound (start := 1080) (count := 9) rfl

private theorem PatternsBlock1089 : ∀ i, 1089 ≤ i → i < 1098 → checkPatternAt i = true :=
  checkBlock_sound (start := 1089) (count := 9) rfl

private theorem PatternsBlock1098 : ∀ i, 1098 ≤ i → i < 1107 → checkPatternAt i = true :=
  checkBlock_sound (start := 1098) (count := 9) rfl

private theorem PatternsBlock1107 : ∀ i, 1107 ≤ i → i < 1116 → checkPatternAt i = true :=
  checkBlock_sound (start := 1107) (count := 9) rfl

private theorem PatternsBlock1116 : ∀ i, 1116 ≤ i → i < 1125 → checkPatternAt i = true :=
  checkBlock_sound (start := 1116) (count := 9) rfl

private theorem PatternsBlock1125 : ∀ i, 1125 ≤ i → i < 1134 → checkPatternAt i = true :=
  checkBlock_sound (start := 1125) (count := 9) rfl

private theorem PatternsBlock1134 : ∀ i, 1134 ≤ i → i < 1143 → checkPatternAt i = true :=
  checkBlock_sound (start := 1134) (count := 9) rfl

private theorem PatternsBlock1143 : ∀ i, 1143 ≤ i → i < 1152 → checkPatternAt i = true :=
  checkBlock_sound (start := 1143) (count := 9) rfl

theorem PatternsRange864To882 : ∀ i, 864 ≤ i → i < 882 → checkPatternAt i = true :=
  replay_split PatternsBlock864 PatternsBlock873

theorem PatternsRange882To900 : ∀ i, 882 ≤ i → i < 900 → checkPatternAt i = true :=
  replay_split PatternsBlock882 PatternsBlock891

theorem PatternsRange864To900 : ∀ i, 864 ≤ i → i < 900 → checkPatternAt i = true :=
  replay_split PatternsRange864To882 PatternsRange882To900

theorem PatternsRange900To918 : ∀ i, 900 ≤ i → i < 918 → checkPatternAt i = true :=
  replay_split PatternsBlock900 PatternsBlock909

theorem PatternsRange918To936 : ∀ i, 918 ≤ i → i < 936 → checkPatternAt i = true :=
  replay_split PatternsBlock918 PatternsBlock927

theorem PatternsRange900To936 : ∀ i, 900 ≤ i → i < 936 → checkPatternAt i = true :=
  replay_split PatternsRange900To918 PatternsRange918To936

theorem PatternsRange864To936 : ∀ i, 864 ≤ i → i < 936 → checkPatternAt i = true :=
  replay_split PatternsRange864To900 PatternsRange900To936

theorem PatternsRange936To954 : ∀ i, 936 ≤ i → i < 954 → checkPatternAt i = true :=
  replay_split PatternsBlock936 PatternsBlock945

theorem PatternsRange954To972 : ∀ i, 954 ≤ i → i < 972 → checkPatternAt i = true :=
  replay_split PatternsBlock954 PatternsBlock963

theorem PatternsRange936To972 : ∀ i, 936 ≤ i → i < 972 → checkPatternAt i = true :=
  replay_split PatternsRange936To954 PatternsRange954To972

theorem PatternsRange972To990 : ∀ i, 972 ≤ i → i < 990 → checkPatternAt i = true :=
  replay_split PatternsBlock972 PatternsBlock981

theorem PatternsRange990To1008 : ∀ i, 990 ≤ i → i < 1008 → checkPatternAt i = true :=
  replay_split PatternsBlock990 PatternsBlock999

theorem PatternsRange972To1008 : ∀ i, 972 ≤ i → i < 1008 → checkPatternAt i = true :=
  replay_split PatternsRange972To990 PatternsRange990To1008

theorem PatternsRange936To1008 : ∀ i, 936 ≤ i → i < 1008 → checkPatternAt i = true :=
  replay_split PatternsRange936To972 PatternsRange972To1008

theorem PatternsRange864To1008 : ∀ i, 864 ≤ i → i < 1008 → checkPatternAt i = true :=
  replay_split PatternsRange864To936 PatternsRange936To1008

theorem PatternsRange1008To1026 : ∀ i, 1008 ≤ i → i < 1026 → checkPatternAt i = true :=
  replay_split PatternsBlock1008 PatternsBlock1017

theorem PatternsRange1026To1044 : ∀ i, 1026 ≤ i → i < 1044 → checkPatternAt i = true :=
  replay_split PatternsBlock1026 PatternsBlock1035

theorem PatternsRange1008To1044 : ∀ i, 1008 ≤ i → i < 1044 → checkPatternAt i = true :=
  replay_split PatternsRange1008To1026 PatternsRange1026To1044

theorem PatternsRange1044To1062 : ∀ i, 1044 ≤ i → i < 1062 → checkPatternAt i = true :=
  replay_split PatternsBlock1044 PatternsBlock1053

theorem PatternsRange1062To1080 : ∀ i, 1062 ≤ i → i < 1080 → checkPatternAt i = true :=
  replay_split PatternsBlock1062 PatternsBlock1071

theorem PatternsRange1044To1080 : ∀ i, 1044 ≤ i → i < 1080 → checkPatternAt i = true :=
  replay_split PatternsRange1044To1062 PatternsRange1062To1080

theorem PatternsRange1008To1080 : ∀ i, 1008 ≤ i → i < 1080 → checkPatternAt i = true :=
  replay_split PatternsRange1008To1044 PatternsRange1044To1080

theorem PatternsRange1080To1098 : ∀ i, 1080 ≤ i → i < 1098 → checkPatternAt i = true :=
  replay_split PatternsBlock1080 PatternsBlock1089

theorem PatternsRange1098To1116 : ∀ i, 1098 ≤ i → i < 1116 → checkPatternAt i = true :=
  replay_split PatternsBlock1098 PatternsBlock1107

theorem PatternsRange1080To1116 : ∀ i, 1080 ≤ i → i < 1116 → checkPatternAt i = true :=
  replay_split PatternsRange1080To1098 PatternsRange1098To1116

theorem PatternsRange1116To1134 : ∀ i, 1116 ≤ i → i < 1134 → checkPatternAt i = true :=
  replay_split PatternsBlock1116 PatternsBlock1125

theorem PatternsRange1134To1152 : ∀ i, 1134 ≤ i → i < 1152 → checkPatternAt i = true :=
  replay_split PatternsBlock1134 PatternsBlock1143

theorem PatternsRange1116To1152 : ∀ i, 1116 ≤ i → i < 1152 → checkPatternAt i = true :=
  replay_split PatternsRange1116To1134 PatternsRange1134To1152

theorem PatternsRange1080To1152 : ∀ i, 1080 ≤ i → i < 1152 → checkPatternAt i = true :=
  replay_split PatternsRange1080To1116 PatternsRange1116To1152

theorem PatternsRange1008To1152 : ∀ i, 1008 ≤ i → i < 1152 → checkPatternAt i = true :=
  replay_split PatternsRange1008To1080 PatternsRange1080To1152

theorem PatternsShard3 : ∀ i, 864 ≤ i → i < 1152 → checkPatternAt i = true :=
  replay_split PatternsRange864To1008 PatternsRange1008To1152

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 220

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.ECXo
