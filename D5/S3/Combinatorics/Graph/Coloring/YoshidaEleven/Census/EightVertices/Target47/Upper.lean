/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target47/Upper
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target47.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target47/Upper.forces_eleven
   digest: Check the catalog and adaptive chain cover for GGC?KK. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.HigherForcing
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target47.Patterns80000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target47.Patterns80256
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target47.Patterns80512
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target47.Patterns80768
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target47.Patterns81024
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target47.Patterns90000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target47.Patterns90256
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target47.Patterns100000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target47.Patterns110000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target47.Roots0000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target47.Roots2048
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target47.Roots4096
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target47.Roots6144

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target47

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

theorem patterns8_checked (i : Nat) (hi : i < 1071) :
    (fun i => checkPatternAt Target47.edges 8 (Target47.table.read 8 i)) i = true :=
  (replay_split (replay_split Patterns80000.checked0_256 Patterns80256.checked256_512) (replay_split Patterns80512.checked512_768 (replay_split Patterns80768.checked768_1024 Patterns81024.checked1024_1071))) i (Nat.zero_le _) hi

theorem patterns9_checked (i : Nat) (hi : i < 264) :
    (fun i => checkPatternAt Target47.edges 9 (Target47.table.read 9 i)) i = true :=
  (replay_split Patterns90000.checked0_256 Patterns90256.checked256_264) i (Nat.zero_le _) hi

theorem patterns10_checked (i : Nat) (hi : i < 99) :
    (fun i => checkPatternAt Target47.edges 10 (Target47.table.read 10 i)) i = true :=
  Patterns100000.checked0_99 i (Nat.zero_le _) hi

theorem patterns11_checked (i : Nat) (hi : i < 8) :
    (fun i => checkPatternAt Target47.edges 11 (Target47.table.read 11 i)) i = true :=
  Patterns110000.checked0_8 i (Nat.zero_le _) hi

theorem roots_checked (i : Nat) (hi : i < 6178) :
    Target47.checkRoot i = true :=
  (replay_split (replay_split Roots0000.checked0_2048 Roots2048.checked2048_4096) (replay_split Roots4096.checked4096_6144 Roots6144.checked6144_6178)) i (Nat.zero_le _) hi

theorem patterns_checked : PatternsChecked edges table := by
  intro n i hi
  by_cases h8 : n = 8
  · subst n; exact patterns8_checked i hi
  by_cases h9 : n = 9
  · subst n; exact patterns9_checked i hi
  by_cases h10 : n = 10
  · subst n; exact patterns10_checked i hi
  by_cases h11 : n = 11
  · subst n; exact patterns11_checked i hi
  have hn : table.count n = 0 := by
    unfold table
    dsimp only
    split <;> omega
  omega

/-- Every red-blue coloring on eleven vertices has a chain ending in the witness graph. -/
theorem forces_eleven : TargetForces target 11 :=
  forces_eleven_of_trees edges_ne edges_distinct patterns_checked root roots_checked

set_option linter.style.longLine.maxLineLength 229

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target47
