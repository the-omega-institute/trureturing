/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target51/Upper
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target51.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target51/Upper.forces_eleven
   digest: Check the catalog and adaptive chain cover for H???Gr_. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.HigherForcing
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51.Patterns90000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51.Patterns90256
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51.Patterns90512
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51.Patterns90768
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51.Patterns91024
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51.Patterns91280
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51.Patterns91536
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51.Patterns91792
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51.Patterns92048
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51.Patterns92304
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51.Patterns100000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51.Patterns110000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51.Roots0000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51.Roots2048
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51.Roots4096
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51.Roots6144

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

private theorem patterns9_checked (i : Nat) (hi : i < 2503) :
    (fun i => checkPatternAt Target51.edges 9 (Target51.table.read 9 i)) i = true :=
  (replay_split (replay_split (replay_split Patterns90000.checked0_256 Patterns90256.checked256_512) (replay_split Patterns90512.checked512_768 (replay_split Patterns90768.checked768_1024 Patterns91024.checked1024_1280))) (replay_split (replay_split Patterns91280.checked1280_1536 Patterns91536.checked1536_1792) (replay_split Patterns91792.checked1792_2048 (replay_split Patterns92048.checked2048_2304 Patterns92304.checked2304_2503)))) i (Nat.zero_le _) hi

private theorem patterns10_checked (i : Nat) (hi : i < 115) :
    (fun i => checkPatternAt Target51.edges 10 (Target51.table.read 10 i)) i = true :=
  Patterns100000.checked0_115 i (Nat.zero_le _) hi

private theorem patterns11_checked (i : Nat) (hi : i < 8) :
    (fun i => checkPatternAt Target51.edges 11 (Target51.table.read 11 i)) i = true :=
  Patterns110000.checked0_8 i (Nat.zero_le _) hi

theorem roots_checked (i : Nat) (hi : i < 6178) :
    Target51.checkRoot i = true :=
  (replay_split (replay_split Roots0000.checked0_2048 Roots2048.checked2048_4096) (replay_split Roots4096.checked4096_6144 Roots6144.checked6144_6178)) i (Nat.zero_le _) hi

theorem patterns_checked : PatternsChecked edges table := by
  intro n i hi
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

set_option linter.style.longLine.maxLineLength 459

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51
