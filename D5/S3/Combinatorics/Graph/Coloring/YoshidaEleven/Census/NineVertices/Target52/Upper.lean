/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52/Upper
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52/Upper.forces_eleven
   digest: Check the catalog and adaptive chain cover for H??E@GW. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.HigherForcing
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Patterns90000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Patterns90256
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Patterns90512
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Patterns90768
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Patterns91024
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Patterns91280
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Patterns91536
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Patterns91792
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Patterns92048
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Patterns92304
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Patterns92560
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Patterns92816
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Patterns93072
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Patterns93328
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Patterns100000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Patterns100256
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Patterns100512
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Patterns100768
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Patterns110000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Roots0000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Roots2048
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Roots4096
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52.Roots6144

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

private theorem patterns9_checked (i : Nat) (hi : i < 3560) :
    (fun i => checkPatternAt Target52.edges 9 (Target52.table.read 9 i)) i = true :=
  (replay_split (replay_split (replay_split Patterns90000.checked0_256 (replay_split Patterns90256.checked256_512 Patterns90512.checked512_768)) (replay_split (replay_split Patterns90768.checked768_1024 Patterns91024.checked1024_1280) (replay_split Patterns91280.checked1280_1536 Patterns91536.checked1536_1792))) (replay_split (replay_split Patterns91792.checked1792_2048 (replay_split Patterns92048.checked2048_2304 Patterns92304.checked2304_2560)) (replay_split (replay_split Patterns92560.checked2560_2816 Patterns92816.checked2816_3072) (replay_split Patterns93072.checked3072_3328 Patterns93328.checked3328_3560)))) i (Nat.zero_le _) hi

private theorem patterns10_checked (i : Nat) (hi : i < 1006) :
    (fun i => checkPatternAt Target52.edges 10 (Target52.table.read 10 i)) i = true :=
  (replay_split (replay_split Patterns100000.checked0_256 Patterns100256.checked256_512) (replay_split Patterns100512.checked512_768 Patterns100768.checked768_1006)) i (Nat.zero_le _) hi

private theorem patterns11_checked (i : Nat) (hi : i < 63) :
    (fun i => checkPatternAt Target52.edges 11 (Target52.table.read 11 i)) i = true :=
  Patterns110000.checked0_63 i (Nat.zero_le _) hi

theorem roots_checked (i : Nat) (hi : i < 6178) :
    Target52.checkRoot i = true :=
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

set_option linter.style.longLine.maxLineLength 643

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target52
