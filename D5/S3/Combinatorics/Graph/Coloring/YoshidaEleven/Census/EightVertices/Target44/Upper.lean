/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Upper
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target44/Upper.forces_eleven
   digest: Check the catalog and adaptive chain cover for G???No. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.HigherForcing
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns80000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns80256
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns80512
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns80768
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns81024
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns81280
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns81536
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns90000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns90256
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns90512
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns90768
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns91024
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns91280
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns91536
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns91792
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns92048
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns92304
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns92560
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns92816
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns93072
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns100000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns100256
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Patterns110000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Roots0000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Roots2048
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Roots4096
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44.Roots6144

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

theorem patterns8_checked (i : Nat) (hi : i < 1538) :
    (fun i => checkPatternAt Target44.edges 8 (Target44.table.read 8 i)) i = true :=
  (replay_split (replay_split Patterns80000.checked0_256 (replay_split Patterns80256.checked256_512 Patterns80512.checked512_768)) (replay_split (replay_split Patterns80768.checked768_1024 Patterns81024.checked1024_1280) (replay_split Patterns81280.checked1280_1536 Patterns81536.checked1536_1538))) i (Nat.zero_le _) hi

theorem patterns9_checked (i : Nat) (hi : i < 3302) :
    (fun i => checkPatternAt Target44.edges 9 (Target44.table.read 9 i)) i = true :=
  (replay_split (replay_split (replay_split Patterns90000.checked0_256 (replay_split Patterns90256.checked256_512 Patterns90512.checked512_768)) (replay_split Patterns90768.checked768_1024 (replay_split Patterns91024.checked1024_1280 Patterns91280.checked1280_1536))) (replay_split (replay_split Patterns91536.checked1536_1792 (replay_split Patterns91792.checked1792_2048 Patterns92048.checked2048_2304)) (replay_split (replay_split Patterns92304.checked2304_2560 Patterns92560.checked2560_2816) (replay_split Patterns92816.checked2816_3072 Patterns93072.checked3072_3302)))) i (Nat.zero_le _) hi

theorem patterns10_checked (i : Nat) (hi : i < 275) :
    (fun i => checkPatternAt Target44.edges 10 (Target44.table.read 10 i)) i = true :=
  (replay_split Patterns100000.checked0_256 Patterns100256.checked256_275) i (Nat.zero_le _) hi

theorem patterns11_checked (i : Nat) (hi : i < 6) :
    (fun i => checkPatternAt Target44.edges 11 (Target44.table.read 11 i)) i = true :=
  Patterns110000.checked0_6 i (Nat.zero_le _) hi

theorem roots_checked (i : Nat) (hi : i < 6178) :
    Target44.checkRoot i = true :=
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

set_option linter.style.longLine.maxLineLength 597

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.EightVertices.Target44
