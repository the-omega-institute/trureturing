/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target38/Upper
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target38.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target38/Upper.roots_checked
   digest: Every order-ten host admits a target chain for G??GfC. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38.Patterns.Patterns80000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38.Patterns.Patterns80256
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38.Patterns.Patterns80512
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38.Patterns.Patterns80768
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38.Patterns.Patterns81024
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38.Patterns.Patterns81280
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38.Patterns.Patterns90000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38.Patterns.Patterns100000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38.Roots.Roots0000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38.Roots.Roots2048
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38.Roots.Roots4096
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38.Roots.Roots6144
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38.Incidents.Incidents0000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38.Incidents.Incidents2048
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38.Leaves.Block00.Leaves0000

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

private theorem patterns8_checked (i : Nat) (hi : i < 1319) :
    (fun i => checkPattern edges 8 (grouped.patterns8 i)) i = true :=
  (replay_split (replay_split Patterns80000.checked0_256 (replay_split Patterns80256.checked256_512
    Patterns80512.checked512_768)) (replay_split Patterns80768.checked768_1024 (replay_split
    Patterns81024.checked1024_1280 Patterns81280.checked1280_1319))) i (Nat.zero_le _) hi

private theorem patterns9_checked (i : Nat) (hi : i < 33) :
    (fun i => checkPattern edges 9 (grouped.patterns9 i)) i = true :=
  Patterns90000.checked0_33 i (Nat.zero_le _) hi

private theorem patterns10_checked (i : Nat) (hi : i < 4) :
    (fun i => checkPattern edges 10 (grouped.patterns10 i)) i = true :=
  Patterns100000.checked0_4 i (Nat.zero_le _) hi

theorem roots_checked (i : Nat) (hi : i < 6178) :
    checkRoot grouped i = true :=
  (replay_split (replay_split Roots0000.checked0_2048 Roots2048.checked2048_4096) (replay_split
    Roots4096.checked4096_6144 Roots6144.checked6144_6178)) i (Nat.zero_le _) hi

private theorem incidents_checked (i : Nat) (hi : i < 2304) :
    checkIncident grouped i = true :=
  (replay_split Incidents0000.checked0_2048 Incidents2048.checked2048_2304) i (Nat.zero_le _) hi

private theorem leaves_checked (i : Nat) (hi : i < 1024) :
    checkLeaf grouped i = true :=
  Leaves0000.checked0_1024 i (Nat.zero_le _) hi

theorem forces_ten : TargetForces target 10 :=
  forces_of_prefixes edges_ne edges_distinct
    (grouped_coverage edges grouped patterns8_checked patterns9_checked patterns10_checked
      roots_checked incidents_checked leaves_checked)

set_option linter.style.longLine.maxLineLength 228

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target38
