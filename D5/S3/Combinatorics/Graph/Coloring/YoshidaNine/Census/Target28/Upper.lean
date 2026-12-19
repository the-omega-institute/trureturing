/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target28/Upper
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target28.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target28/Upper.roots_checked
   digest: Prove order-nine chain forcing for FCO_w by the grouped assignments. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target28.Patterns80000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target28.Patterns80256
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target28.Patterns80512
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target28.Patterns80768
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target28.Patterns90000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target28.Roots0000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target28.Roots2048
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target28.Roots4096
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target28.Roots6144
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target28.Incidents0000

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target28

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness Replay

private theorem patterns8_checked (i : Nat) (hi : i < 943) :
    checkPattern8 edges grouped i = true :=
  (replay_split
    (replay_split Patterns80000.checked0_256 Patterns80256.checked256_512)
    (replay_split Patterns80512.checked512_768 Patterns80768.checked768_943)) i (Nat.zero_le _) hi

private theorem patterns9_checked (i : Nat) (hi : i < 5) :
    checkPattern9 edges grouped i = true :=
  Patterns90000.checked0_5 i (Nat.zero_le _) hi

theorem roots_checked (i : Nat) (hi : i < 6178) :
    checkRoot grouped i = true :=
  (replay_split
    (replay_split Roots0000.checked0_2048 Roots2048.checked2048_4096)
    (replay_split Roots4096.checked4096_6144 Roots6144.checked6144_6178)) i (Nat.zero_le _) hi

private theorem incidents_checked (i : Nat) (hi : i < 1024) :
    checkIncident grouped i = true :=
  Incidents0000.checked0_1024 i (Nat.zero_le _) hi

theorem forces_nine : TargetForces (graph edges edges_ne) 9 :=
  forces_of_grouped edges_ne edges_distinct grouped patterns8_checked patterns9_checked
    roots_checked incidents_checked

-- The utility header and packed data can contain long lines.
set_option linter.style.longLine.maxLineLength 202

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target28
