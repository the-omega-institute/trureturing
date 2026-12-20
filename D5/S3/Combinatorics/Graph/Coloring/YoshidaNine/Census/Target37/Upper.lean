/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target37/Upper
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target37.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target37/Upper.roots_checked
   digest: Prove order-nine chain forcing for G??CZ_ by the grouped assignments. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target37.Patterns80000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target37.Patterns80256
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target37.Patterns80512
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target37.Patterns80768
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target37.Patterns81024
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target37.Patterns90000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target37.Roots0000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target37.Roots2048
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target37.Roots4096
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target37.Roots6144
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target37.Incidents0000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target37.Incidents2048
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target37.Incidents4096
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target37.Incidents6144

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target37

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness Replay

private theorem patterns8_checked (i : Nat) (hi : i < 1076) :
    checkPattern8 edges grouped i = true :=
  (replay_split
    (replay_split Patterns80000.checked0_256 Patterns80256.checked256_512)
    (replay_split Patterns80512.checked512_768
    (replay_split Patterns80768.checked768_1024 Patterns81024.checked1024_1076))) i (Nat.zero_le _) hi

private theorem patterns9_checked (i : Nat) (hi : i < 64) :
    checkPattern9 edges grouped i = true :=
  Patterns90000.checked0_64 i (Nat.zero_le _) hi

theorem roots_checked (i : Nat) (hi : i < 6178) :
    checkRoot grouped i = true :=
  (replay_split
    (replay_split Roots0000.checked0_2048 Roots2048.checked2048_4096)
    (replay_split Roots4096.checked4096_6144 Roots6144.checked6144_6178)) i (Nat.zero_le _) hi

private theorem incidents_checked (i : Nat) (hi : i < 7680) :
    checkIncident grouped i = true :=
  (replay_split
    (replay_split Incidents0000.checked0_2048 Incidents2048.checked2048_4096)
    (replay_split Incidents4096.checked4096_6144 Incidents6144.checked6144_7680)) i (Nat.zero_le _) hi

theorem forces_nine : TargetForces (graph edges edges_ne) 9 :=
  forces_of_grouped edges_ne edges_distinct grouped patterns8_checked patterns9_checked
    roots_checked incidents_checked

-- The utility header and packed data can contain long lines.
set_option linter.style.longLine.maxLineLength 202

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census.Target37
