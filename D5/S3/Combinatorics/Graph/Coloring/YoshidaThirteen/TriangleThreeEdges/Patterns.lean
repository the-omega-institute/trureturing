/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Patterns.patterns_checked
   digest: Assemble the checks for every entry in the packed pattern table. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns9From00000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns9From02048
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns9From04096
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns9From06144
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns9From08192
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns9From10240
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns9From12288
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns9From14336
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns9From16384
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns9From18432
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns9From20480
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns9From22528
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns9From24576
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns10From00000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns10From02048
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns10From04096
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns10From06144
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns10From08192
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns10From10240
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns10From12288
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns10From14336
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns10From16384
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns11From00000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns11From02048
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns11From04096
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns11From06144
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns12From00000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns13From00000

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

private theorem checked9 (i : Nat) (hi : i < 24913) :
    checkPatternAt edges 9 (table.read 9 i) = true :=
  (replay_split (replay_split (replay_split Patterns9From00000.checked
  (replay_split Patterns9From02048.checked
  Patterns9From04096.checked))
  (replay_split Patterns9From06144.checked
  (replay_split Patterns9From08192.checked
  Patterns9From10240.checked)))
  (replay_split (replay_split Patterns9From12288.checked
  (replay_split Patterns9From14336.checked
  Patterns9From16384.checked))
  (replay_split (replay_split Patterns9From18432.checked
  Patterns9From20480.checked)
  (replay_split Patterns9From22528.checked
  Patterns9From24576.checked)))) i (Nat.zero_le _) hi

private theorem checked10 (i : Nat) (hi : i < 16874) :
    checkPatternAt edges 10 (table.read 10 i) = true :=
  (replay_split (replay_split (replay_split Patterns10From00000.checked
  Patterns10From02048.checked)
  (replay_split Patterns10From04096.checked
  Patterns10From06144.checked))
  (replay_split (replay_split Patterns10From08192.checked
  Patterns10From10240.checked)
  (replay_split Patterns10From12288.checked
  (replay_split Patterns10From14336.checked
  Patterns10From16384.checked)))) i (Nat.zero_le _) hi

private theorem checked11 (i : Nat) (hi : i < 7549) :
    checkPatternAt edges 11 (table.read 11 i) = true :=
  (replay_split (replay_split Patterns11From00000.checked
  Patterns11From02048.checked)
  (replay_split Patterns11From04096.checked
  Patterns11From06144.checked)) i (Nat.zero_le _) hi

private theorem checked12 (i : Nat) (hi : i < 1155) :
    checkPatternAt edges 12 (table.read 12 i) = true :=
  Patterns12From00000.checked i (Nat.zero_le _) hi

private theorem checked13 (i : Nat) (hi : i < 32) :
    checkPatternAt edges 13 (table.read 13 i) = true :=
  Patterns13From00000.checked i (Nat.zero_le _) hi

/-- Each stored pattern decodes to a checked chain. -/
theorem patterns_checked : PatternsChecked edges table := by
  intro n i hi
  by_cases h9 : n = 9
  · subst n
    exact checked9 i hi
  by_cases h10 : n = 10
  · subst n
    exact checked10 i hi
  by_cases h11 : n = 11
  · subst n
    exact checked11 i hi
  by_cases h12 : n = 12
  · subst n
    exact checked12 i hi
  by_cases h13 : n = 13
  · subst n
    exact checked13 i hi
  have hn : table.count n = 0 := by
    unfold table
    dsimp only
    split <;> omega
  omega

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges
