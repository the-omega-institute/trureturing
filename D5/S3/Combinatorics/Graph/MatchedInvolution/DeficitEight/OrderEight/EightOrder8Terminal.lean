/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal.selected8_eq
   digest: The checked terminal filter selects precisely the usable connected representatives in the indicated batch. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Terminal8Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Terminal8Part1
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Terminal8Part2
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Terminal8Part3
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Terminal8Part4
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Terminal8Part5
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Terminal8Part6
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Terminal8Part7
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Terminal8Part8
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight.EightOrder8Terminal8Part9

namespace AndresRezan.ConnectedCensus.EightOrder8

def selected8 : List (Labels 8) := [[(0, 6), (0, 7), (1, 5), (1, 7), (2, 4), (2, 6), (3, 4), (3, 5)], [(0, 7), (1, 6), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (5, 6)], [(0, 3), (1, 2), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)], [(0, 7), (1, 6), (2, 5), (3, 4), (4, 6), (4, 7), (5, 6), (5, 7)], [(0, 3), (1, 2), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)], [(0, 7), (1, 6), (2, 3), (2, 4), (3, 7), (4, 6), (5, 6), (5, 7)], [(0, 7), (1, 7), (2, 3), (2, 4), (3, 6), (4, 5), (5, 7), (6, 7)], [(0, 6), (1, 5), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)], [(0, 7), (1, 7), (2, 6), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)], [(0, 7), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)]]

theorem selected8_eq : (levels 8).filter (usableFast 8) = selected8 := by
  change (terminal8_0In ++ terminal8_8In ++ terminal8_16In ++ terminal8_24In ++ terminal8_32In ++ terminal8_40In ++ terminal8_48In ++ terminal8_56In ++ terminal8_64In ++ terminal8_72In ++ terminal8_80In ++ terminal8_88In ++ terminal8_96In ++ terminal8_104In ++ terminal8_112In ++ terminal8_120In ++ terminal8_128In ++ terminal8_136In ++ terminal8_144In ++ terminal8_152In ++ terminal8_160In ++ terminal8_168In ++ terminal8_176In ++ terminal8_184In ++ terminal8_192In ++ terminal8_200In ++ terminal8_208In ++ terminal8_216In).filter (usableFast 8) = selected8
  simp only [List.filter_append, terminal8_0, terminal8_8, terminal8_16, terminal8_24, terminal8_32, terminal8_40, terminal8_48, terminal8_56, terminal8_64, terminal8_72, terminal8_80, terminal8_88, terminal8_96, terminal8_104, terminal8_112, terminal8_120, terminal8_128, terminal8_136, terminal8_144, terminal8_152, terminal8_160, terminal8_168, terminal8_176, terminal8_184, terminal8_192, terminal8_200, terminal8_208, terminal8_216]
  rfl

end AndresRezan.ConnectedCensus.EightOrder8
