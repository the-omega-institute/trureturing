/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/EightOrder9Terminal
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/EightOrder9Terminal
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/EightOrder9Terminal.selected8_eq
   digest: The checked terminal filter selects precisely the usable connected representatives in the indicated batch. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.EightOrder9Step0Part0
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.OrderNineTerminal000
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.OrderNineTerminal016
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.OrderNineTerminal032
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.OrderNineTerminal048
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.OrderNineTerminal064
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.OrderNineTerminal080
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.OrderNineTerminal096
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.OrderNineTerminal112
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.OrderNineTerminal128
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.OrderNineTerminal144
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.OrderNineTerminal160
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.OrderNineTerminal176
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.OrderNineTerminal192
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.OrderNineTerminal208
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.OrderNineTerminal224
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.OrderNineTerminal240
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.OrderNineTerminal256
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.OrderNineTerminal272
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.OrderNineTerminal288
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.OrderNineTerminal304
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.OrderNineTerminal320
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine.OrderNineTerminal336

namespace AndresRezan.ConnectedCensus.EightOrder9

def selected8 : List (Labels 9) := [[(0, 3), (1, 2), (2, 5), (3, 4), (4, 7), (5, 6), (6, 8), (7, 8)], [(0, 5), (1, 4), (2, 8), (3, 7), (4, 8), (5, 7), (6, 7), (6, 8)], [(0, 7), (1, 6), (2, 5), (3, 4), (4, 8), (5, 8), (6, 8), (7, 8)], [(0, 5), (1, 4), (2, 8), (3, 8), (4, 7), (5, 6), (6, 8), (7, 8)], [(0, 8), (1, 8), (2, 7), (3, 7), (4, 5), (4, 6), (5, 8), (6, 7)], [(0, 7), (1, 7), (2, 6), (3, 6), (4, 8), (5, 8), (6, 8), (7, 8)], [(0, 7), (1, 6), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)], [(0, 8), (1, 8), (2, 8), (3, 7), (4, 7), (5, 7), (6, 7), (6, 8)], [(0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]]

set_option maxRecDepth 10000 in
theorem selected8_eq : (levels 8).filter (usableFast 8) = selected8 := by
  change (terminal9_0Input ++ terminal9_16Input ++ terminal9_32Input ++ terminal9_48Input ++ terminal9_64Input ++ terminal9_80Input ++ terminal9_96Input ++ terminal9_112Input ++ terminal9_128Input ++ terminal9_144Input ++ terminal9_160Input ++ terminal9_176Input ++ terminal9_192Input ++ terminal9_208Input ++ terminal9_224Input ++ terminal9_240Input ++ terminal9_256Input ++ terminal9_272Input ++ terminal9_288Input ++ terminal9_304Input ++ terminal9_320Input ++ terminal9_336Input).filter (usableFast 8) = selected8
  simp only [List.filter_append, terminal9_0_usable, terminal9_16_usable, terminal9_32_usable, terminal9_48_usable, terminal9_64_usable, terminal9_80_usable, terminal9_96_usable, terminal9_112_usable, terminal9_128_usable, terminal9_144_usable, terminal9_160_usable, terminal9_176_usable, terminal9_192_usable, terminal9_208_usable, terminal9_224_usable, terminal9_240_usable, terminal9_256_usable, terminal9_272_usable, terminal9_288_usable, terminal9_304_usable, terminal9_320_usable, terminal9_336_usable]
  rfl



end AndresRezan.ConnectedCensus.EightOrder9
