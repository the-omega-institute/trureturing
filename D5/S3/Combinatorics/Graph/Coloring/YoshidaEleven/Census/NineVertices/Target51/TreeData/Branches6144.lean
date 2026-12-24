/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target51/TreeData/Branches6144
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target51/Upper.roots_checked; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target51/Upper.roots_checked
   digest: Store the catalog-indexed adaptive prefix trees. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.PrefixTree

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51

open D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven

private def tree6144 : Tree 3 :=
  branch [ (0, leaf 1573), (1, leaf 608)]
private def tree6145 : Tree 3 :=
  branch [ (0, leaf 1574), (1, leaf 1575)]
private def tree6146 : Tree 3 :=
  branch [ (0, leaf 862), (1, leaf 608)]
private def tree6147 : Tree 3 :=
  branch [ (0, leaf 710), (1, leaf 608)]
private def tree6148 : Tree 3 :=
  branch [ (0, leaf 710), (1, leaf 1101)]
private def tree6149 : Tree 3 :=
  branch [ (0, leaf 1572), (1, leaf 608)]
private def tree6150 : Tree 3 :=
  branch [ (0, leaf 1103), (1, leaf 1102)]
private def tree6151 : Tree 3 :=
  branch [ (0, leaf 1103), (1, leaf 1102)]
private def tree6152 : Tree 3 :=
  branch [ (0, leaf 1576), (1, leaf 1083)]
private def tree6153 : Tree 3 :=
  branch [ (0, leaf 372), (1, leaf 609)]
private def tree6154 : Tree 3 :=
  branch [ (0, leaf 372), (1, leaf 711)]
private def tree6155 : Tree 3 :=
  branch [ (0, leaf 372), (1, leaf 711)]
private def tree6156 : Tree 3 :=
  branch [ (0, leaf 1577), (1, leaf 609)]
private def tree6157 : Tree 3 :=
  branch [ (0, leaf 372), (1, leaf 609)]
private def tree6158 : Tree 3 :=
  branch [ (0, leaf 372), (1, leaf 609)]
private def tree6159 : Tree 3 :=
  branch [ (0, leaf 372), (1, leaf 711)]
private def tree6160 : Tree 3 :=
  branch [ (0, leaf 372), (1, leaf 609)]
private def tree6161 : Tree 3 :=
  branch [ (0, leaf 1578), (1, leaf 1104)]
private def tree6162 : Tree 3 :=
  branch [ (0, leaf 1579), (1, leaf 1580)]
private def tree6163 : Tree 3 :=
  branch [ (0, leaf 1581), (1, leaf 1104)]
private def tree6164 : Tree 3 :=
  branch [ (0, leaf 372), (1, leaf 711)]
private def tree6165 : Tree 3 :=
  branch [ (0, leaf 372), (1, leaf 1582)]
private def tree6166 : Tree 3 :=
  branch [ (0, leaf 1105), (1, leaf 1106)]
private def tree6167 : Tree 3 :=
  branch [ (0, leaf 1105), (1, leaf 1106)]
private def tree6168 : Tree 3 :=
  branch [ (0, leaf 1107), (1, leaf 1583)]
private def tree6169 : Tree 3 :=
  branch [ (0, leaf 1107), (1, leaf 1584)]
private def tree6170 : Tree 3 :=
  branch [ (0, leaf 1585), (1, leaf 1108)]
private def tree6171 : Tree 3 :=
  branch [ (0, leaf 1109), (1, leaf 1108)]
private def tree6172 : Tree 3 :=
  branch [ (0, leaf 1109), (1, leaf 1586)]
private def tree6173 : Tree 3 :=
  branch [ (0, leaf 1587), (1, leaf 1588)]
private def tree6174 : Tree 3 :=
  branch [ (0, leaf 1589), (1, leaf 1110)]
private def tree6175 : Tree 3 :=
  branch [ (0, leaf 1590), (1, leaf 1110)]
private def tree6176 : Tree 3 :=
  branch [ (0, leaf 1591), (1, leaf 1592)]
private def tree6177 : Tree 3 :=
  branch [ (0, leaf 1593), (1, leaf 1594)]

def rootFrom6144 (i : Nat) : Tree 3 :=
  if i < 6161 then
    if i < 6152 then
      if i < 6148 then
        if i < 6146 then
          if i < 6145 then tree6144 else tree6145
        else
          if i < 6147 then tree6146 else tree6147
      else
        if i < 6150 then
          if i < 6149 then tree6148 else tree6149
        else
          if i < 6151 then tree6150 else tree6151
    else
      if i < 6156 then
        if i < 6154 then
          if i < 6153 then tree6152 else tree6153
        else
          if i < 6155 then tree6154 else tree6155
      else
        if i < 6158 then
          if i < 6157 then tree6156 else tree6157
        else
          if i < 6159 then
            tree6158
          else
            if i < 6160 then tree6159 else tree6160
  else
    if i < 6169 then
      if i < 6165 then
        if i < 6163 then
          if i < 6162 then tree6161 else tree6162
        else
          if i < 6164 then tree6163 else tree6164
      else
        if i < 6167 then
          if i < 6166 then tree6165 else tree6166
        else
          if i < 6168 then tree6167 else tree6168
    else
      if i < 6173 then
        if i < 6171 then
          if i < 6170 then tree6169 else tree6170
        else
          if i < 6172 then tree6171 else tree6172
      else
        if i < 6175 then
          if i < 6174 then tree6173 else tree6174
        else
          if i < 6176 then
            tree6175
          else
            if i < 6177 then tree6176 else tree6177

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices.Target51
