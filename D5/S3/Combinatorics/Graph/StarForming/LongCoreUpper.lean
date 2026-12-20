/- GID: D5/S3/Combinatorics/Graph/StarForming/LongCoreUpper
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/StarForming/LongCoreUpper
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Original cell score and adjacent tight-cell obstruction proofs. -/

import OmegaMath.Combinatorics.StarForming.CellScore

/-! Cell constraints from formal/StarForming/LongCoreUpper.lean,
subquorum-colorings 48728b42d39ab3de5de251c61da5a404ec418a69,
Apache-2.0. The hypotheses must be extracted from the actual graph;
no numerical parameter wrapper replaces that extraction. -/


namespace D5.S3.Combinatorics.Graph.StarForming.LongCoreUpper

export Omega.StarForming.CellScore (Cell Cell.weight Valid Across)

theorem cell_cap (cell : Cell) (evenHub oddHub : Nat)
    (hvalid : Valid cell evenHub oddHub) : cell.weight ≤ 3 :=
  Omega.StarForming.CellScore.cell_cap cell evenHub oddHub hvalid

theorem one_hub_tight (cell : Cell) (hvalid : Valid cell 1 0)
    (htight : cell.weight = 3) :
    (cell.cut = 0 ∧ cell.leafLeft = 1 ∧ cell.leafRight = 1 ∧
      cell.highLeft = 0 ∧ cell.highRight = 1) ∨
    (cell.cut = 1 ∧ cell.leafLeft = 0 ∧ cell.highLeft = 1 ∧
      cell.highRight + cell.leafRight = 1) :=
  Omega.StarForming.CellScore.one_hub_tight cell hvalid htight

theorem two_hub_tight (cell : Cell) (hvalid : Valid cell 1 1)
    (htight : cell.weight = 3) :
    cell.cut = 1 ∧ cell.leafLeft = 0 ∧ cell.leafRight = 0 ∧
      cell.highLeft = 1 ∧ cell.highRight = 1 :=
  Omega.StarForming.CellScore.two_hub_tight cell hvalid htight

theorem one_hub_next_cut (first second : Cell)
    (hfirst : Valid first 1 0) (hsecond : Valid second 1 0)
    (htightFirst : first.weight = 3) (htightSecond : second.weight = 3)
    (hacross : Across first second) : second.cut = 0 :=
  Omega.StarForming.CellScore.one_hub_next_cut first second hfirst hsecond htightFirst htightSecond hacross

theorem one_hub_block (first middle last : Cell)
    (hfirst : Valid first 1 0) (hmiddle : Valid middle 1 0)
    (hlast : Valid last 1 0) (hfirstAcross : Across first middle)
    (hlastAcross : Across middle last)
    (hhub : middle.leafLeft + last.leafLeft + 1 ≤ 2) :
    3 + first.weight + middle.weight + last.weight + 1 ≤ 12 :=
  Omega.StarForming.CellScore.one_hub_block first middle last hfirst hmiddle hlast
    hfirstAcross hlastAcross hhub

theorem two_hub_block (first middle last : Cell)
    (hfirst : Valid first 1 1) (hmiddle : Valid middle 1 1)
    (hlast : Valid last 1 1) (hfirstAcross : Across first middle)
    (hlastAcross : Across middle last) :
    3 + first.weight + middle.weight + last.weight + 2 ≤ 13 ∧
    (3 + first.weight + middle.weight + last.weight + 2 = 13 →
      first.weight = 3 ∧ middle.weight = 2 ∧ last.weight = 3) :=
  Omega.StarForming.CellScore.two_hub_block first middle last hfirst hmiddle hlast
    hfirstAcross hlastAcross

end D5.S3.Combinatorics.Graph.StarForming.LongCoreUpper
