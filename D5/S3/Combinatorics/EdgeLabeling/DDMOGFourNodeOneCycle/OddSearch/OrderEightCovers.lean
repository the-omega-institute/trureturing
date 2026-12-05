/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderEightCovers
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderEight/FirstTriple.reject15_orderEight_firstTriple; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/OrderEight/Second3.check15_8_size3_second3
   digest: Generation of balanced covers for order-eight first triples. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Shards
import Mathlib.Data.List.Permutation

/-! Exact covers at order eight whose first group is a balanced triple. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderEight

def anchor (s : Split) : ℕ := s.plus.headD 0

def triples : List Split :=
  ((offsets 6).sublistsLen 2).filterMap fun pair =>
    let singleton := 8 + pair.sum
    if singleton ≤ 15 then some ⟨pair, [singleton]⟩ else none

def without (unused : List ℕ) (s : Split) : List ℕ :=
  unused.filter fun x => !s.points.contains x

def fits (unused : List ℕ) (s : Split) : Bool :=
  s.points.all unused.contains

def splitGroup : List ℕ → List Split
  | [] => []
  | a :: later => splitsOfRest 8 a later

-- Select both triples before splitting the nine remaining offsets.
def covers (first : Split) : List (List Split) :=
  let unused := without (offsets 15) first
  (triples.filter (fits unused)).flatMap fun second =>
    let rest := without unused second
    (rest.sublistsLen 4).flatMap fun quad =>
      (splitGroup quad).flatMap fun four =>
        (splitGroup (without rest four)).flatMap fun five =>
          (([second, four, five].permutations').filter fun tail =>
            decide (tail.Pairwise fun a b => anchor a < anchor b)).map (first :: ·)

def rows (b : ℕ) : List (List (List ℕ × List ℕ)) :=
  (triples.filter fun first => (first.plus == [1, b])).flatMap fun first =>
    (covers first).map (List.map fun s => (s.plus, s.minus))

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.OrderEight
