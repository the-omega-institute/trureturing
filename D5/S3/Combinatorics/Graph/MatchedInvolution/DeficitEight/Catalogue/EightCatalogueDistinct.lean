/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueDistinct
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueDistinct
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueDistinct.entry_unique
   digest: Degree invariance and checked finite isomorphism search separate the catalogue representatives. -/


import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.EightCatalogueSeparation

namespace AndresRezan.ConnectedCensus
open SimpleGraph

set_option maxHeartbeats 14000000 in
theorem entry_unique (i j : Fin entries.length) (h : i ≠ j) :
    ¬ Nonempty (graphOf (entries.get i).2 ≃g graphOf (entries.get j).2) := by
  rintro ⟨iso⟩
  have ha : (List.range entries.length).all
      (fun k => (List.range entries.length).all (separate k)) = true := by
    change ([0, 1, 2, 3] ++ [4, 5, 6, 7] ++ [8, 9, 10, 11] ++ [12, 13, 14, 15] ++
      [16, 17, 18, 19] ++ [20, 21, 22, 23] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31] ++
      [32, 33, 34, 35] ++ [36, 37, 38, 39] ++ [40, 41, 42, 43] ++ [44] ++
      [45] ++ [46] ++ [47] ++ [48, 49, 50, 51]).all (fun k => (List.range entries.length).all (separate k)) = true
    simp only [List.all_append, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel
  have hi := List.all_eq_true.mp ha i.val (List.mem_range.mpr i.isLt)
  have hj := List.all_eq_true.mp hi j.val (List.mem_range.mpr j.isLt)
  rw [separate_of_iso i j h iso] at hj
  contradiction


end AndresRezan.ConnectedCensus
