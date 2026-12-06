/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueDistinct
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueDistinct
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueDistinct.entry_unique
   digest: Degree invariance and checked finite isomorphism search separate the catalogue representatives. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueSeparation00
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueSeparation04
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueSeparation08
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueSeparation12
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueSeparation16
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueSeparation20
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueSeparation24
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueSeparation28
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueSeparation32
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueSeparation36
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueSeparation40
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueSeparation44
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueSeparation45
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueSeparation46
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueSeparation47
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueSeparation48

namespace AndresRezan.ConnectedCensus
open SimpleGraph
open scoped BigOperators

set_option maxHeartbeats 14000000 in
theorem entry_unique (i j : Fin entries.length) (h : i ≠ j) :
    ¬ Nonempty (graphOf (entries.get i).2 ≃g graphOf (entries.get j).2) := by
  rintro ⟨iso⟩
  have ha : (List.range entries.length).all
      (fun k => (List.range entries.length).all (separate k)) = true := by
    change (separationIndices0 ++ separationIndices4 ++ separationIndices8 ++ separationIndices12 ++ separationIndices16 ++ separationIndices20 ++ separationIndices24 ++ separationIndices28 ++ separationIndices32 ++ separationIndices36 ++ separationIndices40 ++ separationIndices44 ++ separationIndices45 ++ separationIndices46 ++ separationIndices47 ++ separationIndices48).all
      (fun k => (List.range entries.length).all (separate k)) = true
    simp only [List.all_append, separation0, separation4, separation8, separation12, separation16, separation20, separation24, separation28, separation32, separation36, separation40, separation44, separation45, separation46, separation47, separation48, Bool.and_self]
  have hi := List.all_eq_true.mp ha i.val (List.mem_range.mpr i.isLt)
  have hj := List.all_eq_true.mp hi j.val (List.mem_range.mpr j.isLt)
  rw [separate_of_iso i j h iso] at hj
  contradiction


end AndresRezan.ConnectedCensus
