/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueDegreeChecks
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueDegreeChecks
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueDegreeChecks.degreeByList_eq
   digest: Checked connected representatives and their weights form the catalogue for edge deficit eight. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.EightCatalogueRow
import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus
open SimpleGraph
open scoped BigOperators

def degreeByList {n : ℕ} (l : Labels n) (u : Fin n) : ℕ :=
  ((List.finRange n).filter (adjacent l u)).length

theorem degreeByList_eq {n : ℕ} (l : Labels n) (u : Fin n) :
    degreeByList l u = (graphOf l).degree u := by
  have he : ((List.finRange n).filter (adjacent l u)).toFinset = (graphOf l).neighborFinset u := by
    ext v
    simp [adjacent_iff]
  rw [← card_neighborFinset_eq_degree, ← he,
    List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  rfl

def degreeTagByList (a : Entry) : ℕ × ℕ :=
  (a.1, ∑ v : Fin a.1, 8 ^ degreeByList a.2 v)

theorem degreeTag_eq_by_list : degreeTag = degreeTagByList := by
  funext a
  simp only [degreeTag, degreeTagByList, degreeByList_eq]

end AndresRezan.ConnectedCensus
