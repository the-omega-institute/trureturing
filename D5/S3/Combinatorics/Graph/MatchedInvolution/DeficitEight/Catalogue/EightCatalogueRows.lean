/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueRows
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueRows
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueRows.tags_eq
   digest: Checked connected representatives and their weights form the catalogue for edge deficit eight. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueRows00
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueRows06
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueRows12
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueRows18
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueRows24
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueRows30
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueRows36
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueRows42
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.CatalogueRows48

namespace AndresRezan.ConnectedCensus
open SimpleGraph
open scoped BigOperators

def entries : List Entry := rows0 ++ rows6 ++ rows12 ++ rows18 ++ rows24 ++ rows30 ++ rows36 ++ rows42 ++ rows48

def tags : List (ℕ × ℕ) := tags0 ++ tags6 ++ tags12 ++ tags18 ++ tags24 ++ tags30 ++ tags36 ++ tags42 ++ tags48

theorem tags_eq : entries.map degreeTag = tags := by
  simp only [entries, tags, List.map_append, tags_eq0, tags_eq6, tags_eq12, tags_eq18, tags_eq24, tags_eq30, tags_eq36, tags_eq42, tags_eq48]

theorem weights_eq_entries : entries.map entryWeight = weights := by
  simp only [entries, List.map_append, weights_eq0, weights_eq6, weights_eq12, weights_eq18, weights_eq24, weights_eq30, weights_eq36, weights_eq42, weights_eq48]
  rfl

def tagAt (i : Fin entries.length) : ℕ × ℕ :=
  tags.get ⟨i.val, by exact i.isLt⟩

theorem tagAt_eq (i : Fin entries.length) : tagAt i = degreeTag (entries.get i) := by
  have h := congrArg (fun l : List (ℕ × ℕ) ↦ l[i.val]?) tags_eq
  simpa [tagAt, List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem
    (show i.val < tags.length from i.isLt)] using h.symm


end AndresRezan.ConnectedCensus
