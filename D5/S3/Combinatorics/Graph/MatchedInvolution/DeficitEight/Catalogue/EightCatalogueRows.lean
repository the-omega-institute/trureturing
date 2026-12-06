/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueRows
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueRows
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueRows.tagAt_eq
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

theorem weights_eq_entries : entries.map entryWeight = weights := by
  simp only [entries, List.map_append, weights_eq0, weights_eq6, weights_eq12, weights_eq18, weights_eq24, weights_eq30, weights_eq36, weights_eq42, weights_eq48]
  rfl

def tagAt (i : Fin entries.length) : ℕ × ℕ :=
  tags.get ⟨i.val, by exact i.isLt⟩

theorem tagAt_eq (i : Fin entries.length) : tagAt i = degreeTag (entries.get i) := by
  have tags0_checked : rows0.map degreeTag = tags0 := by decide +kernel
  have tags6_checked : rows6.map degreeTag = tags6 := by decide +kernel
  have tags12_checked : rows12.map degreeTag = tags12 := by decide +kernel
  have tags18_checked : rows18.map degreeTag = tags18 := by decide +kernel
  have tags24_checked : rows24.map degreeTag = tags24 := by decide +kernel
  have tags30_checked : rows30.map degreeTag = tags30 := by
    rw [degreeTag_eq_by_list]
    decide +kernel
  have tags36_checked : rows36.map degreeTag = tags36 := by
    rw [degreeTag_eq_by_list]
    decide +kernel
  have tags42_checked : rows42.map degreeTag = tags42 := by
    rw [degreeTag_eq_by_list]
    decide +kernel
  have tags48_checked : rows48.map degreeTag = tags48 := by
    rw [degreeTag_eq_by_list]
    decide +kernel
  have checked : entries.map degreeTag = tags := by
    simp only [entries, tags, List.map_append,
      tags0_checked, tags6_checked, tags12_checked, tags18_checked, tags24_checked, tags30_checked, tags36_checked, tags42_checked, tags48_checked]
  have h := congrArg (fun l : List (ℕ × ℕ) ↦ l[i.val]?) checked
  simpa [tagAt, List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem
    (show i.val < tags.length from i.isLt)] using h.symm


end AndresRezan.ConnectedCensus
