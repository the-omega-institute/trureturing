/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueSeparation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueSeparation
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueDistinct.entry_unique
   digest: Degree invariance and checked finite isomorphism search separate the catalogue representatives. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue.EightCatalogueRows
import D5.S3.Combinatorics.Graph.MatchedInvolution.TerminalChecks

namespace AndresRezan.ConnectedCensus
open SimpleGraph
open scoped BigOperators

def separate (i j : ℕ) : Bool :=
  if i = j ∨ tags[i]? ≠ tags[j]? then true else
    match entries[i]?, entries[j]? with
    | some a, some b => !isoSearch a.2 b.2
    | _, _ => false

theorem separate_of_iso (i j : Fin entries.length) (h : i ≠ j)
    (iso : graphOf (entries.get i).2 ≃g graphOf (entries.get j).2) :
    separate i.val j.val = false := by
  have hv : i.val ≠ j.val := fun h' => h (Fin.ext h')
  have ht : tagAt i = tagAt j := by rw [tagAt_eq, tagAt_eq, degreeTag_eq_of_iso _ _ iso]
  simp [separate, hv,
    List.getElem?_eq_getElem (show i.val < tags.length from i.isLt),
    List.getElem?_eq_getElem (show j.val < tags.length from j.isLt),
    show tags[i.val] = tags[j.val] from ht]
  exact isoSearch_of_iso iso

end AndresRezan.ConnectedCensus
