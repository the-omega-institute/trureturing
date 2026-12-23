/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueRow
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueRow
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueRows.tagAt_eq
   digest: Degree tags are isomorphism invariants, and each row records its least positive multiplicity step. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.WitnessTables
import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.EightNumerical

namespace AndresRezan.ConnectedCensus
open SimpleGraph
open scoped BigOperators

abbrev Entry := Σ n : ℕ, Labels n

def degreeTag (a : Entry) : ℕ × ℕ :=
  (a.1, ∑ v : Fin a.1, 8 ^ (graphOf a.2).degree v)

theorem degreeTag_eq_of_iso (a b : Entry) (i : graphOf a.2 ≃g graphOf b.2) :
    degreeTag a = degreeTag b := by
  apply Prod.ext
  · simpa [degreeTag] using Fintype.card_congr i.toEquiv
  · exact Fintype.sum_equiv i.toEquiv _ _ (fun v ↦ congrArg (8 ^ ·) (i.degree_eq v).symm)

def entryWeight (a : Entry) : ℕ × ℕ :=
  let k := if localFast a.2 then 1 else 2
  (k * edgeCount a.2, k * a.1)

end AndresRezan.ConnectedCensus
