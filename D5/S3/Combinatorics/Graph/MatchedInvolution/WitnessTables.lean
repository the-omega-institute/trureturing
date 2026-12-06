/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/WitnessTables
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/WitnessTables
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows06.weights_eq6
   digest: Explicit vertex assignments certify local edge-moving involutions. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.FastWitness

namespace AndresRezan.ConnectedCensus
open SimpleGraph

theorem localFast_of_witness {n : ℕ} [NeZero n] (l : Labels n)
    (xs : List (Fin n)) (h : witnessFun l (evalChoice xs)) : localFast l = true := by
  obtain ⟨inv, h⟩ := h
  let p := Equiv.ofBijective (evalChoice xs) ⟨inv.injective, inv.surjective⟩
  let i : graphOf l ≃g graphOf l := ⟨p, by
    intro u v
    constructor
    · intro ha
      simpa only [inv u, inv v] using (h (evalChoice xs u) (evalChoice xs v) ha).1
    · intro ha
      exact (h u v ha).1⟩
  exact (localFast_iff l).mpr ⟨i, (edgeFree_iff_endpoints i).mpr ⟨inv, fun {u v} ha => (h u v ha).2⟩⟩

theorem usableFast_of_witness {n : ℕ} [NeZero n] (l : Labels n)
    (xs : List (Fin n))
    (hv : decide ((graphOf l).Connected ∧ (∀ u, ∃ v, (graphOf l).Adj u v) ∧ edgeCount l ≤ 8) = true)
    (hw : witnessFun l (evalChoice xs)) : usableFast 8 l = true := by
  simp only [usableFast, hv, localFast_of_witness l xs hw, Bool.or_true, Bool.true_and]

end AndresRezan.ConnectedCensus
