/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/CutCertificates
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/CutCertificates
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal000.terminal9_0_usable
   digest: A separating cut or a failed local-witness test proves that a representative is unusable at deficit eight. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.WitnessTables

namespace AndresRezan.ConnectedCensus
open SimpleGraph

theorem unusable_of_cut {n : ℕ} (l : Labels n) (s : List (Fin n)) (u v : Fin n)
    (hu : u ∈ s) (hv : v ∉ s)
    (hcut : ∀ a b, (graphOf l).Adj a b → (a ∈ s ↔ b ∈ s)) :
    usableFast 8 l = false := by
  have hc : ¬ (graphOf l).Connected := by
    intro h
    obtain ⟨w⟩ := h.preconnected u v
    have hw {a b} (p : (graphOf l).Walk a b) : a ∈ s → b ∈ s := by
      induction p with
      | nil => exact id
      | cons ha _ ih => exact fun hmem => ih ((hcut _ _ ha).mp hmem)
    exact hv (hw w hu)
  simp [usableFast, hc]

theorem unusable_of_nonlocal {n : ℕ} (l : Labels n)
    (h : localFast l = false) (he : ¬ 2 * edgeCount l ≤ 8) :
    usableFast 8 l = false := by
  simp [usableFast, h, he]

end AndresRezan.ConnectedCensus
