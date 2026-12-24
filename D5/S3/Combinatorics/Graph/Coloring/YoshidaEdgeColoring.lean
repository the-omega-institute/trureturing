/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEdgeColoring
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Relate graph adjacency to the Boolean colors of unordered edges. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.Readout

/-! The edge coloring induced by a red graph in Yoshida's Ramsey problem. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEdgeColoring

open YoshidaCycleProbe YoshidaTargetRamsey

/-- Color an unordered pair by whether it is an edge of the red graph. -/
def edgeColoring {n : ℕ} (R : SimpleGraph (Fin n)) [DecidableRel R.Adj] :
    Coloring n :=
  Sym2.lift ⟨fun a b => decide (R.Adj a b), fun a b =>
    Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using R.adj_comm a b)⟩

/-- For distinct vertices, the Boolean color identifies adjacency in the corresponding graph. -/
theorem colorGraph_edge_iff {n : ℕ} (R : SimpleGraph (Fin n))
    [DecidableRel R.Adj] {b : Bool} {a w : Fin n} (hne : a ≠ w) :
    (colorGraph R b).Adj a w ↔ edgeColoring R s(a, w) = b := by
  cases b <;> simp [edgeColoring, colorGraph, hne]

/-- Convert a Boolean edge coloring to the simple graph of its red edges. -/
def redGraph {n : Nat} (c : Coloring n) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ c s(a, b) = true
  symm.symm _ _ h := ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- On distinct vertices, recover the original Boolean color from the red graph. -/
theorem redGraph_color {n : Nat} (c : Coloring n) {b : Bool} {a d : Fin n} (hne : a ≠ d) :
    (colorGraph (redGraph c) b).Adj a d ↔ c s(a, d) = b := by
  cases b <;> simp [colorGraph, redGraph, hne]

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEdgeColoring
