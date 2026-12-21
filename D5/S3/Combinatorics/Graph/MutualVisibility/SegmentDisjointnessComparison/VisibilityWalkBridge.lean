/- GID: D5/S3/Combinatorics/Graph/MutualVisibility/SegmentDisjointnessComparison/VisibilityWalkBridge
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:formal-unit-only)
   anchors: []
   utility: none
   digest: Transfer of certified walks and visibility into the real host graphs. -/

import D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilityCertificate
import D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilitySourceBridge
import D5.S3.Combinatorics.Graph.MutualVisibility.Model
import Batteries.Tactic.OpenPrivate

/-! Transfer the finite walk and visibility predicates to the original Mathlib host graph. -/

set_option autoImplicit false

namespace VisibilitySourceBridge

open private FivePointVisibility.edge_symm FivePointVisibility.edge_irrefl FivePointVisibility.occupied_pack
  from D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilityCertificate
open private segmentGraph_A segmentGraph_B from D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilitySourceBridge

open FivePointVisibility (V Mask edge occupied Shortest See Mutual Outer Dual)

local notation "FiniteWalk" => FivePointVisibility.Walk
local notation "Visible" => D5.S3.Combinatorics.Graph.MutualVisibility.Visible

/-- The simple graph of the certificate's Boolean adjacency test. -/
def certificateGraph (es : List (V × V)) : SimpleGraph V where
  Adj u v := edge es u v = true
  symm := ⟨fun u v h => FivePointVisibility.edge_symm es u v ▸ h⟩
  loopless := ⟨fun u h => by simp [FivePointVisibility.edge_irrefl] at h⟩

private theorem expectedGraph_eq_certificateGraph (es : List (V × V)) :
    expectedGraph es = certificateGraph es := by
  ext u v
  simp [expectedGraph, certificateGraph, FivePointVisibility.edge]

private theorem segmentGraph_A_certificate :
    segmentGraph VisibilityGeometry.pointsA = certificateGraph FivePointVisibility.edgesA :=
  segmentGraph_A.trans (expectedGraph_eq_certificateGraph _)

private theorem segmentGraph_B_certificate :
    segmentGraph VisibilityGeometry.pointsB = certificateGraph FivePointVisibility.edgesB :=
  segmentGraph_B.trans (expectedGraph_eq_certificateGraph _)

def occupiedVertices (m : Mask) : Finset V :=
  Finset.univ.filter fun v => occupied m v = true

@[simp] private theorem mem_occupiedVertices (m : Mask) (v : V) :
    v ∈ occupiedVertices m ↔ occupied m v = true := by
  simp [occupiedVertices]

private theorem occupiedVertices_surjective : Function.Surjective occupiedVertices := by
  intro S
  refine ⟨FivePointVisibility.pack S.toList, Finset.ext fun v => ?_⟩
  rw [mem_occupiedVertices, FivePointVisibility.occupied_pack, Finset.mem_toList]

section

variable {es : List (V × V)} {G : SimpleGraph V}
  (hEdge : ∀ u v, edge es u v = true ↔ G.Adj u v)

include hEdge in
private theorem walk_iff {u v : V} {n : Nat} {l : List V} :
    FiniteWalk es u v n l ↔ ∃ p : G.Walk u v, p.length = n ∧ p.support = l := by
  constructor
  · intro h
    induction h with
    | nil u => exact ⟨.nil, rfl, rfl⟩
    | @cons u w v n l h _ ih =>
      obtain ⟨p, hlen, hsupp⟩ := ih
      exact ⟨.cons ((hEdge u w).mp h) p, congrArg (· + 1) hlen, congrArg (List.cons u) hsupp⟩
  · rintro ⟨p, rfl, rfl⟩
    induction p with
    | nil => exact .nil _
    | cons h _ ih => exact .cons ((hEdge _ _).mpr h) ih

include hEdge in
private theorem shortest_iff_dist {u v : V} {n : Nat} {l : List V}
    (h : FiniteWalk es u v n l) : Shortest es u v n ↔ n = G.dist u v := by
  obtain ⟨p, hp, _⟩ := (walk_iff hEdge).mp h
  constructor
  · intro hmin
    obtain ⟨q, hq⟩ := (show G.Reachable u v from ⟨p⟩).exists_walk_length_eq_dist
    apply Nat.le_antisymm
    · rw [← hq]
      exact hmin _ _ ((walk_iff hEdge).mpr ⟨q, rfl, rfl⟩)
    · rw [← hp]
      exact G.dist_le p
  · intro hdist k support hw
    obtain ⟨q, hq, _⟩ := (walk_iff hEdge).mp hw
    exact hdist.symm ▸ hq ▸ G.dist_le q

/-- Two vertices have a shortest walk with no occupied vertex except its endpoints. -/
def Sees (G : SimpleGraph V) (S : Finset V) (u v : V) : Prop :=
  ∃ p : G.Walk u v, p.length = G.dist u v ∧
    ∀ z ∈ p.support, z ∈ S → z = u ∨ z = v

include hEdge in
private theorem see_iff {m : Mask} {S : Finset V}
    (hOccupied : ∀ w, occupied m w = true ↔ w ∈ S) (u v : V) :
    See es m u v ↔ Sees G S u v := by
  constructor
  · rintro ⟨n, support, hwalk, hmin, hclear⟩
    obtain ⟨p, hp, rfl⟩ := (walk_iff hEdge).mp hwalk
    exact ⟨p, hp.trans ((shortest_iff_dist hEdge hwalk).mp hmin),
      fun w hw hm => hclear w hw ((hOccupied w).mpr hm)⟩
  · rintro ⟨p, hp, hclear⟩
    have hwalk := (walk_iff hEdge).mpr ⟨p, rfl, rfl⟩
    exact ⟨p.length, p.support, hwalk, (shortest_iff_dist hEdge hwalk).mpr hp,
      fun w hw hm => hclear w hw ((hOccupied w).mp hm)⟩

private theorem sees_symm {S : Finset V} {u v : V} (h : Sees G S u v) :
    Sees G S v u := by
  obtain ⟨p, hp, hclear⟩ := h
  refine ⟨p.reverse, ?_, ?_⟩
  · rw [SimpleGraph.Walk.length_reverse, G.dist_comm]
    exact hp
  · intro z hz hm
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    exact (hclear z hz hm).symm

private theorem sees_all_distinct {S : Finset V} {R : V → V → Prop}
    (hSymm : ∀ u v, R u v → R v u)
    (h : ∀ u v, u < v → R u v → Sees G S u v) :
    ∀ u v, u ≠ v → R u v → Sees G S u v := by
  intro u v huv hr
  rcases lt_or_gt_of_ne huv with huv | hvu
  · exact h u v huv hr
  · exact sees_symm (h v u hvu (hSymm u v hr))

include hEdge in
private theorem mutual_iff_visible {m : Mask} {S : Finset V}
    (hOccupied : ∀ w, occupied m w = true ↔ w ∈ S) :
    Mutual es m ↔ Visible G S := by
  constructor
  · intro h u hu v hv huv
    exact sees_all_distinct (R := fun u v => u ∈ S ∧ v ∈ S)
      (fun _ _ hr => ⟨hr.2, hr.1⟩)
      (fun x y hxy hmem => (see_iff hEdge hOccupied x y).mp
        (h x y hxy ((hOccupied x).mpr hmem.1) ((hOccupied y).mpr hmem.2)))
      u v huv ⟨hu, hv⟩
  · intro h u v huv hu hv
    exact (see_iff hEdge hOccupied u v).mpr
      (h u ((hOccupied u).mp hu) v ((hOccupied v).mp hv) huv.ne)

include hEdge in
private theorem outer_iff {m : Mask} {S : Finset V}
    (hOccupied : ∀ w, occupied m w = true ↔ w ∈ S) :
    Outer es m ↔ ∀ u v, u ≠ v → (u ∈ S ∨ v ∈ S) → Sees G S u v := by
  constructor
  · intro h
    apply sees_all_distinct (fun _ _ hr => hr.symm)
    intro u v huv hmem
    exact (see_iff hEdge hOccupied u v).mp
      (h u v huv (hmem.imp (hOccupied u).mpr (hOccupied v).mpr))
  · intro h u v huv hmem
    exact (see_iff hEdge hOccupied u v).mpr
      (h u v huv.ne (hmem.imp (hOccupied u).mp (hOccupied v).mp))

include hEdge in
private theorem dual_iff {m : Mask} {S : Finset V}
    (hOccupied : ∀ w, occupied m w = true ↔ w ∈ S) :
    Dual es m ↔ ∀ u v, u ≠ v → (u ∈ S ↔ v ∈ S) → Sees G S u v := by
  have same (u v : V) : occupied m u = occupied m v ↔ (u ∈ S ↔ v ∈ S) := by
    rw [← hOccupied u, ← hOccupied v, Bool.eq_iff_iff]
  constructor
  · intro h
    apply sees_all_distinct (fun _ _ hr => hr.symm)
    intro u v huv hmem
    exact (see_iff hEdge hOccupied u v).mp (h u v huv ((same u v).mpr hmem))
  · intro h u v huv hmem
    exact (see_iff hEdge hOccupied u v).mpr (h u v huv.ne ((same u v).mp hmem))

end

end VisibilitySourceBridge
