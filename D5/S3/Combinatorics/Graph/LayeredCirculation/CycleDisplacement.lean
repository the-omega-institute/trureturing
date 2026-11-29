/- GID: D5/S3/Combinatorics/Graph/LayeredCirculation/CycleDisplacement
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/LayeredCirculation/CycleDisplacement
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Root walk offsets make shifted edge displacements generate the directed cycle subgroup. -/

import D5.S3.Combinatorics.Graph.LayeredCirculation.SupplierDual
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Submonoid.BigOperators
import OmegaBuild.Commands

compile_only_with_mathlib

/-!
# Cycle displacement under a change of vertex coordinates

Walks are directed and retain their edge labels, so parallel edges may carry
different displacements. A change of vertex coordinates leaves the weight of
every closed walk invariant.
-/

namespace Maths.EdgeGraph

open Maths.MaxPlusPotential (walkWeight walkWeight_concat)

variable {V E A : Type*} [AddCommGroup A]

/-- Edge displacement in the vertex coordinates `x ↦ x - h v`. -/
def shiftedDisplacement (G : EdgeGraph V E) (d : E → A) (h : V → A) (e : E) : A :=
  d e + h (G.source e) - h (G.target e)

/-- Original displacements of closed directed walks, based at any vertex. -/
def closedWalkDisplacements (G : EdgeGraph V E) (d : E → A) : Set A :=
  {a | ∃ (v : V) (p : G.Walk v v), walkWeight d p = a}

private theorem walkWeight_shiftedDisplacement (G : EdgeGraph V E) (d : E → A)
    (h : V → A) {u v : V} (p : G.Walk u v) :
    walkWeight (shiftedDisplacement G d h) p = walkWeight d p + h u - h v := by
  induction p with
  | nil => simp [walkWeight, Walk.edges]
  | concat p e legal ih =>
      simp only [walkWeight_concat, ih]
      rw [shiftedDisplacement, legal]
      abel

/-- In a strongly connected directed graph, shifting by the displacements of
chosen walks from `root` gives edge generators for the original cycle subgroup. -/
theorem closure_range_shiftedDisplacement_eq_closure_closedWalkDisplacements
    (G : EdgeGraph V E) (d : E → A) (root : V) (paths : ∀ v, G.Walk root v)
    (returns : ∀ v : V, Nonempty (G.Walk v root)) :
    AddSubgroup.closure
        (Set.range (shiftedDisplacement G d (fun v => walkWeight d (paths v)))) =
      AddSubgroup.closure (closedWalkDisplacements G d) := by
  let h (v : V) : A := walkWeight d (paths v)
  change AddSubgroup.closure (Set.range (shiftedDisplacement G d h)) =
    AddSubgroup.closure (closedWalkDisplacements G d)
  apply le_antisymm
  · refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨e, rfl⟩
    obtain ⟨returnPath⟩ := returns (G.target e)
    let withEdge : G.Walk root root :=
      ((paths (G.source e)).concat e rfl).append returnPath
    let withoutEdge : G.Walk root root := (paths (G.target e)).append returnPath
    have withEdge_mem : walkWeight d withEdge ∈
        AddSubgroup.closure (closedWalkDisplacements G d) :=
      AddSubgroup.subset_closure ⟨root, withEdge, rfl⟩
    have withoutEdge_mem : walkWeight d withoutEdge ∈
        AddSubgroup.closure (closedWalkDisplacements G d) :=
      AddSubgroup.subset_closure ⟨root, withoutEdge, rfl⟩
    have difference : walkWeight d withEdge - walkWeight d withoutEdge =
        shiftedDisplacement G d h e := by
      simp only [withEdge, withoutEdge, walkWeight, Walk.edges_append,
        Walk.edges_concat, List.map_append, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, add_zero,
        walkWeight_concat, shiftedDisplacement, h]
      abel
    rw [← difference]
    exact (AddSubgroup.closure (closedWalkDisplacements G d)).sub_mem
      withEdge_mem withoutEdge_mem
  · refine (AddSubgroup.closure_le _).2 ?_
    intro a ha
    change ∃ (v : V) (p : G.Walk v v), walkWeight d p = a at ha
    obtain ⟨v, p, rfl⟩ := ha
    have closed_weight :
        walkWeight (shiftedDisplacement G d h) p = walkWeight d p := by
      simpa only [add_sub_cancel_right] using walkWeight_shiftedDisplacement G d h p
    rw [← closed_weight]
    change (p.edges.map (shiftedDisplacement G d h)).sum ∈
      AddSubgroup.closure (Set.range (shiftedDisplacement G d h))
    apply list_sum_mem
    intro a ha
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
    exact AddSubgroup.subset_closure ⟨e, rfl⟩

end Maths.EdgeGraph
