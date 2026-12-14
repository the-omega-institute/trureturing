/- GID: D5/S3/Combinatorics/CaroDegreeMonotoneExtremalRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/CaroDegreeMonotoneExtremalRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/CaroDegreeMonotoneExtremalRefutation.claim; result=D5/S3/Combinatorics/CaroDegreeMonotoneExtremalRefutation.result; claim=D5/S3/Combinatorics/CaroDegreeMonotoneExtremalRefutation.claim
   digest: A connected graph of order 49 exceeds the distinct-part benchmark by three edges. -/

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.Chain
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.CaroDegreeMonotoneExtremalRefutation

open SimpleGraph

/-- The papers count the vertices of a simple path. Their inequalities use ambient degrees. -/
def HasDegreeMonotonePathBound {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (r : ℕ) : Prop :=
  ∀ (u v : Fin n) (p : G.Walk u v), p.IsPath →
    ((p.support.IsChain fun a b => G.degree a ≤ G.degree b) ∨
      (p.support.IsChain fun a b => G.degree b ≤ G.degree a)) →
    p.support.length ≤ r

/-- Successive half-open intervals have sizes 3, 4, 5, 6, 7, 7, 8 and 9. -/
private def part (v : Fin 49) : Fin 8 :=
  if v.val < 3 then 0
  else if v.val < 7 then 1
  else if v.val < 12 then 2
  else if v.val < 18 then 3
  else if v.val < 25 then 4
  else if v.val < 32 then 5
  else if v.val < 40 then 6
  else 7

/-- Endpoints use the starts 25, 32 and 40 for the parts A, B and C. -/
private def deletedEdges : List (Fin 49 × Fin 49) :=
  [(25, 32), (26, 33), (27, 34),
   (28, 40), (29, 41), (30, 42), (31, 43),
   (35, 44), (36, 45), (37, 46), (38, 47), (39, 48)]

/-- Complete multipartite adjacency with the indicated matching removed. -/
def graph : SimpleGraph (Fin 49) where
  Adj u v := part u ≠ part v ∧ (u, v) ∉ deletedEdges ∧ (v, u) ∉ deletedEdges
  symm := fun {u v} h => ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel graph.Adj := fun a b => by
  change Decidable (part a ≠ part b ∧ (a, b) ∉ deletedEdges ∧ (b, a) ∉ deletedEdges)
  infer_instance

private theorem degree_eq (v : Fin 49) : graph.degree v = 46 - (part v).val := by
  revert v
  decide +kernel

private theorem degrees_ne_of_adj {a b : Fin 49} (h : graph.Adj a b) :
    graph.degree a ≠ graph.degree b := by
  rw [degree_eq, degree_eq]
  intro he
  have ha := (part a).isLt
  have hb := (part b).isLt
  exact h.1 (Fin.ext (by omega))

private theorem graph_connected : graph.Connected := by
  apply connected_iff_exists_forall_reachable.mpr
  refine ⟨0, fun v => ?_⟩
  have outside : ∀ w : Fin 49, part w ≠ 0 → graph.Adj 0 w := by decide +kernel
  have inside : ∀ w : Fin 49, part w = 0 → graph.Adj 3 w := by decide +kernel
  by_cases hv : part v = 0
  · exact (outside 3 (by decide)).reachable.trans (inside v hv).reachable
  · exact (outside v hv).reachable

private theorem graph_card_edges : graph.edgeFinset.card = 1024 := by
  have h := graph.sum_degrees_eq_twice_card_edges
  simp only [degree_eq] at h
  have sumDegrees : (∑ v : Fin 49, (46 - (part v).val)) = 2048 := by decide +kernel
  omega

private theorem graph_path_bound : HasDegreeMonotonePathBound graph 8 := by
  intro u v p _ hmono
  have hAdj := p.isChain_adj_support
  have hnodup : (p.support.map part).Nodup := by
    rcases hmono with h | h
    · have hs : (p.support.map part).IsChain (· > ·) := by
        rw [List.isChain_map]
        apply (hAdj.and h).imp
        intro a b hab
        have ht := lt_of_le_of_ne hab.2 (degrees_ne_of_adj hab.1)
        rw [degree_eq, degree_eq] at ht
        change (part b).val < (part a).val
        omega
      exact hs.pairwise.imp (fun hgt => ne_of_gt hgt)
    · have hs : (p.support.map part).IsChain (· < ·) := by
        rw [List.isChain_map]
        apply (hAdj.and h).imp
        intro a b hab
        have ht := lt_of_le_of_ne hab.2 (degrees_ne_of_adj hab.1).symm
        rw [degree_eq, degree_eq] at ht
        change (part a).val < (part b).val
        omega
      exact hs.pairwise.imp (fun hlt => ne_of_lt hlt)
  simpa using hnodup.length_le_card

end D5.S3.Combinatorics.CaroDegreeMonotoneExtremalRefutation
