/- GID: D5/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/MedicoConvexSubgraph
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Medico vertices descend to nonempty geodesically convex subgraphs. -/

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Nat.Find

/-!
# Medico vertices in convex subgraphs

Source: arXiv:2304.06453v1, §5.1, Problem 3.
A closest vertex to the ambient medico is a medico in the convex subgraph.
The proof uses the least attained natural distance, so the carrier may be infinite.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.MedicoConvexSubgraph

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Membership in the shortest-path interval from `a` to `b`. -/
def Between (G : SimpleGraph V) (a z b : V) : Prop :=
  G.dist a z + G.dist z b = G.dist a b

/-- A common vertex of the three pairwise shortest-path intervals. -/
def Median (G : SimpleGraph V) (a x y z : V) : Prop :=
  Between G a z x ∧ Between G a z y ∧ Between G x z y

/-- A vertex admitting a unique median with every pair forming a distinct triple. -/
def Medico (G : SimpleGraph V) (a : V) : Prop :=
  ∀ ⦃x y : V⦄, a ≠ x → a ≠ y → x ≠ y → ∃! z, Median G a x y z

private def IntervalClosed (G : SimpleGraph V) (s : Set V) : Prop :=
  ∀ ⦃x y z⦄, x ∈ s → y ∈ s → Between G x z y → z ∈ s

private theorem closest_point (hconn : G.Connected) {s : Set V} (hs : IntervalClosed G s)
    {μ v : V} (hμ : Medico G μ) (hv : v ∈ s)
    (hmin : ∀ x ∈ s, G.dist μ v ≤ G.dist μ x) :
    ∀ x ∈ s, Between G μ v x := by
  intro x hx
  by_cases hμv : μ = v
  · subst v
    simp [Between]
  by_cases hvx : v = x
  · subst x
    simp [Between]
  have hμx : μ ≠ x := by
    intro h
    subst x
    have hle := hmin μ hx
    rw [G.dist_self] at hle
    exact hμv (hconn.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle))
  obtain ⟨z, hz, _⟩ := hμ hμv hμx hvx
  have hzs := hs hv hx hz.2.2
  have hle := hmin z hzs
  have hzv : z = v := hconn.dist_eq_zero_iff.mp (by
    have heq := hz.1
    unfold Between at heq
    omega)
  simpa [hzv] using hz.2.1

private theorem median_transport {s : Set V} (hs : IntervalClosed G s)
    {μ v : V} (hμ : Medico G μ)
    (gate : ∀ x ∈ s, Between G μ v x)
    (hμ_inside : μ ∈ s → μ = v) :
    ∀ ⦃x y : V⦄, x ∈ s → y ∈ s → v ≠ x → v ≠ y → x ≠ y →
      ∃! z : s, Median G v x y z := by
  intro x y hx hy hvx hvy hxy
  have hμx : μ ≠ x := fun h => hvx ((hμ_inside (h ▸ hx)).symm.trans h)
  have hμy : μ ≠ y := fun h => hvy ((hμ_inside (h ▸ hy)).symm.trans h)
  obtain ⟨m, hm, huniq⟩ := hμ hμx hμy hxy
  have hms := hs hx hy hm.2.2
  have transfer (z : s) : Median G μ x y z ↔ Median G v x y z := by
    have gx := gate x hx
    have gy := gate y hy
    have gz := gate z z.property
    unfold Between at gx gy gz
    unfold Median Between
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨by omega, by omega, h₃⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨by omega, by omega, h₃⟩
  refine ⟨⟨m, hms⟩, (transfer ⟨m, hms⟩).mp hm, ?_⟩
  intro z hz
  exact Subtype.ext (huniq z ((transfer z).mpr hz))

/-- Every ambient shortest walk between vertices of the subgraph lies in the subgraph. -/
def GeodesicallyConvex (H : G.Subgraph) : Prop :=
  ∀ ⦃x y⦄, x ∈ H.verts → y ∈ H.verts →
    ∀ p : G.Walk x y, p.length = G.dist x y → p.toSubgraph ≤ H

private theorem intervalClosed_of_convex (hconn : G.Connected) {H : G.Subgraph}
    (hH : GeodesicallyConvex H) : IntervalClosed G H.verts := by
  intro x y z hx hy hz
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x z
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist z y
  have hlen : (p.append q).length = G.dist x y := by
    rw [Walk.length_append, hp, hq]
    exact hz
  have hsub := hH hx hy (p.append q) hlen
  rw [Walk.toSubgraph_append] at hsub
  exact (le_trans le_sup_left hsub).1 p.end_mem_verts_toSubgraph

private theorem lift_shortest_walk {H : G.Subgraph} {x y : V} (p : G.Walk x y)
    (hp : p.toSubgraph ≤ H) :
    ∃ q : H.coe.Walk ⟨x, hp.1 p.start_mem_verts_toSubgraph⟩
        ⟨y, hp.1 p.end_mem_verts_toSubgraph⟩, q.length = p.length := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | cons h p ih =>
    have hleft := le_trans le_sup_left hp
    have hright := le_trans le_sup_right hp
    obtain ⟨q, hq⟩ := ih hright
    refine ⟨.cons (hleft.2 (by simp)) q, ?_⟩
    change q.length + 1 = p.length + 1
    rw [hq]

/-- A nonempty geodesically convex subgraph of a connected graph with a medico
vertex is connected and has a medico vertex of its own. -/
theorem convex_subgraph_has_medico (hconn : G.Connected) {μ : V} (hμ : Medico G μ)
    {H : G.Subgraph} (hH : GeodesicallyConvex H) (hne : H.verts.Nonempty) :
    H.coe.Connected ∧ ∃ v : H.verts, Medico H.coe v := by
  classical
  have paths (x y : H.verts) :
      ∃ p : H.coe.Walk x y, p.length = G.dist (x : V) (y : V) := by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (x : V) (y : V)
    obtain ⟨q, hq⟩ := lift_shortest_walk p (hH x.property y.property p hp)
    exact ⟨q, hq.trans hp⟩
  have : Nonempty H.verts := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, hx⟩⟩
  have hi : H.coe.Connected := ⟨fun x y => by
    obtain ⟨p, _⟩ := paths x y
    exact ⟨p⟩⟩
  have dist_eq (x y : H.verts) : H.coe.dist x y = G.dist (x : V) (y : V) := by
    obtain ⟨p, hp⟩ := paths x y
    obtain ⟨q, hq⟩ := hi.exists_walk_length_eq_dist x y
    apply Nat.le_antisymm
    · exact hp ▸ H.coe.dist_le p
    · have hle := G.dist_le (q.map H.hom)
      rw [Walk.length_map, hq] at hle
      exact hle
  have hex : ∃ n : ℕ, ∃ x ∈ H.verts, G.dist μ x = n := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨_, x, hx, rfl⟩
  obtain ⟨v, hv, hvdist⟩ := Nat.find_spec hex
  have hmin (x) (hx : x ∈ H.verts) : G.dist μ v ≤ G.dist μ x := by
    rw [hvdist]
    exact Nat.find_min' hex ⟨x, hx, rfl⟩
  have hμ_inside (h : μ ∈ H.verts) : μ = v :=
    hconn.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (by simpa using hmin μ h))
  have hs := intervalClosed_of_convex hconn hH
  have gate := closest_point hconn hs hμ hv hmin
  refine ⟨hi, ⟨v, hv⟩, ?_⟩
  intro x y hvx hvy hxy
  have huv : ∃! z : H.verts, Median G v x y z :=
    median_transport hs hμ gate hμ_inside x.property y.property
      (fun h => hvx (Subtype.ext h)) (fun h => hvy (Subtype.ext h))
      (fun h => hxy (Subtype.ext h))
  simpa only [Median, Between, dist_eq] using huv

end D5.S3.Combinatorics.Graph.Distances.MedicoConvexSubgraph
