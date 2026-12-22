/- GID: D5/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/Combinatorics/SimpleGraph/Connectivity/VertexConnectivity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/Combinatorics/SimpleGraph/Connectivity/VertexConnectivity
   mirror-E: none(waiver:external-source-adaptation)
   anchors: []
   utility: none
   digest: Planar-map and permutation machinery for canonical graph layouts. -/

/- Adapted source: https://raw.githubusercontent.com/TauCetiProject/TauCeti/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/SimpleGraph/Connectivity/VertexConnectivity.lean.
License: docs/reports/licenses/TauCeti-LICENSE.txt; upstream copyright and attribution retained.
Changes: selected proof declarations and their source imports, aligned Lean and Mathlib APIs
with the pinned versions, split independent sections and changed D5 import paths.
Retire transplanted declarations when the actual pinned Mathlib supplies equivalent results
and replace their consumers by direct applications of that source. No independent
mathematical novelty or escape credit is claimed for the borrowed proof.
-/

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Minimal
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.Graph.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.Graph.Lattice
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Finite.Sum
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Submonoid.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Abel
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Tactic.TypeStar
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Hom.Lattice
public import Mathlib.Order.SupClosed
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Order.Sublattice
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Tactic.FinCases
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Combinatorics.Quiver.Path.Decomposition
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.WellFounded
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Nodup
public import Mathlib.Combinatorics.Quiver.Cast
public import Mathlib.Combinatorics.Quiver.Subquiver
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Tactic.Positivity
public import D5.S3.Combinatorics.Graph.OneBendUniversal.External.TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Vertex reachability and vertex connectivity of simple graphs

Two vertices `u, v` of a simple graph `G` are `k`-vertex-reachable, `G.IsVertexReachable k u v`,
when they remain reachable after deleting any set of fewer than `k` vertices other than `u` and
`v`; deletion of a set `s` is the subgraph `G.induce sᶜ` induced on the remaining vertices. The
graph is `k`-vertex-connected, `G.IsVertexConnected k`, when it has at least `k + 1` vertices (more
than `k` for finite `k`, infinitely many for `k = ⊤`) and any two vertices are
`k`-vertex-reachable. Thus a single vertex is `0`- but not `1`-vertex-connected,
and the complete graph on `n ≥ 1` vertices is `(n - 1)`- but not `n`-vertex-connected. The numerical
vertex connectivity `G.vertexConnectivity` is the supremum in `ℕ∞` of the natural thresholds at
which `G` is vertex-connected; it is `0` on the empty vertex type and finite on a finite one.

Adjacent vertices are `k`-vertex-reachable for every `k`, since no deletion of other vertices can
separate them. Vertex reachability is therefore not transitive, and for adjacent vertices it
says nothing beyond the single edge. On a finite vertex type, Menger's theorem identifies
`k`-vertex-reachability of any two vertices with the existence of `k` paths pairwise sharing
no vertex other than their ends; both sides hold trivially for equal or adjacent vertices. On a
finite graph with more than `k` vertices,
`k`-vertex-connectivity is the existence of `k` such paths between every two distinct vertices,
adjacent ones included.

Whitney's inequality compares the two connectivity notions: deleting fewer than `k` edges can
be simulated by deleting fewer than `k` vertices, one end of each deleted edge, so a
`k`-vertex-connected graph is `k`-edge-connected and `G.vertexConnectivity ≤ G.edgeConnectivity`.
Together with `SimpleGraph.edgeConnectivity_le_minDegree`, this bounds vertex connectivity by
edge connectivity and edge connectivity by minimum degree on a finite graph with at least two
vertices. The inequality is due to H. Whitney, *Congruent
graphs and the connectivity of graphs*, Amer. J. Math. 54 (1932), 150–168; the proof follows
R. Diestel, *Graph Theory*, Proposition 1.4.2, made local to a pair of vertices.

The definitions follow the proposal
[mathlib4#33355](https://github.com/leanprover-community/mathlib4/pull/33355), and their shape
and API follow Mathlib's `SimpleGraph.IsEdgeReachable` and `SimpleGraph.IsEdgeConnected`. The
numerical invariant follows the multigraph `Graph.edgeConnectivity` in
`TauCeti.Combinatorics.Graph.Connectivity.EdgeConnectivity`, a supremum in `ℕ∞` of natural
thresholds. The vertex count condition is the usual one, as in R. Diestel, *Graph Theory*, 5th
ed., Graduate Texts in Mathematics 173, Springer, 2017, Section 1.4.

## Main definitions

* `SimpleGraph.IsVertexReachable G k u v`: `u` and `v` stay reachable after deleting fewer than
  `k` other vertices.
* `SimpleGraph.IsVertexConnected G k`: `G` has at least `k + 1` vertices, any two of which are
  `k`-vertex-reachable.
* `SimpleGraph.vertexConnectivity G`: the supremum in `ℕ∞` of the natural thresholds at which `G`
  is vertex-connected.

## Main results

* `SimpleGraph.isVertexReachable_one`, `SimpleGraph.isVertexConnected_one`: the threshold `1` is
  reachability, respectively connectedness on at least two vertices.
* `SimpleGraph.isVertexConnected_two_iff`: 2-vertex-connectivity is connectedness on at least
  three vertices with no cut vertex.
* `SimpleGraph.Iso.isVertexReachable_iff`, `SimpleGraph.Iso.isVertexConnected_iff`: vertex
  reachability and connectivity are invariant under graph isomorphism.
* `SimpleGraph.isVertexConnected_iff`: `G` is `k`-vertex-connected exactly when it has at least
  `k + 1` vertices and stays preconnected after deleting fewer than `k` vertices.
* `SimpleGraph.isVertexReachable_of_pairwise_internallyDisjoint`: `k` walks pairwise sharing no
  vertex other than their ends make their ends `k`-vertex-reachable.
* `SimpleGraph.isVertexConnected_iff_le_vertexConnectivity`: on a nonempty vertex type, the
  numerical invariant records exactly the thresholds at which `G` is vertex-connected.
* `SimpleGraph.vertexConnectivity_add_one_le_card`: on a nonempty vertex type, `κ + 1` is at
  most the number of vertices, where `κ` is the vertex connectivity.
* `SimpleGraph.vertexConnectivity_top`: the complete graph has vertex connectivity
  `ENat.card V - 1`.
* `SimpleGraph.IsVertexConnected.isEdgeConnected`,
  `SimpleGraph.vertexConnectivity_le_edgeConnectivity`: **Whitney's inequality**: a
  `k`-vertex-connected graph is `k`-edge-connected, so vertex connectivity is at most edge
  connectivity. No finiteness assumption is needed.
* `SimpleGraph.isVertexReachable_iff_exists_paths`: **Menger's theorem**, predicate form.
* `SimpleGraph.isVertexConnected_iff_forall_exists_paths`: the **global form of Menger's
  theorem**: on a vertex type `V` with `k < Nat.card V` (which forces `V` to be finite),
  `k`-vertex-connectivity is the existence of `k` distinct internally disjoint paths between every
  two distinct vertices.
* `SimpleGraph.Walk.reachable_induce_coe_of_mem_support`,
  `SimpleGraph.Walk.reachable_start_induce_coe`: lifting walks in `G` with `toSubgraph ≤ K` to
  reachability in induced subgraphs of `K.coe`.
* `SimpleGraph.reachable_induce_compl_of_mem_verts_toSubgraph_of_encard_le_one`: after deleting at
  most one vertex of `K`, every remaining vertex of a path in `K` between two vertices of a
  subgraph `L ≤ K` is joined to a remaining vertex of `L`.
* `SimpleGraph.Walk.IsCycle.isVertexConnected_two_toSubgraph`: the subgraph traced by a cycle is
  `2`-vertex-connected, with no finiteness assumption.

## Implementation notes

The Menger statements are derived from the witness forms in
`TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger`. For adjacent vertices `s` and `t` of a
`k`-vertex-connected graph, `SimpleGraph.exists_paths_vertexSeparator_card_add_one_eq` gives
`#X + 1` paths together with a set `X` separating `s` from `t` after the edge `s(s, t)` is deleted.
If `#X + 1 < k`, some vertex `w` lies outside `X ∪ {s, t}`, and deleting `X` together with `t`, or
with `s`, leaves `w` reachable from `s`, or from `t`, by walks avoiding the edge `s(s, t)`; so `X`
does not separate `s` from `t`. Hence `k ≤ #X + 1`.
-/

public section

open Finset

universe u

namespace SimpleGraph

variable {V : Type u} {G H : SimpleGraph V} {k l : ℕ∞} {u v w : V}

/-! ### Vertex reachability -/

variable (G k u v) in
/-- Two vertices are `k`-vertex-reachable if they remain reachable after deleting any set of fewer
than `k` vertices other than themselves. -/
def IsVertexReachable : Prop :=
  ∀ ⦃s : Set V⦄, s.encard < k → (hu : u ∉ s) → (hv : v ∉ s) →
    (G.induce sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩

theorem isVertexReachable_def : G.IsVertexReachable k u v ↔
    ∀ ⦃s : Set V⦄, s.encard < k → (hu : u ∉ s) → (hv : v ∉ s) →
      (G.induce sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  Iff.rfl

/-- Vertex reachability through walks: after deleting fewer than `k` vertices other than `u` and
`v`, some walk from `u` to `v` avoids the deleted vertices. -/
theorem isVertexReachable_iff_exists_walk : G.IsVertexReachable k u v ↔
    ∀ ⦃s : Set V⦄, s.encard < k → u ∉ s → v ∉ s → ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∉ s := by
  simp only [isVertexReachable_def, reachable_induce_iff, Set.mem_compl_iff]

/-- Vertex reachability at a smaller threshold follows from vertex reachability at a larger
one. -/
@[gcongr]
theorem IsVertexReachable.anti (hkl : k ≤ l) (h : G.IsVertexReachable l u v) :
    G.IsVertexReachable k u v :=
  fun _ hs ↦ h (hs.trans_le hkl)

/-- Reachability is `1`-vertex-reachability. -/
@[simp]
theorem isVertexReachable_one : G.IsVertexReachable 1 u v ↔ G.Reachable u v := by
  simp [isVertexReachable_iff_exists_walk, Reachable]

theorem IsVertexReachable.reachable (hk : k ≠ 0) (h : G.IsVertexReachable k u v) :
    G.Reachable u v :=
  isVertexReachable_one.mp (h.anti (Order.one_le_iff_ne_zero.mpr hk))

namespace Iso

end Iso

/-! ### Vertex connectivity -/

variable (G k) in
/-- A graph is `k`-vertex-connected if it has at least `k + 1` vertices and any two vertices are
`k`-vertex-reachable. For finite `k` this asks for more than `k` vertices; for `k = ⊤` it asks for
infinitely many. -/
def IsVertexConnected : Prop :=
  k + 1 ≤ ENat.card V ∧ ∀ u v, G.IsVertexReachable k u v

/-- A graph is `k`-vertex-connected exactly when it has at least `k + 1` vertices and stays
preconnected after deleting any set of fewer than `k` vertices. -/
theorem isVertexConnected_iff : G.IsVertexConnected k ↔
    k + 1 ≤ ENat.card V ∧ ∀ ⦃s : Set V⦄, s.encard < k → (G.induce sᶜ).Preconnected :=
  and_congr_right fun _ ↦ ⟨fun h _ hs ⟨u, hu⟩ ⟨v, hv⟩ ↦ h u v hs hu hv,
    fun h u v _ hs hu hv ↦ h hs ⟨u, hu⟩ ⟨v, hv⟩⟩

theorem IsVertexConnected.add_one_le_card (h : G.IsVertexConnected k) : k + 1 ≤ ENat.card V :=
  h.1

/-- A vertex-connected graph on a finite vertex type has more vertices than its finite
connectivity threshold. -/
theorem IsVertexConnected.add_one_le_natCard [Finite V] {n : ℕ}
    (h : G.IsVertexConnected n) : n + 1 ≤ Nat.card V := by
  have hcard := h.add_one_le_card
  rw [ENat.card_eq_coe_natCard] at hcard
  exact_mod_cast hcard

namespace Iso

end Iso

theorem IsVertexConnected.nonempty (h : G.IsVertexConnected k) : Nonempty V :=
  (ENat.one_le_card_iff_nonempty V).1 (le_add_self.trans h.1)

theorem IsVertexConnected.preconnected (hk : k ≠ 0) (h : G.IsVertexConnected k) :
    G.Preconnected :=
  fun u v ↦ (h.2 u v).reachable hk

theorem IsVertexConnected.connected (hk : k ≠ 0) (h : G.IsVertexConnected k) : G.Connected :=
  (connected_iff G).2 ⟨h.preconnected hk, h.nonempty⟩

/-! ### Subgraph walks and cycle connectivity -/

/-! ### The numerical invariant -/

/-! ### Menger's theorem -/

/-! ### Whitney's inequality -/

end SimpleGraph
