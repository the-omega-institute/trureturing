/- GID: D5/S3/Combinatorics/Graph/Distances/HierarchicalProductAdjacencyTable
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/HierarchicalProductAdjacencyTable
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Simultaneously realized marked-factor rows determine every adjacency entry of the hierarchical product. -/

module

public import D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable
public import Mathlib.Data.Fintype.Option

/-!
# Adjacency tables of hierarchical products

The graph is the generalized hierarchical product of Barrière, Dalfó,
Fiol and Mitjana, with the adjacency-distance constraints of Definition 3.1
in Khan, Hayat and Haidar (arXiv:2612.29991v1). The marked set determines
which individual vertices can have edges across layers.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.Distances.HierarchicalProductAdjacencyTable

open D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension
open D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable
  (Feasible adjacencyEntry cap minimum le_minimum_iff le_two_minima_iff le_cap_sum_iff
    distance_ne_two adjacencyEntry_le_iff)

variable {V I : Type*} [DecidableEq V] [DecidableEq I]

/-- The product has the factor edges within a layer and an edge across
layers only at the same marked vertex over an edge of the layer graph. -/
def hierarchicalProduct (G : SimpleGraph V) (U : Finset V)
    (H : SimpleGraph I) : SimpleGraph (V × I) where
  Adj x y :=
    if x.2 = y.2 then G.Adj x.1 y.1 else x.1 = y.1 ∧ x.1 ∈ U ∧ H.Adj x.2 y.2
  symm := ⟨by
    rintro ⟨x, i⟩ ⟨y, j⟩
    by_cases h : i = j
    · simpa [h] using (G.adj_symm (u := x) (v := y))
    · simp only [Prod.snd, Prod.fst, if_neg h, if_neg h.symm]
      rintro ⟨rfl, hx, hij⟩
      exact ⟨rfl, hx, H.adj_symm hij⟩⟩
  loopless := ⟨by rintro ⟨x, i⟩; simp⟩

variable (G : SimpleGraph V) (U : Finset V) (H : SimpleGraph I)
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

instance hierarchicalProductDecidableRel : DecidableRel (hierarchicalProduct G U H).Adj :=
  fun x y => inferInstanceAs (Decidable
    (if x.2 = y.2 then G.Adj x.1 y.1 else x.1 = y.1 ∧ x.1 ∈ U ∧ H.Adj x.2 y.2))

/-- Each marked vertex is a separate class, and `none` is the unmarked class. -/
abbrev Class (U : Finset V) := Option (↥U)

def vertexClass (x : V) : Class U :=
  if hx : x ∈ U then some ⟨x, hx⟩ else none

/-- The external target presents its marked class over a layer edge. -/
def externalRule (i j : I) (target : Class U) : Class U :=
  if H.Adj i j then target else none

/-- A rule of `none` gives distance two to every class. -/
def externalDistance {C : Type*} [DecidableEq C] (rule landmark : Option C) : ℕ :=
  if rule.isSome ∧ landmark = rule then 1 else 2

private theorem isSome_vertexClass_eq (z x : V) :
    (vertexClass U x).isSome ∧ vertexClass U z = vertexClass U x ↔ z = x ∧ z ∈ U := by
  by_cases hx : x ∈ U <;> by_cases hz : z ∈ U <;>
    simp_all [vertexClass]

private theorem same_adj (i : I) (z x : V) :
    (hierarchicalProduct G U H).Adj (z, i) (x, i) ↔ G.Adj z x := by
  simp [hierarchicalProduct]

private theorem different_adj {i j : I} (h : i ≠ j) (z x : V) :
    (hierarchicalProduct G U H).Adj (z, i) (x, j) ↔
      (externalRule H i j (vertexClass U x)).isSome ∧
        vertexClass U z = externalRule H i j (vertexClass U x) := by
  by_cases he : H.Adj i j <;>
    simp [hierarchicalProduct, h, externalRule, he, isSome_vertexClass_eq]

private theorem same_distance (i : I) (z x : V) :
    adjDistance (hierarchicalProduct G U H) (z, i) (x, i) = adjDistance G z x := by
  simp [adjDistance, same_adj]

private theorem different_distance {i j : I} (h : i ≠ j) (z x : V) :
    adjDistance (hierarchicalProduct G U H) (z, i) (x, j) =
      externalDistance (externalRule H i j (vertexClass U x)) (vertexClass U z) := by
  simp [adjDistance, h, externalDistance, different_adj G U H h]

/-- The two class-indexed vectors and the two class-pair matrices of one row.
Every coordinate belongs to `Fin (k + 1)`. -/
structure Row (C : Type*) (k : ℕ) where
  counts : C → Fin (k + 1)
  within : C → C → Fin (k + 1)
  external : C → C → Fin (k + 1)
  outside : C → Fin (k + 1)

variable [Fintype V]

private def classCount (S : Finset V) (s : Class U) : ℕ :=
  (S.filter fun z => vertexClass U z = s).card

private def targets (t : Class U) : Finset V :=
  Finset.univ.filter fun x => vertexClass U x = t

private def pairs (t u : Class U) : Finset (V × V) :=
  Finset.univ.filter fun xy => xy.1 ≠ xy.2 ∧ vertexClass U xy.1 = t ∧ vertexClass U xy.2 = u

private def localExternal (S : Finset V) (x : V) (rule : Class U) : ℕ :=
  (S.filter fun z => adjDistance G z x ≠ externalDistance rule (vertexClass U z)).card

/-- All coordinates are realized by the same local set. Each empty
minimum is the top element of `Fin (k + 1)`, with value `k`. -/
def signature (k : ℕ) (S : Finset V) : Row (Class U) k where
  counts s := cap k (classCount U S s)
  within t u := minimum k (pairs U t u) fun xy => (distinguishers G S xy.1 xy.2).card
  external t p := minimum k (targets U t) fun x => localExternal G U S x p
  outside t := minimum k (targets U t) fun x => (outside G S x).card

end D5.S3.Combinatorics.Graph.Distances.HierarchicalProductAdjacencyTable
