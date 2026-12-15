/- GID: D5/S3/Combinatorics/Graph/VertexConnectivity/PrimeDegreeAtoms
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/VertexConnectivity/PrimeDegreeAtoms
   mirror-E: none(waiver:no-computational-evidence)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Maps, mathlib/module/Mathlib.Algebra.BigOperators.Group.Finset.Basic, mathlib/module/Mathlib.Data.Finset.Powerset, mathlib/module/Mathlib.Data.Nat.Prime.Defs]
   utility: none
   digest: Atom coverage in prime degree and factorization of atom boundaries. -/

import D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Prime.Defs

/-!
# Atoms in prime-degree graphs

In a connected regular graph of prime degree with at most two unordered edge orbits,
the atoms cover all vertices whenever vertex connectivity is below the degree.
With atom coverage, a fragment boundary splits into whole atoms of equal size.
These facts support the degree-13 case of the question of Nino Bašić and Primož Potočnik
in *Connectivity of graphs with two edge orbits*, [arXiv:2612.18646v1](https://arxiv.org/abs/2612.18646v1), §6.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.VertexConnectivity

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.MutualVisibility (connectivity_le_cut vertexConnectivity)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]

/-- Every boundary vertex of a nonsingleton atom has at least two neighbors in the atom. -/
private theorem one_lt_card_inter_neighborFinset {A : Finset V} (hA : IsAtom G A)
    (hsize : 1 < A.card) {w : V} (hw : w ∈ boundary G A) :
    1 < (A ∩ G.neighborFinset w).card := by
  by_contra hcount
  obtain ⟨_, b, hbA, hbw⟩ := mem_boundary.mp hw
  let B := A.erase b
  have hBcard : B.card + 1 = A.card := card_erase_add_one hbA
  have hB : B.Nonempty := card_pos.mp (by omega)
  have hFar : (opposite G B).Nonempty := by
    obtain ⟨x, hx⟩ := hA.1.2.1
    refine ⟨x, mem_opposite.mpr ?_⟩
    intro hxB
    apply mem_opposite.mp hx
    rcases mem_closure.mp hxB with hxB | ⟨a, haB, hax⟩
    · exact mem_closure.mpr (Or.inl (mem_erase.mp hxB).2)
    · exact mem_closure.mpr (Or.inr ⟨a, (mem_erase.mp haB).2, hax⟩)
  have hwB : w ∉ boundary G B := by
    intro hwB
    obtain ⟨_, a, haB, haw⟩ := mem_boundary.mp hwB
    have ha := mem_erase.mp haB
    apply hcount
    exact one_lt_card.mpr
      ⟨a, mem_inter.mpr ⟨ha.2, (G.mem_neighborFinset w a).mpr haw.symm⟩,
       b, mem_inter.mpr ⟨hbA, (G.mem_neighborFinset w b).mpr hbw.symm⟩, ha.1⟩
  have hsub : boundary G B ⊆ insert b ((boundary G A).erase w) := by
    intro x hx
    by_cases hxb : x = b
    · exact mem_insert.mpr (Or.inl hxb)
    · obtain ⟨hxB, a, haB, hax⟩ := mem_boundary.mp hx
      have hxA : x ∉ A := fun hxA => hxB (mem_erase.mpr ⟨hxb, hxA⟩)
      have hxw : x ≠ w := by
        rintro rfl
        exact hwB hx
      exact mem_insert_of_mem (mem_erase.mpr
        ⟨hxw, mem_boundary.mpr ⟨hxA, a, (mem_erase.mp haB).2, hax⟩⟩)
  have hupper : (boundary G B).card ≤ vertexConnectivity G := calc
    (boundary G B).card ≤ (insert b ((boundary G A).erase w)).card := card_le_card hsub
    _ ≤ ((boundary G A).erase w).card + 1 := card_insert_le _ _
    _ = vertexConnectivity G := (card_erase_add_one hw).trans hA.1.2.2
  have hlower := connectivity_le_cut G (boundary_separates hB hFar)
  have hfragment : IsFragment G B := ⟨hB, hFar, le_antisymm hupper hlower⟩
  exact (not_lt_of_ge (hA.2 B hfragment)) (card_erase_lt_of_mem hbA)

/-- A vertex in a set has degree bounded by the number of other vertices in the set
plus the size of its boundary. -/
theorem degree_le_card_sub_one_add_card_boundary {A : Finset V} {v : V} (hv : v ∈ A) :
    G.degree v ≤ A.card - 1 + (boundary G A).card := by
  have hsub : G.neighborFinset v ⊆ A.erase v ∪ boundary G A := by
    intro u hu
    have hadj := (G.mem_neighborFinset v u).mp hu
    by_cases huA : u ∈ A
    · exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne', huA⟩)
    · exact mem_union_right _ (mem_boundary.mpr ⟨huA, v, hv, hadj⟩)
  calc
    G.degree v = (G.neighborFinset v).card := (G.card_neighborFinset_eq_degree v).symm
    _ ≤ (A.erase v ∪ boundary G A).card := card_le_card hsub
    _ ≤ (A.erase v).card + (boundary G A).card := card_union_le _ _
    _ = A.card - 1 + (boundary G A).card := by rw [card_erase_of_mem hv]

end D5.S3.Combinatorics.Graph.VertexConnectivity

namespace D5.S3.Combinatorics.Graph.VertexConnectivity.PrimeDegreeAtoms

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]

/-- Two unordered edges whose automorphic images cover the edge set. -/
def EdgeOrbitCover (r₁ r₂ : G.edgeSet) : Prop :=
  ∀ e : G.edgeSet,
    (∃ f : G ≃g G, f.mapEdgeSet r₁ = e) ∨ (∃ f : G ≃g G, f.mapEdgeSet r₂ = e)

/-- An edge is internal to an atom if that atom contains both endpoints. -/
def AtomInternalEdge (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet) : Prop :=
  ∃ A : Finset V, IsAtom G A ∧ ∀ v ∈ e.val, v ∈ A

/-- Membership in the union of all atoms. -/
def AtomCovered (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Prop :=
  ∃ A : Finset V, IsAtom G A ∧ v ∈ A

theorem atomInternalEdge_mk_iff {u v : V} (huv : G.Adj u v) :
    AtomInternalEdge G ⟨s(u, v), huv⟩ ↔
      ∃ A : Finset V, IsAtom G A ∧ u ∈ A ∧ v ∈ A := by
  constructor
  · rintro ⟨A, hA, h⟩
    exact ⟨A, hA, h u (Sym2.mem_mk_left u v), h v (Sym2.mem_mk_right u v)⟩
  · rintro ⟨A, hA, hu, hv⟩
    refine ⟨A, hA, ?_⟩
    intro x hx
    change x ∈ s(u, v) at hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hu
    · exact hv

/-- Automorphisms preserve the property of being internal to an atom. -/
private theorem atomInternalEdge_map_iff (f : G ≃g G) (e : G.edgeSet) :
    AtomInternalEdge G (f.mapEdgeSet e) ↔ AtomInternalEdge G e := by
  constructor
  · rintro ⟨A, hA, h⟩
    refine ⟨A.map f.symm.toEquiv.toEmbedding, hA.map f.symm, ?_⟩
    intro v hv
    have hfv : f v ∈ (f.mapEdgeSet e).val := by
      change f v ∈ Sym2.map f e.val
      exact Sym2.mem_map.mpr ⟨v, hv, rfl⟩
    exact Finset.mem_map.mpr ⟨f v, h (f v) hfv, RelIso.symm_apply_apply f v⟩
  · rintro ⟨A, hA, h⟩
    refine ⟨A.map f.toEquiv.toEmbedding, hA.map f, ?_⟩
    intro v hv
    change v ∈ Sym2.map f e.val at hv
    obtain ⟨u, hu, rfl⟩ := Sym2.mem_map.mp hv
    exact Finset.mem_map_of_mem f.toEquiv.toEmbedding (h u hu)

/-- Automorphisms take vertices in the union of the atoms to vertices in that union. -/
private theorem atomCovered_map (f : G ≃g G) {v : V} (hv : AtomCovered G v) :
    AtomCovered G (f v) := by
  obtain ⟨A, hA, hvA⟩ := hv
  exact ⟨A.map f.toEquiv.toEmbedding, hA.map f,
    Finset.mem_map_of_mem f.toEquiv.toEmbedding hvA⟩

private theorem mapEdgeSet_trans (f g : G ≃g G) (e : G.edgeSet) :
    SimpleGraph.Iso.mapEdgeSet (RelIso.trans f g) e = g.mapEdgeSet (f.mapEdgeSet e) := by
  apply Subtype.ext
  change Sym2.map (g ∘ f) e.val = Sym2.map g (Sym2.map f e.val)
  exact (Sym2.map_map e.val).symm

/-- With a two-representative cover and an internal edge, any two noninternal edges lie
in the same orbit. The two input edges witness that the noninternal class is inhabited. -/
theorem exists_iso_map_noninternal_edge {r₁ r₂ : G.edgeSet} (hcover : EdgeOrbitCover r₁ r₂)
    (hinternal : ∃ i : G.edgeSet, AtomInternalEdge G i) {e e' : G.edgeSet}
    (he : ¬ AtomInternalEdge G e) (he' : ¬ AtomInternalEdge G e') :
    ∃ f : G ≃g G, f.mapEdgeSet e = e' := by
  obtain ⟨i, hi⟩ := hinternal
  have internalRepresentative {r : G.edgeSet} (h : ∃ f : G ≃g G, f.mapEdgeSet r = i) :
      AtomInternalEdge G r := by
    obtain ⟨f, hf⟩ := h
    apply (atomInternalEdge_map_iff f r).mp
    rwa [hf]
  have fromOther {a b : G.edgeSet} (cover : EdgeOrbitCover a b)
      (ha : AtomInternalEdge G a) : ∃ f : G ≃g G, f.mapEdgeSet e = e' := by
    have reach (d : G.edgeSet) (hd : ¬ AtomInternalEdge G d) :
        ∃ f : G ≃g G, f.mapEdgeSet b = d := by
      apply (cover d).resolve_left
      rintro ⟨f, hf⟩
      apply hd
      rw [← hf]
      exact (atomInternalEdge_map_iff f a).mpr ha
    obtain ⟨f, hf⟩ := reach e he
    obtain ⟨g, hg⟩ := reach e' he'
    have hinv : f.symm.mapEdgeSet e = b := by
      rw [← hf]
      exact f.mapEdgeSet.symm_apply_apply b
    refine ⟨RelIso.trans f.symm g, ?_⟩
    rw [mapEdgeSet_trans f.symm g e, hinv, hg]
  rcases hcover i with h | h
  · exact fromOther hcover (internalRepresentative h)
  · exact fromOther (fun d => (hcover d).symm) (internalRepresentative h)

private theorem not_atomInternalEdge_of_uncovered {u v : V} (huv : G.Adj u v)
    (hu : ¬ AtomCovered G u) : ¬ AtomInternalEdge G ⟨s(u, v), huv⟩ := by
  intro h
  obtain ⟨A, hA, huA, _⟩ := (atomInternalEdge_mk_iff huv).mp h
  exact hu ⟨A, hA, huA⟩

/-- An edge from an uncovered vertex to a covered vertex can be mapped to any edge
through an uncovered vertex, with the uncovered endpoints matched. -/
private theorem exists_iso_map_crossing_edge {r₁ r₂ : G.edgeSet} (hcover : EdgeOrbitCover r₁ r₂)
    (hinternal : ∃ i : G.edgeSet, AtomInternalEdge G i)
    {u v w x : V} (huv : G.Adj u v) (hu : ¬ AtomCovered G u) (hv : AtomCovered G v)
    (hw : ¬ AtomCovered G w) (hwx : G.Adj w x) :
    ∃ f : G ≃g G, f u = w ∧ f v = x := by
  obtain ⟨f, hf⟩ := exists_iso_map_noninternal_edge hcover hinternal
    (not_atomInternalEdge_of_uncovered huv hu) (not_atomInternalEdge_of_uncovered hwx hw)
  have hendpoints : s(f u, f v) = s(w, x) := congrArg Subtype.val hf
  rcases Sym2.eq_iff.mp hendpoints with h | ⟨_, hfw⟩
  · exact ⟨f, h⟩
  · have hcovered : AtomCovered G (f v) := atomCovered_map f hv
    rw [hfw] at hcovered
    exact (hw hcovered).elim

/-- A crossing edge witnesses that the stabilizer of each uncovered vertex acts
transitively on its neighbors. -/
private theorem exists_iso_fix_uncovered {r₁ r₂ : G.edgeSet} (hcover : EdgeOrbitCover r₁ r₂)
    (hinternal : ∃ i : G.edgeSet, AtomInternalEdge G i)
    {u v w x y : V} (huv : G.Adj u v) (hu : ¬ AtomCovered G u) (hv : AtomCovered G v)
    (hw : ¬ AtomCovered G w) (hwx : G.Adj w x) (hwy : G.Adj w y) :
    ∃ f : G ≃g G, f w = w ∧ f x = y := by
  obtain ⟨f, _, hfx⟩ := exists_iso_map_crossing_edge hcover hinternal huv hu hv hw hwx
  have hx : AtomCovered G x := by
    rw [← hfx]
    exact atomCovered_map f hv
  exact exists_iso_map_crossing_edge hcover hinternal hwx hw hx hw hwy

end D5.S3.Combinatorics.Graph.VertexConnectivity.PrimeDegreeAtoms

namespace D5.S3.Combinatorics.Graph.VertexConnectivity.PrimeDegreeAtoms

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.MutualVisibility (vertexConnectivity)
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]

/-- An atom contains an internal edge if it has a vertex of degree exceeding
the vertex connectivity. -/
theorem exists_atomInternalEdge {A : Finset V} (hA : IsAtom G A)
    {a : V} (ha : a ∈ A) (hlt : vertexConnectivity G < G.degree a) :
    ∃ e : G.edgeSet, AtomInternalEdge G e := by
  classical
  have hneighbor : ∃ b ∈ A, G.Adj a b := by
    by_contra hnone
    have hsub : G.neighborFinset a ⊆ boundary G A := by
      intro b hb
      have hab := (G.mem_neighborFinset a b).mp hb
      exact mem_boundary.mpr ⟨fun hbA => hnone ⟨b, hbA, hab⟩, a, ha, hab⟩
    have hle := card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, hA.1.2.2] at hle
    exact (not_le_of_gt hlt) hle
  obtain ⟨b, hb, hab⟩ := hneighbor
  refine ⟨⟨s(a, b), hab⟩, ?_⟩
  exact (atomInternalEdge_mk_iff hab).mpr ⟨A, hA, ha, hb⟩

private theorem exists_crossing_edge (hconn : G.Connected) {a w : V}
    (ha : AtomCovered G a) (hw : ¬ AtomCovered G w) :
    ∃ u v : V, G.Adj u v ∧ ¬ AtomCovered G u ∧ AtomCovered G v := by
  classical
  by_contra hcross
  obtain ⟨walk⟩ := hconn.preconnected a w
  let covered : Set V := {x | AtomCovered G x}
  have hclosed : ∀ v ∈ covered, ∀ u, G.Adj v u → u ∈ covered := by
    intro v hv u hvu
    change AtomCovered G u
    by_contra hu
    exact hcross ⟨u, v, hvu.symm, hu, hv⟩
  exact hw (BrooksSubcubic.mem_of_walk_closed G covered hclosed walk ha)

/-- An automorphism fixing the neighborhood center and matching two atom members
preserves the size of the intersection with that neighborhood. -/
private theorem card_neighbor_fiber_eq_of_iso {A B : Finset V} (hA : IsAtom G A) (hB : IsAtom G B)
    {w x y : V} (hx : x ∈ A) (hy : y ∈ B)
    (f : G ≃g G) (hfw : f w = w) (hfx : f x = y) :
    (A ∩ G.neighborFinset w).card = (B ∩ G.neighborFinset w).card := by
  have hmap : A.map f.toEquiv.toEmbedding = B :=
    (hA.map f).eq_of_inter_nonempty hB ⟨y, mem_inter.mpr ⟨mem_map.mpr ⟨x, hx, hfx⟩, hy⟩⟩
  apply Finset.card_equiv f.toEquiv
  intro z
  change z ∈ A ∩ G.neighborFinset w ↔ f z ∈ B ∩ G.neighborFinset w
  have hmem : z ∈ A ↔ f z ∈ B := by
    rw [← hmap]
    constructor
    · exact mem_map_of_mem f.toEquiv.toEmbedding
    · intro hz
      obtain ⟨a, ha, haz⟩ := mem_map.mp hz
      exact f.injective (show f a = f z from haz) ▸ ha
  have hadj : G.Adj (f w) (f z) ↔ G.Adj w z := f.map_adj_iff
  rw [hfw] at hadj
  simpa only [mem_inter, mem_neighborFinset] using (and_congr hmem hadj.symm)

private theorem neighbor_fiber_card_dvd_degree {w : V} {size : ℕ}
    (hcovered : ∀ x ∈ G.neighborFinset w, AtomCovered G x)
    (hsize : ∀ B : Finset V, IsAtom G B → (B ∩ G.neighborFinset w).Nonempty →
      (B ∩ G.neighborFinset w).card = size) :
    size ∣ G.degree w := by
  classical
  let neighbors := G.neighborFinset w
  let atoms := (univ : Finset V).powerset.filter
    (fun B => IsAtom G B ∧ (B ∩ neighbors).Nonempty)
  have hmem (B : Finset V) : B ∈ atoms ↔ IsAtom G B ∧ (B ∩ neighbors).Nonempty := by
    have hB : B ∈ (univ : Finset V).powerset := mem_powerset.mpr (subset_univ B)
    simp only [atoms, mem_filter, hB, true_and]
  have hunion : atoms.biUnion (fun B => B ∩ neighbors) = neighbors := by
    apply Finset.ext
    intro x
    rw [mem_biUnion]
    constructor
    · rintro ⟨B, _, hx⟩
      exact (mem_inter.mp hx).2
    · intro hx
      obtain ⟨B, hB, hxB⟩ := hcovered x hx
      have hmeet : x ∈ B ∩ neighbors := mem_inter.mpr ⟨hxB, hx⟩
      exact ⟨B, (hmem B).mpr ⟨hB, ⟨x, hmeet⟩⟩, hmeet⟩
  have hdisjoint : (atoms : Set (Finset V)).PairwiseDisjoint (fun B => B ∩ neighbors) := by
    intro B hB C hC hne
    have hAtomB := ((hmem B).mp (Finset.mem_coe.mp hB)).1
    have hAtomC := ((hmem C).mp (Finset.mem_coe.mp hC)).1
    apply Finset.disjoint_left.mpr
    intro x hxB hxC
    exact hne (hAtomB.eq_of_inter_nonempty hAtomC
      ⟨x, mem_inter.mpr ⟨(mem_inter.mp hxB).1, (mem_inter.mp hxC).1⟩⟩)
  have hcount : neighbors.card = atoms.card * size := calc
    neighbors.card = (atoms.biUnion (fun B => B ∩ neighbors)).card :=
      congrArg Finset.card hunion.symm
    _ = ∑ B ∈ atoms, (B ∩ neighbors).card := card_biUnion hdisjoint
    _ = atoms.card * size := by
      apply sum_const_nat
      intro B hB
      obtain ⟨hAtom, hmeet⟩ := (hmem B).mp hB
      exact hsize B hAtom hmeet
  exact ⟨atoms.card, (G.card_neighborFinset_eq_degree w).symm.trans
    (hcount.trans (Nat.mul_comm _ _))⟩

/-- In a connected regular graph of prime degree, a cover by two edge orbits and
vertex connectivity below the degree imply that the atoms cover every vertex. -/
theorem atom_cover {d : ℕ} (hconn : G.Connected) (hreg : ∀ v, G.degree v = d)
    (hprime : d.Prime) (hlt : vertexConnectivity G < d)
    {r₁ r₂ : G.edgeSet} (hcover : EdgeOrbitCover r₁ r₂) :
    ∀ v : V, AtomCovered G v := by
  classical
  intro w
  by_contra hw
  obtain ⟨A, hA⟩ := exists_atom_of_vertexConnectivity_lt_degree hreg ⟨w⟩ hlt
  obtain ⟨a, ha⟩ := hA.1.1
  have haDegree : vertexConnectivity G < G.degree a := (hreg a).symm ▸ hlt
  have hinternal := exists_atomInternalEdge hA ha haDegree
  obtain ⟨u, v, huv, hu, hv⟩ := exists_crossing_edge hconn ⟨A, hA, ha⟩ hw
  have hcovered (x : V) (hx : x ∈ G.neighborFinset w) : AtomCovered G x := by
    obtain ⟨f, _, hfv⟩ := exists_iso_map_crossing_edge hcover hinternal huv hu hv hw
      ((G.mem_neighborFinset w x).mp hx)
    exact hfv ▸ atomCovered_map f hv
  have hdegree : (G.neighborFinset w).card = d :=
    (G.card_neighborFinset_eq_degree w).trans (hreg w)
  have hneighbors : (G.neighborFinset w).Nonempty := by
    apply card_pos.mp
    rw [hdegree]
    exact hprime.pos
  obtain ⟨x, hx⟩ := hneighbors
  obtain ⟨B, hB, hxB⟩ := hcovered x hx
  have hwx := (G.mem_neighborFinset w x).mp hx
  have hwB : w ∈ boundary G B :=
    mem_boundary.mpr ⟨fun hwB => hw ⟨B, hB, hwB⟩, x, hxB, hwx.symm⟩
  have hbound := degree_le_card_sub_one_add_card_boundary (G := G) hxB
  rw [hB.1.2.2, hreg x] at hbound
  have hBsize : 1 < B.card := by omega
  have hlarge := one_lt_card_inter_neighborFinset hB hBsize hwB
  have hsmall : (B ∩ G.neighborFinset w).card < d := by
    rw [← hdegree]
    apply card_lt_card
    apply (ssubset_iff_of_subset inter_subset_right).mpr
    have hwOpp : w ∈ boundary G (opposite G B) := by
      rw [hB.1.opposite_fragment.2]
      exact hwB
    obtain ⟨_, y, hy, hyw⟩ := mem_boundary.mp hwOpp
    refine ⟨y, (G.mem_neighborFinset w y).mpr hyw.symm, ?_⟩
    intro hyFiber
    exact mem_opposite.mp hy (mem_closure.mpr (Or.inl (mem_inter.mp hyFiber).1))
  have hdvd : (B ∩ G.neighborFinset w).card ∣ G.degree w := by
    apply neighbor_fiber_card_dvd_degree hcovered
    intro C hC hmeet
    obtain ⟨y, hy⟩ := hmeet
    obtain ⟨f, hfw, hfx⟩ := exists_iso_fix_uncovered hcover hinternal huv hu hv hw hwx
      ((G.mem_neighborFinset w y).mp (mem_inter.mp hy).2)
    exact (card_neighbor_fiber_eq_of_iso hB hC hxB (mem_inter.mp hy).1 f hfw hfx).symm
  rw [hreg w] at hdvd
  exact (ne_of_lt hsmall) ((Nat.dvd_prime_two_le hprime (Nat.succ_le_of_lt hlarge)).mp hdvd)

end D5.S3.Combinatorics.Graph.VertexConnectivity.PrimeDegreeAtoms

namespace D5.S3.Combinatorics.Graph.VertexConnectivity.PrimeDegreeAtoms

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.MutualVisibility (vertexConnectivity)
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]
variable (cover : ∀ v : V, ∃ A : Finset V, IsAtom G A ∧ v ∈ A)

/-- The atom containing a vertex, supplied by the atom cover. -/
noncomputable def atomOf (v : V) : Finset V :=
  Classical.choose (cover v)

theorem isAtom_atomOf (v : V) : IsAtom G (atomOf cover v) :=
  (Classical.choose_spec (cover v)).1

theorem mem_atomOf (v : V) : v ∈ atomOf cover v :=
  (Classical.choose_spec (cover v)).2

private theorem atomOf_eq_of_mem {A : Finset V} (hA : IsAtom G A) {v : V} (hv : v ∈ A) :
    atomOf cover v = A :=
  (isAtom_atomOf cover v).eq_of_inter_nonempty hA
    ⟨v, mem_inter.mpr ⟨mem_atomOf cover v, hv⟩⟩

/-- The distinct atoms represented by vertices in the boundary of a set. -/
noncomputable def boundaryAtoms (A : Finset V) : Finset (Finset V) :=
  (boundary G A).image (atomOf cover)

private theorem atom_card_eq {A B : Finset V} (hA : IsAtom G A) (hB : IsAtom G B) :
    A.card = B.card :=
  le_antisymm (hA.2 B hB.1) (hB.2 A hA.1)

/-- A fibre of the boundary's atom map is the entire atom. -/
private theorem boundaryAtom_fibre {F B : Finset V} (hF : IsFragment G F)
    (hB : B ∈ boundaryAtoms cover F) :
    (boundary G F).filter (fun v => atomOf cover v = B) = B := by
  obtain ⟨b, hb, hEq⟩ := mem_image.mp hB
  have hAtom : IsAtom G B := hEq ▸ isAtom_atomOf cover b
  have hbB : b ∈ B := hEq ▸ mem_atomOf cover b
  have hSub := hAtom.subset_boundary_of_mem hF hbB hb
  apply Finset.ext
  intro v
  rw [mem_filter]
  constructor
  · intro ⟨_, hv⟩
    exact hv ▸ mem_atomOf cover v
  · intro hv
    exact ⟨hSub hv, atomOf_eq_of_mem cover hAtom hv⟩

/-- The boundary of a fragment has one full atom per fibre of its atom map. -/
private theorem boundary_card_factorization {F A : Finset V} (hF : IsFragment G F)
    (hA : IsAtom G A) :
    (boundary G F).card = (boundaryAtoms cover F).card * A.card := by
  calc
    (boundary G F).card =
        ∑ B ∈ boundaryAtoms cover F, ((boundary G F).filter (fun v => atomOf cover v = B)).card :=
      Finset.card_eq_sum_card_image (atomOf cover) (boundary G F)
    _ = (boundaryAtoms cover F).card * A.card := by
      apply Finset.sum_const_nat
      intro B hB
      rw [boundaryAtom_fibre cover hF hB]
      obtain ⟨b, _, hEq⟩ := mem_image.mp hB
      exact atom_card_eq (hEq ▸ isAtom_atomOf cover b) hA

/-- The vertex connectivity factors as the boundary atom count times the atom size. -/
theorem vertexConnectivity_eq_boundaryAtoms_mul {A : Finset V} (hA : IsAtom G A) :
    vertexConnectivity G = (boundaryAtoms cover A).card * A.card :=
  hA.1.2.2.symm.trans (boundary_card_factorization cover hA.1 hA)

/-- A nonempty atom boundary contains at least two distinct atoms. -/
theorem one_lt_card_boundaryAtoms {A : Finset V} (hA : IsAtom G A)
    (hNonempty : (boundary G A).Nonempty) : 1 < (boundaryAtoms cover A).card := by
  by_contra hNotLt
  have hAtMostOne : (boundaryAtoms cover A).card ≤ 1 := le_of_not_gt hNotLt
  have hSingleton := Finset.card_le_one.mp hAtMostOne
  obtain ⟨b, hb⟩ := hNonempty
  let B := atomOf cover b
  have hB : IsAtom G B := isAtom_atomOf cover b
  have hbB : b ∈ B := mem_atomOf cover b
  have hBSub : B ⊆ boundary G A := hB.subset_boundary_of_mem hA.1 hbB hb
  have hBMem : B ∈ boundaryAtoms cover A := mem_image_of_mem (atomOf cover) hb
  have hBoundary : boundary G A = B := by
    apply Finset.Subset.antisymm _ hBSub
    intro v hv
    have hvB : atomOf cover v = B :=
      hSingleton _ (mem_image_of_mem (atomOf cover) hv) _ hBMem
    exact hvB ▸ mem_atomOf cover v
  obtain ⟨_, a, ha, hab⟩ := mem_boundary.mp hb
  have hbOpp : b ∈ boundary G (opposite G A) := hA.1.opposite_fragment.2.symm ▸ hb
  obtain ⟨_, y, hy, hyb⟩ := mem_boundary.mp hbOpp
  have haB : a ∉ B := fun h => (mem_boundary.mp (hBSub h)).1 ha
  have hyNotClosure : y ∉ closure G A := mem_opposite.mp hy
  have hyA : y ∉ A := fun h => hyNotClosure (mem_closure.mpr (Or.inl h))
  have hyB : y ∉ B := fun h => hyNotClosure (mem_sdiff.mp (hBSub h)).1
  have haBoundary : a ∈ boundary G B := mem_boundary.mpr ⟨haB, b, hbB, hab.symm⟩
  have hyBoundary : y ∈ boundary G B := mem_boundary.mpr ⟨hyB, b, hbB, hyb.symm⟩
  have hASub : A ⊆ boundary G B := hA.subset_boundary_of_mem hB.1 ha haBoundary
  have hInsert : insert y A ⊆ boundary G B := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact hyBoundary
    · exact hASub hv
  have hCard : (boundary G B).card = A.card := calc
    (boundary G B).card = vertexConnectivity G := hB.1.2.2
    _ = (boundary G A).card := hA.1.2.2.symm
    _ = B.card := congrArg Finset.card hBoundary
    _ = A.card := atom_card_eq hB hA
  have hLe := Finset.card_le_card hInsert
  rw [Finset.card_insert_of_notMem hyA, hCard] at hLe
  omega

end D5.S3.Combinatorics.Graph.VertexConnectivity.PrimeDegreeAtoms
