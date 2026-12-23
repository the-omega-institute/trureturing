/- GID: D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteen
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteen
   mirror-E: none(waiver:no-computational-evidence)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Group.Finset.Sigma, mathlib/module/Mathlib.Algebra.Ring.Parity, mathlib/module/Mathlib.Combinatorics.SimpleGraph.DegreeSum]
   utility: none
   digest: The minimum vertex connectivity at degree thirteen with at most two edge orbits is twelve. -/

import D5.S3.Combinatorics.Graph.VertexConnectivity.PrimeDegreeAtoms
import D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteenWitness
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Minimum vertex connectivity at degree thirteen

Nino Bašić and Primož Potočnik ask for a minimum vertex connectivity in
*Connectivity of graphs with two edge orbits*, [arXiv:2612.18646v1](https://arxiv.org/abs/2612.18646v1), §6.
The degree-13 case ([issue #44475](https://github.com/the-omega-institute/trureturing/issues/44475)) has minimum 12 among finite connected
13-regular simple graphs with at most two unordered edge orbits under their full
automorphism group. Atom boundary factorization excludes connectivity 11.
An edge-count parity argument excludes connectivity 10. The 16-vertex witness
attains the bound.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteen

open Finset SimpleGraph
open scoped BigOperators

variable {V W : Type*}

/-- The number of adjacent ordered pairs with first vertex in `A` and second vertex in `B`. -/
private def directedEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ((A.product B).filter fun p => G.Adj p.1 p.2).card

/-- Count adjacent pairs by summing over their first vertices. -/
private theorem directedEdgeCount_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    directedEdgeCount G A B = ∑ u ∈ A, (B.filter (G.Adj u)).card := by
  simp only [directedEdgeCount, Finset.card_eq_sum_ones]
  refine Finset.sum_finset_product _ A (fun u => B.filter (G.Adj u)) ?_
  rintro ⟨u, v⟩
  simp only [Finset.mem_filter]
  have hprod : (u, v) ∈ A.product B ↔ u ∈ A ∧ v ∈ B := Finset.mem_product
  constructor
  · rintro ⟨hp, hadj⟩
    obtain ⟨hu, hv⟩ := hprod.mp hp
    exact ⟨hu, hv, hadj⟩
  · rintro ⟨hu, hv, hadj⟩
    exact ⟨hprod.mpr ⟨hu, hv⟩, hadj⟩

/-- Mapping both vertex finsets along a graph isomorphism preserves the directed edge count. -/
private theorem directedEdgeCount_map {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ≃g H) (A B : Finset V) :
    directedEdgeCount H (A.map f.toEquiv.toEmbedding) (B.map f.toEquiv.toEmbedding) =
      directedEdgeCount G A B := by
  simp only [directedEdgeCount_eq_sum]
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [Finset.filter_map, Finset.card_map]
  apply congrArg Finset.card
  exact Finset.filter_congr fun _ _ => f.map_adj_iff

/-- Reversing adjacent ordered pairs exchanges the two vertex finsets. -/
private theorem directedEdgeCount_swap (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    directedEdgeCount G A B = directedEdgeCount G B A := by
  simp only [directedEdgeCount_eq_sum, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm (s := A) (t := B)]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases huv : G.Adj u v
  · simp [huv, huv.symm]
  · have hvu : ¬ G.Adj v u := fun h => huv h.symm
    simp [huv, hvu]

variable (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

private theorem directedEdgeCount_union_right (A : Finset V) {B C : Finset V}
    (hBC : Disjoint B C) :
    directedEdgeCount G A (B ∪ C) = directedEdgeCount G A B + directedEdgeCount G A C := by
  simp only [directedEdgeCount_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [Finset.filter_union]
  exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hBC)

variable [Fintype V]

private theorem directedEdgeCount_self (A : Finset V) :
    directedEdgeCount G A A = 2 * (G.induce (A : Set V)).edgeFinset.card := by
  calc
    directedEdgeCount G A A =
        (Finset.univ.filter fun p : ((A : Set V) : Type _) × ((A : Set V) : Type _) =>
          (G.induce (A : Set V)).Adj p.1 p.2).card := by
      unfold directedEdgeCount
      refine Finset.card_bij'
        (fun p hp =>
          let h := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          (⟨p.1, h.1⟩, ⟨p.2, h.2⟩))
        (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · intro p hp
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨p.1.property, p.2.property⟩, (Finset.mem_filter.mp hp).2⟩
      · intro p _
        exact Prod.ext rfl rfl
      · intro p _
        exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
    _ = _ := (G.induce (A : Set V)).two_mul_card_edgeFinset.symm

/-- In an odd-regular graph, a set with a disjoint boundary split carrying equal directed
edge counts has even cardinality. In particular this applies when the set is an atom. -/
private theorem not_odd_card_of_boundary_union_of_directedEdgeCount_eq
    {d : ℕ} (hreg : ∀ v, G.degree v = d) (hd : Odd d) {A B C : Finset V}
    (hboundary : boundary G A = B ∪ C) (hBC : Disjoint B C)
    (heq : directedEdgeCount G A B = directedEdgeCount G A C) : ¬ Odd A.card := by
  intro hAodd
  have htotal : A.card * d = directedEdgeCount G A (A ∪ boundary G A) := by
    calc
      A.card * d = ∑ u ∈ A, G.degree u :=
        (Finset.sum_const_nat (fun u _ => hreg u)).symm
      _ = directedEdgeCount G A (A ∪ boundary G A) := by
        rw [directedEdgeCount_eq_sum]
        refine Finset.sum_congr rfl ?_
        intro u hu
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        apply congrArg Finset.card
        ext v
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_union]
        constructor
        · intro huv
          refine ⟨?_, huv⟩
          by_cases hv : v ∈ A
          · exact Or.inl hv
          · exact Or.inr (mem_boundary.mpr ⟨hv, u, hu, huv⟩)
        · exact And.right
  have hdisj : Disjoint A (boundary G A) :=
    Finset.disjoint_left.mpr fun _ hv hv' => (mem_boundary.mp hv').1 hv
  rw [directedEdgeCount_union_right G A hdisj, hboundary,
    directedEdgeCount_union_right G A hBC, directedEdgeCount_self G A, heq] at htotal
  have hodd := Nat.odd_iff.mp (hAodd.mul hd)
  rw [htotal] at hodd
  omega

end D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteen

namespace D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteen

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.MutualVisibility (vertexConnectivity)
open D5.S3.Combinatorics.Graph.VertexConnectivity.PrimeDegreeAtoms
  (AtomInternalEdge EdgeOrbitCover atomInternalEdge_mk_iff
    exists_atomInternalEdge exists_iso_map_noninternal_edge
    atomOf boundaryAtoms isAtom_atomOf mem_atomOf one_lt_card_boundaryAtoms
    vertexConnectivity_eq_boundaryAtoms_mul)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]

private theorem atom_map_eq_of_mem {A B : Finset V} (hA : IsAtom G A) (hB : IsAtom G B)
    (f : G ≃g G) {a : V} (ha : a ∈ A) (hfa : f a ∈ B) :
    A.map f.toEquiv.toEmbedding = B :=
  (hA.map f).eq_of_inter_nonempty hB
    ⟨f a, mem_inter.mpr ⟨mem_map_of_mem f.toEquiv.toEmbedding ha, hfa⟩⟩

private theorem not_internal_of_leaves_atom {A : Finset V} (hA : IsAtom G A)
    {a b : V} (ha : a ∈ A) (hb : b ∉ A) (hab : G.Adj a b) :
    ¬ AtomInternalEdge G ⟨s(a, b), hab⟩ := by
  intro hi
  obtain ⟨D, hD, haD, hbD⟩ := (atomInternalEdge_mk_iff hab).mp hi
  have heq := hD.eq_of_inter_nonempty hA ⟨a, mem_inter.mpr ⟨haD, ha⟩⟩
  exact hb (heq ▸ hbD)

/-- Two boundary atoms split the boundary into disjoint sets with equal crossing counts. -/
private theorem exists_boundary_split_of_card_eq_two
    (cover : ∀ v : V, ∃ D : Finset V, IsAtom G D ∧ v ∈ D)
    {A : Finset V} (hA : IsAtom G A) (htwo : (boundaryAtoms cover A).card = 2)
    {r₁ r₂ : G.edgeSet} (horbits : EdgeOrbitCover r₁ r₂)
    (hinternal : ∃ e : G.edgeSet, AtomInternalEdge G e) :
    ∃ B C : Finset V, IsAtom G B ∧ IsAtom G C ∧ boundary G A = B ∪ C ∧
      Disjoint B C ∧ directedEdgeCount G A B = directedEdgeCount G A C := by
  obtain ⟨B, C, hne, hpair⟩ := Finset.card_eq_two.mp htwo
  have hBmem : B ∈ boundaryAtoms cover A := by simp [hpair]
  have hCmem : C ∈ boundaryAtoms cover A := by simp [hpair]
  obtain ⟨b, hb, hbAtom⟩ := mem_image.mp hBmem
  obtain ⟨c, hc, hcAtom⟩ := mem_image.mp hCmem
  have hB : IsAtom G B := hbAtom ▸ isAtom_atomOf cover b
  have hC : IsAtom G C := hcAtom ▸ isAtom_atomOf cover c
  have hbB : b ∈ B := hbAtom ▸ mem_atomOf cover b
  have hcC : c ∈ C := hcAtom ▸ mem_atomOf cover c
  have hBsub := hB.subset_boundary_of_mem hA.1 hbB hb
  have hCsub := hC.subset_boundary_of_mem hA.1 hcC hc
  have hsplit : boundary G A = B ∪ C := by
    apply Finset.Subset.antisymm _ (Finset.union_subset hBsub hCsub)
    intro v hv
    have hmem : atomOf cover v ∈ boundaryAtoms cover A := mem_image_of_mem _ hv
    simp only [hpair, mem_insert, mem_singleton] at hmem
    rcases hmem with h | h
    · exact mem_union.mpr (Or.inl (h ▸ mem_atomOf cover v))
    · exact mem_union.mpr (Or.inr (h ▸ mem_atomOf cover v))
  have hdisj : Disjoint B C := Finset.disjoint_left.mpr fun v hvB hvC =>
    hne (hB.eq_of_inter_nonempty hC ⟨v, mem_inter.mpr ⟨hvB, hvC⟩⟩)
  obtain ⟨hbA, a, ha, hab⟩ := mem_boundary.mp hb
  obtain ⟨hcA, a', ha', ha'c⟩ := mem_boundary.mp hc
  obtain ⟨f, hf⟩ := exists_iso_map_noninternal_edge horbits hinternal
    (not_internal_of_leaves_atom hA ha hbA hab)
    (not_internal_of_leaves_atom hA ha' hcA ha'c)
  have hendpoints : s(f a, f b) = s(a', c) := congrArg Subtype.val hf
  have hcount := directedEdgeCount_map f A B
  refine ⟨B, C, hB, hC, hsplit, hdisj, ?_⟩
  rcases Sym2.eq_iff.mp hendpoints with ⟨hfa, hfb⟩ | ⟨hfa, hfb⟩
  · have hAA := atom_map_eq_of_mem hA hA f ha (hfa.symm ▸ ha')
    have hBC := atom_map_eq_of_mem hB hC f hbB (hfb.symm ▸ hcC)
    rw [hAA, hBC] at hcount
    exact hcount.symm
  · have hAC := atom_map_eq_of_mem hA hC f ha (hfa.symm ▸ hcC)
    have hBA := atom_map_eq_of_mem hB hA f hbB (hfb.symm ▸ ha')
    rw [hAC, hBA] at hcount
    exact hcount.symm.trans (directedEdgeCount_swap G C A)

private theorem boundary_nonempty_of_connected (hconn : G.Connected)
    {A : Finset V} (hA : IsFragment G A) : (boundary G A).Nonempty := by
  classical
  obtain ⟨a, ha⟩ := hA.1
  obtain ⟨b, hb⟩ := hA.2.1
  obtain ⟨walk⟩ := hconn.preconnected a b
  by_contra hempty
  have hclosed : ∀ u ∈ (A : Set V), ∀ v, G.Adj u v → v ∈ (A : Set V) := by
    intro u hu v huv
    by_contra hv
    exact hempty ⟨v, mem_boundary.mpr ⟨hv, u, hu, huv⟩⟩
  have hbA : b ∈ A := BrooksSubcubic.mem_of_walk_closed G (A : Set V) hclosed walk ha
  exact (mem_opposite.mp hb) (mem_closure.mpr (Or.inl hbA))

/-- A connected finite 13-regular graph with at most two unordered edge orbits
has vertex connectivity at least twelve. -/
theorem twelve_le_vertexConnectivity (hconn : G.Connected)
    (hreg : ∀ v, G.degree v = 13) {r₁ r₂ : G.edgeSet} (horbits : EdgeOrbitCover r₁ r₂) :
    12 ≤ vertexConnectivity G := by
  by_contra hlower
  have hlt : vertexConnectivity G < 13 := by omega
  have hprime : Nat.Prime 13 := by decide
  obtain ⟨A, hA⟩ := exists_atom_of_vertexConnectivity_lt_degree hreg hconn.nonempty hlt
  obtain ⟨a, ha⟩ := hA.1.1
  have cover : ∀ v : V, ∃ D : Finset V, IsAtom G D ∧ v ∈ D :=
    D5.S3.Combinatorics.Graph.VertexConnectivity.PrimeDegreeAtoms.atom_cover hconn hreg hprime hlt horbits
  have hfactor := vertexConnectivity_eq_boundaryAtoms_mul cover hA
  have hboundaryCount : 2 ≤ (boundaryAtoms cover A).card :=
    one_lt_card_boundaryAtoms cover hA (boundary_nonempty_of_connected hconn hA.1)
  have hsizeBound := degree_le_card_sub_one_add_card_boundary (G := G) ha
  rw [hA.1.2.2, hreg a] at hsizeBound
  have hsize : 2 ≤ A.card := by omega
  have hdouble : 2 * A.card ≤ vertexConnectivity G := calc
    2 * A.card ≤ (boundaryAtoms cover A).card * A.card :=
      Nat.mul_le_mul_right A.card hboundaryCount
    _ = vertexConnectivity G := hfactor.symm
  have hnotEleven : vertexConnectivity G ≠ 11 := by
    intro heleven
    have hdvd : A.card ∣ 11 :=
      ⟨(boundaryAtoms cover A).card,
        heleven.symm.trans (hfactor.trans (Nat.mul_comm _ _))⟩
    have hprimeEleven : Nat.Prime 11 := by decide
    have hsizeEleven := (Nat.dvd_prime_two_le hprimeEleven hsize).mp hdvd
    omega
  have hten : vertexConnectivity G = 10 := by omega
  have hfour : 4 ≤ A.card := by omega
  have hquad : 4 * (boundaryAtoms cover A).card ≤ vertexConnectivity G := calc
    4 * (boundaryAtoms cover A).card ≤ A.card * (boundaryAtoms cover A).card :=
      Nat.mul_le_mul_right _ hfour
    _ = vertexConnectivity G := (Nat.mul_comm _ _).trans hfactor.symm
  have htwo : (boundaryAtoms cover A).card = 2 := by omega
  rw [htwo] at hfactor
  have hfive : A.card = 5 := by omega
  have hdegree : vertexConnectivity G < G.degree a := by rwa [hreg a]
  obtain ⟨_, _, _, _, hsplit, hdisj, hcount⟩ :=
    exists_boundary_split_of_card_eq_two cover hA htwo horbits (exists_atomInternalEdge hA ha hdegree)
  have hoddDegree : Odd (13 : ℕ) := ⟨6, by decide⟩
  have hnotOdd :=
    not_odd_card_of_boundary_union_of_directedEdgeCount_eq G hreg hoddDegree hsplit hdisj hcount
  apply hnotOdd
  rw [hfive]
  exact ⟨2, by decide⟩

end D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteen

namespace D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteen

open D5.S3.Combinatorics.Graph.VertexConnectivity.PrimeDegreeAtoms (EdgeOrbitCover)
open D5.S3.Combinatorics.Graph.MutualVisibility (vertexConnectivity)

universe u

/-- The minimum vertex connectivity of a finite connected 13-regular simple graph with
at most two unordered edge orbits under automorphisms is 12, attained on 16 vertices. -/
theorem minimum_vertexConnectivity_degree_thirteen :
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → (∀ v, G.degree v = 13) →
        (∃ r₁ r₂ : G.edgeSet, EdgeOrbitCover r₁ r₂) → 12 ≤ vertexConnectivity G) ∧
    (∃ (G : SimpleGraph (Fin 16)) (adjDecidable : DecidableRel G.Adj),
      letI := adjDecidable
      G.Connected ∧ (∀ v, G.degree v = 13) ∧
        (∃ r₁ r₂ : G.edgeSet, EdgeOrbitCover r₁ r₂) ∧ vertexConnectivity G = 12) := by
  constructor
  · intro V _ _ G _ hconn hreg horbits
    obtain ⟨r₁, r₂, hcover⟩ := horbits
    exact twelve_le_vertexConnectivity hconn hreg hcover
  · have hcover : EdgeOrbitCover DegreeThirteenWitness.matchingEdge
        DegreeThirteenWitness.crossEdge := DegreeThirteenWitness.atMostTwoEdgeOrbits
    have hlower : 12 ≤ vertexConnectivity DegreeThirteenWitness.graph :=
      twelve_le_vertexConnectivity DegreeThirteenWitness.connected
        DegreeThirteenWitness.degree hcover
    exact ⟨DegreeThirteenWitness.graph, inferInstance, DegreeThirteenWitness.connected,
      DegreeThirteenWitness.degree, ⟨_, _, hcover⟩,
      le_antisymm DegreeThirteenWitness.connectivity_le_twelve hlower⟩

end D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteen
