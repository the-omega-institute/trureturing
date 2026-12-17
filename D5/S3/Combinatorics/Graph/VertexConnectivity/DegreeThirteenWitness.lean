/- GID: D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness
   mirror-E: none(waiver:no-computational-evidence)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Maps]
   utility: none
   digest: Two-edge matching joins give degree, connectivity, and at most two edge orbits. -/

import D5.S3.Combinatorics.Graph.VertexConnectivity.Fragments
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Joins of two-edge matchings

Joining `t ≥ 2` copies of two disjoint edges gives degree `4 * t - 3` and
vertex connectivity `4 * t - 4`. Permutations of the part, matching edge, and endpoint
coordinates cover all edges with two representatives. The four-part specialization
provides attainment for degree 13 in the question of Nino Bašić and Primož Potočnik in
*Connectivity of graphs with two edge orbits*, [arXiv:2612.18646v1](https://arxiv.org/abs/2612.18646v1), §6.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteenWitness

open SimpleGraph
open D5.S3.Combinatorics.Graph.MutualVisibility
  (Separates connectivity_attained connectivity_le_cut vertexConnectivity)

namespace MatchingJoin

/-- The part, matching edge within the part, and endpoint within the matching edge. -/
abbrev Coordinates (t : ℕ) := Fin t × Fin 2 × Fin 2

/-- Each part contains two disjoint edges, and every pair in different parts is adjacent. -/
def matchingJoin (t : ℕ) : SimpleGraph (Coordinates t) where
  Adj u v := u.1 ≠ v.1 ∨ (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl h.symm)
    (fun h => Or.inr ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun h => h rfl) (fun h => h.2.2 rfl)⟩

instance (t : ℕ) : DecidableRel (matchingJoin t).Adj := fun u v => by
  change Decidable (u.1 ≠ v.1 ∨ (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2))
  infer_instance

variable {t : ℕ}

private theorem adj_iff {u v : Coordinates t} :
    (matchingJoin t).Adj u v ↔ u.1 ≠ v.1 ∨ (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2) :=
  Iff.rfl

private def outsidePart (p : Fin t) : Finset (Coordinates t) :=
  (Finset.univ.erase p).product Finset.univ

private theorem mem_outsidePart {p : Fin t} {v : Coordinates t} :
    v ∈ outsidePart p ↔ v.1 ≠ p := by
  rw [outsidePart, Finset.product_eq_sprod, Finset.mem_product (p := v)]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]

private theorem outsidePart_card (p : Fin t) : (outsidePart p).card = (t - 1) * 4 := by
  rw [outsidePart, Finset.product_eq_sprod, Finset.card_product,
    Finset.card_erase_of_mem (Finset.mem_univ p)]
  simp [Fintype.card_prod]

/-- A vertex has one neighbor in its own part and four in each other part. -/
theorem matchingJoin_degree (u : Coordinates t) : (matchingJoin t).degree u = 4 * t - 3 := by
  let inside : Finset (Coordinates t) :=
    ({u.1} : Finset (Fin t)).product
      (({u.2.1} : Finset (Fin 2)).product (Finset.univ.erase u.2.2))
  have mem_inside (v : Coordinates t) :
      v ∈ inside ↔ v.1 = u.1 ∧ v.2.1 = u.2.1 ∧ v.2.2 ≠ u.2.2 := by
    dsimp only [inside]
    rw [Finset.product_eq_sprod, Finset.mem_product (p := v),
      Finset.product_eq_sprod, Finset.mem_product (p := v.2)]
    simp only [Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true]
  have neighbors : (matchingJoin t).neighborFinset u = outsidePart u.1 ∪ inside := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, mem_outsidePart,
      mem_inside, adj_iff, eq_comm, ne_comm]
  have disjoint : Disjoint (outsidePart u.1) inside := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact (mem_outsidePart.mp hv) ((mem_inside v).mp hv').1
  have inside_card : inside.card = 1 := by
    dsimp only [inside]
    rw [Finset.product_eq_sprod, Finset.card_product, Finset.product_eq_sprod, Finset.card_product,
      Finset.card_erase_of_mem (Finset.mem_univ u.2.2)]
    simp
  rw [← card_neighborFinset_eq_degree, neighbors, Finset.card_union_of_disjoint disjoint,
    outsidePart_card, inside_card]
  have := u.1.isLt
  omega

private theorem preconnected_of_cross_edges {V : Type*} {G : SimpleGraph V}
    (part : V → Fin t) (cross : ∀ u v : V, part u ≠ part v → G.Adj u v)
    {x y : V} (distinct : part x ≠ part y) : G.Preconnected := by
  intro u v
  by_cases samePart : part u = part v
  · have through (z : V) (differentPart : part u ≠ part z) : G.Reachable u v :=
      (cross u z differentPart).reachable.trans
        (cross z v (fun h => differentPart (samePart.trans h.symm))).reachable
    by_cases hx : part u = part x
    · exact through y (fun hy => distinct (hx.symm.trans hy))
    · exact through x hx
  · exact (cross u v samePart).reachable

/-- Vertices in different parts are adjacent. Vertices in the same part can use a
two-edge path through another part. -/
theorem matchingJoin_connected (ht : 2 ≤ t) : (matchingJoin t).Connected := by
  let p : Fin t := ⟨0, by omega⟩
  let q : Fin t := ⟨1, by omega⟩
  have hpq : p ≠ q := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  exact
    { preconnected := preconnected_of_cross_edges Prod.fst (fun _ _ h => Or.inl h)
        (x := (p, 0, 0)) (y := (q, 0, 0)) hpq
      nonempty := ⟨(p, 0, 0)⟩ }

private def matchingVertices (p : Fin t) (m : Fin 2) : Finset (Coordinates t) :=
  ({p} : Finset (Fin t)).product (({m} : Finset (Fin 2)).product Finset.univ)

private theorem mem_matchingVertices {p : Fin t} {m : Fin 2} {v : Coordinates t} :
    v ∈ matchingVertices p m ↔ v.1 = p ∧ v.2.1 = m := by
  rw [matchingVertices, Finset.product_eq_sprod, Finset.mem_product (p := v),
    Finset.product_eq_sprod, Finset.mem_product (p := v.2)]
  simp only [Finset.mem_singleton, Finset.mem_univ, and_true]

/-- A matching edge has exactly the other parts as its external vertex boundary. -/
private theorem boundary_matching (p : Fin t) (m : Fin 2) :
    boundary (matchingJoin t) (matchingVertices p m) = outsidePart p := by
  ext v
  rw [mem_boundary, mem_outsidePart]
  constructor
  · rintro ⟨hv, u, hu, huv⟩ hvp
    obtain ⟨hup, hum⟩ := mem_matchingVertices.mp hu
    rcases adj_iff.mp huv with differentParts | ⟨_, sameMatching, _⟩
    · exact differentParts (hup.trans hvp.symm)
    · exact hv (mem_matchingVertices.mpr ⟨hvp, sameMatching.symm.trans hum⟩)
  · intro hv
    exact ⟨fun hm => hv (mem_matchingVertices.mp hm).1,
      (p, m, 0), mem_matchingVertices.mpr ⟨rfl, rfl⟩, Or.inl (Ne.symm hv)⟩

private theorem zero_ne_one_fin_two : (0 : Fin 2) ≠ 1 :=
  fun h => Nat.zero_ne_one (congrArg Fin.val h)

private theorem connectivity_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (p : Fin t) (e : matchingJoin t ≃g G) :
    vertexConnectivity G ≤ 4 * t - 4 := by
  let a : {v : Coordinates t | v ∉ outsidePart p} :=
    ⟨(p, 0, 0), fun h => mem_outsidePart.mp h rfl⟩
  let b : {v : Coordinates t | v ∉ outsidePart p} :=
    ⟨(p, 1, 0), fun h => mem_outsidePart.mp h rfl⟩
  have notReachable : ¬ ((matchingJoin t).induce {v | v ∉ outsidePart p}).Reachable a b := by
    rintro ⟨walk⟩
    have stays := BrooksSubcubic.mem_of_walk_closed _
      {v | v.val ∈ matchingVertices p 0} ?_ walk
      (mem_matchingVertices.mpr ⟨rfl, rfl⟩)
    · exact zero_ne_one_fin_two (mem_matchingVertices.mp stays).2.symm
    · intro u hu v huv
      by_contra hv
      have boundaryMem : v.val ∈ boundary (matchingJoin t) (matchingVertices p 0) :=
        mem_boundary.mpr ⟨hv, u.val, hu, huv⟩
      rw [boundary_matching] at boundaryMem
      exact v.property boundaryMem
  let image := (outsidePart p).map e.toEquiv.toEmbedding
  have preimage :
      Set.preimage e.toEquiv {v : V | v ∉ image} = {v | v ∉ outsidePart p} := by
    ext v
    change e.toEquiv v ∉ image ↔ v ∉ outsidePart p
    simp only [image, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  let induced : (matchingJoin t).induce {v | v ∉ outsidePart p} ≃g
      G.induce {v | v ∉ image} :=
    e.induce (by
      rw [← preimage]
      exact e.toEquiv.bijective.bijOn_preimage)
  have separates : Separates G image := Or.inr fun h =>
    notReachable ((SimpleGraph.Iso.reachable_iff (φ := induced)).mp (h (induced a) (induced b)))
  have upper := connectivity_le_cut G separates
  change vertexConnectivity G ≤ ((outsidePart p).map e.toEquiv.toEmbedding).card at upper
  rw [Finset.card_map, outsidePart_card] at upper
  have := p.isLt
  omega

/-- Deleting all other parts separates the two edges of one part. Any smaller deletion
leaves at least five vertices and hence survivors in two distinct parts. -/
theorem matchingJoin_connectivity (ht : 2 ≤ t) : vertexConnectivity (matchingJoin t) = 4 * t - 4 := by
  apply le_antisymm (connectivity_le ⟨0, by omega⟩ (SimpleGraph.Iso.refl (G := matchingJoin t)))
  obtain ⟨cut, hcard, hsep⟩ := connectivity_attained (matchingJoin t)
  by_contra lower
  have total := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ cut)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at total
  have manySurvivors : 4 < (Finset.univ \ cut).card := by omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (Finset.univ \ cut).card by omega)
  have otherPart : ∃ v ∈ Finset.univ \ cut, u.1 ≠ v.1 := by
    by_contra noOtherPart
    have contained : Finset.univ \ cut ⊆
        ({u.1} : Finset (Fin t)).product (Finset.univ : Finset (Fin 2 × Fin 2)) := by
      intro v hv
      have samePart : u.1 = v.1 := by
        by_contra h
        exact noOtherPart ⟨v, hv, h⟩
      exact (Finset.mem_product (p := v)).mpr
        ⟨Finset.mem_singleton.mpr samePart.symm, Finset.mem_univ _⟩
    have atMostFour := Finset.card_le_card contained
    rw [Finset.product_eq_sprod, Finset.card_product] at atMostFour
    simp [Fintype.card_prod] at atMostFour
    omega
  obtain ⟨v, hv, huv⟩ := otherPart
  have preconnected : ((matchingJoin t).induce {w | w ∉ cut}).Preconnected :=
    preconnected_of_cross_edges (fun w => w.val.1) (fun _ _ h => Or.inl h)
      (x := ⟨u, (Finset.mem_sdiff.mp hu).2⟩) (y := ⟨v, (Finset.mem_sdiff.mp hv).2⟩) huv
  exact hsep.elim (by omega) (fun h => h preconnected)

private def permuteCoordinates (part : Equiv.Perm (Fin t))
    (matching : Fin t → Equiv.Perm (Fin 2))
    (endpoint : Fin t → Fin 2 → Equiv.Perm (Fin 2)) : Equiv.Perm (Coordinates t) where
  toFun x := (part x.1, matching x.1 x.2.1, endpoint x.1 x.2.1 x.2.2)
  invFun x :=
    let p := part.symm x.1
    let m := (matching p).symm x.2.1
    (p, m, (endpoint p m).symm x.2.2)
  left_inv := by
    rintro ⟨p, m, i⟩
    simp only [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨p, m, i⟩
    simp only [Equiv.apply_symm_apply]

/-- The permutations act independently within each source part and matching edge. -/
private def automorphism (part : Equiv.Perm (Fin t))
    (matching : Fin t → Equiv.Perm (Fin 2))
    (endpoint : Fin t → Fin 2 → Equiv.Perm (Fin 2)) : matchingJoin t ≃g matchingJoin t where
  toEquiv := permuteCoordinates part matching endpoint
  map_rel_iff' := by
    rintro ⟨p, m, i⟩ ⟨q, n, j⟩
    change
      (part p ≠ part q ∨ (part p = part q ∧ matching p m = matching q n ∧
        endpoint p m i ≠ endpoint q n j)) ↔
      (p ≠ q ∨ (p = q ∧ m = n ∧ i ≠ j))
    by_cases hp : p = q
    · subst q
      by_cases hm : m = n
      · subst n
        simp
      · simp [hm]
    · simp [hp]

@[local simp]
private theorem automorphism_apply (part : Equiv.Perm (Fin t))
    (matching : Fin t → Equiv.Perm (Fin 2))
    (endpoint : Fin t → Fin 2 → Equiv.Perm (Fin 2)) (p : Fin t) (m i : Fin 2) :
    automorphism part matching endpoint (p, m, i) =
      (part p, matching p m, endpoint p m i) := rfl

private theorem exists_perm_pair {α : Type} {a b c d : α}
    (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ f : Equiv.Perm α, f a = c ∧ f b = d := by
  classical
  let first := Equiv.swap a c
  have ha : first a = c := Equiv.swap_apply_left a c
  have hcb : c ≠ first b := fun h => hab (first.injective (ha.trans h))
  refine ⟨first.trans (Equiv.swap (first b) d), ?_, ?_⟩
  · rw [Equiv.trans_apply, ha, Equiv.swap_apply_of_ne_of_ne hcb hcd]
  · exact Equiv.swap_apply_left (first b) d

/-- A representative matching edge in a chosen part. -/
def matchingEdge (p : Fin t) : (matchingJoin t).edgeSet :=
  ⟨s((p, 0, 0), (p, 0, 1)), Or.inr ⟨rfl, rfl, zero_ne_one_fin_two⟩⟩

/-- A representative edge between two chosen parts. -/
def crossEdge {p q : Fin t} (hpq : p ≠ q) : (matchingJoin t).edgeSet :=
  ⟨s((p, 0, 0), (q, 0, 0)), Or.inl hpq⟩

/-- Independent coordinate permutations send the two representatives to every edge. -/
theorem matchingJoin_edgeOrbitCover {p₀ p₁ : Fin t} (hparts : p₀ ≠ p₁) (e : (matchingJoin t).edgeSet) :
    (∃ f : matchingJoin t ≃g matchingJoin t, f.mapEdgeSet (matchingEdge p₀) = e) ∨
    (∃ f : matchingJoin t ≃g matchingJoin t, f.mapEdgeSet (crossEdge hparts) = e) := by
  rcases e with ⟨e, he⟩
  revert he
  refine Sym2.inductionOn e ?_
  rintro ⟨p, m, i⟩ ⟨q, n, j⟩ huv
  have hadj : (matchingJoin t).Adj (p, m, i) (q, n, j) := huv
  change p ≠ q ∨ (p = q ∧ m = n ∧ i ≠ j) at hadj
  rcases hadj with hp | ⟨hp, hm, hi⟩
  · obtain ⟨part, hp₀, hp₁⟩ := exists_perm_pair hparts hp
    let matching (a : Fin t) : Equiv.Perm (Fin 2) :=
      Equiv.swap 0 (if a = p₀ then m else n)
    let endpoint (a : Fin t) (_ : Fin 2) : Equiv.Perm (Fin 2) :=
      Equiv.swap 0 (if a = p₀ then i else j)
    let f := automorphism part matching endpoint
    refine Or.inr ⟨f, Subtype.ext ?_⟩
    change s(f (p₀, 0, 0), f (p₁, 0, 0)) = s((p, m, i), (q, n, j))
    simp [f, hp₀, hp₁, matching, endpoint, Ne.symm hparts]
  · subst q
    subst n
    obtain ⟨ends, hi₀, hi₁⟩ := exists_perm_pair zero_ne_one_fin_two hi
    let f := automorphism (Equiv.swap p₀ p) (fun _ => Equiv.swap 0 m) (fun _ _ => ends)
    refine Or.inl ⟨f, Subtype.ext ?_⟩
    change s(f (p₀, 0, 0), f (p₀, 0, 1)) = s((p, m, i), (p, m, j))
    simp only [f, automorphism_apply, Equiv.swap_apply_left, hi₀, hi₁]

end MatchingJoin

private theorem mapEdgeSet_trans {U V W : Type*} {G : SimpleGraph U} {H : SimpleGraph V}
    {K : SimpleGraph W} (f : G ≃g H) (g : H ≃g K) (e : G.edgeSet) :
    SimpleGraph.Iso.mapEdgeSet (RelIso.trans f g) e = g.mapEdgeSet (f.mapEdgeSet e) := by
  apply Subtype.ext
  change Sym2.map (g ∘ f) e.val = Sym2.map g (Sym2.map f e.val)
  exact (Sym2.map_map e.val).symm

/-- Number the vertices by `4 * part + 2 * matching + endpoint`. -/
private def vertex : MatchingJoin.Coordinates 4 ≃ Fin 16 :=
  ((Equiv.refl (Fin 4)).prodCongr (finProdFinEquiv (m := 2) (n := 2))).trans
    (finProdFinEquiv (m := 4) (n := 4))

/-- The four-part join with its vertices numbered in `Fin 16`. -/
def graph : SimpleGraph (Fin 16) :=
  (MatchingJoin.matchingJoin 4).comap vertex.symm

instance : DecidableRel graph.Adj := fun u v => by
  change Decidable ((MatchingJoin.matchingJoin 4).Adj (vertex.symm u) (vertex.symm v))
  infer_instance

private def coordinateIso : MatchingJoin.matchingJoin 4 ≃g graph :=
  (SimpleGraph.Iso.comap vertex.symm (MatchingJoin.matchingJoin 4)).symm

theorem degree (u : Fin 16) : graph.degree u = 13 := by
  obtain ⟨v, rfl⟩ := coordinateIso.toEquiv.surjective u
  exact (coordinateIso.degree_eq v).trans (MatchingJoin.matchingJoin_degree v)

theorem connected : graph.Connected :=
  coordinateIso.connected_iff.mp (MatchingJoin.matchingJoin_connected (t := 4) (by omega))

theorem connectivity_le_twelve : vertexConnectivity graph ≤ 12 := by
  exact MatchingJoin.connectivity_le 0 coordinateIso

private theorem first_part_ne_second : (0 : Fin 4) ≠ 1 :=
  fun h => Nat.zero_ne_one (congrArg Fin.val h)

/-- A representative matching edge. -/
def matchingEdge : graph.edgeSet :=
  coordinateIso.mapEdgeSet (MatchingJoin.matchingEdge 0)

/-- A representative edge joining two parts. -/
def crossEdge : graph.edgeSet :=
  coordinateIso.mapEdgeSet (MatchingJoin.crossEdge first_part_ne_second)

/-- Every unordered edge is an automorphic image of one of the two representatives. -/
theorem atMostTwoEdgeOrbits (e : graph.edgeSet) :
    (∃ f : graph ≃g graph, f.mapEdgeSet matchingEdge = e) ∨
    (∃ f : graph ≃g graph, f.mapEdgeSet crossEdge = e) := by
  obtain ⟨e, rfl⟩ := coordinateIso.mapEdgeSet.surjective e
  have transport (r : (MatchingJoin.matchingJoin 4).edgeSet)
      (f : MatchingJoin.matchingJoin 4 ≃g MatchingJoin.matchingJoin 4) (h : f.mapEdgeSet r = e) :
      SimpleGraph.Iso.mapEdgeSet (RelIso.trans coordinateIso.symm (RelIso.trans f coordinateIso))
        (coordinateIso.mapEdgeSet r) = coordinateIso.mapEdgeSet e := by
    rw [mapEdgeSet_trans, mapEdgeSet_trans]
    change coordinateIso.mapEdgeSet
      (f.mapEdgeSet (coordinateIso.mapEdgeSet.symm (coordinateIso.mapEdgeSet r))) = _
    rw [Equiv.symm_apply_apply, h]
  rcases MatchingJoin.matchingJoin_edgeOrbitCover first_part_ne_second e with ⟨f, h⟩ | ⟨f, h⟩
  · exact Or.inl ⟨_, transport _ f h⟩
  · exact Or.inr ⟨_, transport _ f h⟩

end D5.S3.Combinatorics.Graph.VertexConnectivity.DegreeThirteenWitness
