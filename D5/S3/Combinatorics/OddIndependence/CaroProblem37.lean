/- GID: D5/S3/Combinatorics/OddIndependence/CaroProblem37
   generality: I
   mirror-B: D5/B/S3/Combinatorics/OddIndependence/CaroProblem37
   mirror-E: none(waiver:odd-independence-existence)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Bipartite]
   utility: none
   digest: The generalized Petersen graph GP(7,2) has maximum odd independent open neighborhoods. -/

import D5.S3.Combinatorics.OddIndependence.OddCubeSyndrome
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import D5.S3.Combinatorics.Graph.ComponentPacking.HausmannQuestion54Refutation
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-! An additional graph for the existence question in Caro et al., arXiv:2509.20763v2, p. 31. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.OddIndependence.CaroProblem37

open Finset SimpleGraph
open OddCubeSyndrome (IsOddIndependent)
open D5.S3.Combinatorics.Graph.ComponentPacking.HausmannQuestion54Refutation (counterGraph legal)

abbrev Vertex := ZMod 7 ⊕ ZMod 7

private def adjacent : Vertex → Vertex → Prop
  | .inl i, .inl j => j = i + 1 ∨ i = j + 1
  | .inr i, .inr j => j = i + 2 ∨ i = j + 2
  | .inl i, .inr j => i = j
  | .inr i, .inl j => i = j

private instance : DecidableRel adjacent := fun x y =>
  match x, y with
  | .inl i, .inl j => inferInstanceAs (Decidable (j = i + 1 ∨ i = j + 1))
  | .inr i, .inr j => inferInstanceAs (Decidable (j = i + 2 ∨ i = j + 2))
  | .inl i, .inr j => inferInstanceAs (Decidable (i = j))
  | .inr i, .inl j => inferInstanceAs (Decidable (i = j))

/-- The outer and inner rings use steps one and two, with spokes at equal indices. -/
def gpGraph : SimpleGraph Vertex where
  Adj := adjacent
  symm := ⟨by
    rintro (i | i) (j | j) h
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact h.symm⟩
  loopless := ⟨by
    rintro (i | i)
    · change ¬ (i = i + 1 ∨ i = i + 1)
      simpa using (show (1 : ZMod 7) ≠ 0 by decide)
    · change ¬ (i = i + 2 ∨ i = i + 2)
      simpa using (show (2 : ZMod 7) ≠ 0 by decide)⟩

instance : DecidableRel gpGraph.Adj :=
  inferInstanceAs (DecidableRel adjacent)

private def labelledIso : gpGraph ≃g counterGraph where
  toEquiv := finSumFinEquiv
  map_rel_iff' := by
    intro x y
    have adjacency : ∀ x y : Vertex, counterGraph.Adj
        (finSumFinEquiv x) (finSumFinEquiv y) ↔ gpGraph.Adj x y := by
      let check (a b : Vertex) : Decidable
          (counterGraph.Adj (finSumFinEquiv a) (finSumFinEquiv b) ↔ gpGraph.Adj a b) :=
        instDecidableIff
      let dec := @Fintype.decidableForallFintype Vertex _ (fun a =>
        @Fintype.decidableForallFintype Vertex _ (check a) inferInstance) inferInstance
      exact @of_decide_eq_true _ dec rfl
    exact adjacency x y

private abbrev neighbors := gpGraph.neighborFinset

private theorem order : Fintype.card Vertex = 14 := by decide

private theorem cubic : ∀ v, (neighbors v).card = 3 := by decide +kernel

private theorem connected : gpGraph.Connected := by
  have outer : ∀ i : Fin 7, gpGraph.Reachable (.inl 0) (.inl i) := by
    refine Fin.induction .rfl ?_
    intro i hi
    have h : gpGraph.Adj (.inl i.castSucc) (.inl i.succ) := Or.inl (Fin.ext (by
      change i.val + 1 = (i.val + 1) % 7
      omega))
    exact hi.trans h.reachable
  have reachable (v : Vertex) : gpGraph.Reachable (.inl 0) v := by
    cases v with
    | inl i => exact outer i
    | inr i =>
      have spoke : gpGraph.Adj (.inl i) (.inr i) := rfl
      exact (outer i).trans spoke.reachable
  exact ⟨fun x y => (reachable x).symm.trans (reachable y)⟩

private theorem triangleFree : gpGraph.CliqueFree 3 := by
  intro s hs
  obtain ⟨v, w, hw, hlen⟩ := gpGraph.is3Clique_iff_exists_cycle_length_three.mp ⟨s, hs⟩
  let p := w.map labelledIso.toHom
  have hcycle : p.IsCycle := hw.map labelledIso.injective
  have hp : p.length = 3 := (Walk.length_map _ _).trans hlen
  have hmin := legal.2.2 _ p hcycle (hp ▸ (by decide : Odd 3))
  omega

private theorem not_bipartite : ¬ gpGraph.IsBipartite := by
  obtain ⟨v, w, _, hlen⟩ := legal.2.1
  let p := w.map labelledIso.symm.toHom
  have hp : Odd p.length := by
    rw [Walk.length_map, hlen]
    decide
  intro h
  have hlow := p.three_le_chromaticNumber_of_odd_loop hp
  have hu := h.chromaticNumber_le
  exact (by decide : ¬ (3 : ℕ∞) ≤ 2) (hlow.trans hu)

private theorem intersection_count (v : Vertex) (S : Finset Vertex) :
    (gpGraph.neighborSet v ∩ (S : Set Vertex)).ncard = (neighbors v ∩ S).card := by
  simpa only [Finset.coe_inter, coe_neighborFinset] using
    Set.ncard_coe_finset (neighbors v ∩ S)

private theorem neighborhood_odd (v : Vertex) :
    IsOddIndependent gpGraph (gpGraph.neighborSet v) := by
  refine ⟨gpGraph.isIndepSet_neighborSet_of_triangleFree triangleFree v, ?_⟩
  intro x _
  refine ⟨Set.toFinite _, ?_⟩
  have hcount := intersection_count x (neighbors v)
  rw [coe_neighborFinset] at hcount
  rw [hcount]
  have common : ∀ x v : Vertex, x ≠ v → (neighbors x ∩ neighbors v).card ≤ 1 := by
    decide +kernel
  by_cases h : x = v
  · subst x
    rw [inter_self, cubic]
    exact Or.inr (by decide)
  · have hle := common x v h
    obtain hn | hn : (neighbors x ∩ neighbors v).card = 0 ∨
        (neighbors x ∩ neighbors v).card = 1 := by omega
    · exact Or.inl hn
    · rw [hn]
      exact Or.inr (by decide)

-- In a cubic graph, two selected neighbors force the third.
private theorem full_neighborhood {S : Finset Vertex}
    (hS : IsOddIndependent gpGraph (S : Set Vertex)) (v : Vertex)
    (htwo : 2 ≤ (neighbors v ∩ S).card) : neighbors v ⊆ S := by
  have hpos : 0 < (neighbors v ∩ S).card := by omega
  obtain ⟨u, hu⟩ := card_pos.mp hpos
  obtain ⟨huv, huS⟩ := mem_inter.mp hu
  have hadj := (mem_neighborFinset _ _ _).mp huv
  have hvS : v ∉ (S : Set Vertex) := fun hv => hS.1 hv huS hadj.ne hadj
  have hodd := (hS.2 v hvS).2
  rw [intersection_count] at hodd
  have hle := card_le_card (inter_subset_left (s₁ := neighbors v) (s₂ := S))
  rw [cubic] at hle
  have hthree : (neighbors v ∩ S).card = 3 := by
    rcases hodd with hzero | ⟨k, hk⟩ <;> omega
  have heq : neighbors v ∩ S = neighbors v :=
    eq_of_subset_of_card_le inter_subset_left (by rw [hthree, cubic])
  rw [← heq]
  exact inter_subset_right

-- For every extra vertex, either it already meets the neighborhood, or two vertices
-- of the enlarged set force another vertex that meets the enlarged set.
private theorem extra_vertex (v x : Vertex) (hx : x ∉ neighbors v) :
    (neighbors x ∩ neighbors v).Nonempty ∨
    ∃ w z : Vertex, 2 ≤ (neighbors w ∩ insert x (neighbors v)).card ∧
      z ∈ neighbors w ∧ (neighbors z ∩ insert x (neighbors v)).Nonempty := by
  revert v x
  decide +kernel

private theorem no_enlargement {S : Finset Vertex}
    (hS : IsOddIndependent gpGraph (S : Set Vertex)) {v : Vertex}
    (hv : neighbors v ⊆ S) : S ⊆ neighbors v := by
  intro x hxS
  by_contra hx
  have independent (z : Vertex) (hz : z ∈ S) (hn : (neighbors z ∩ S).Nonempty) : False := by
    obtain ⟨u, hu⟩ := hn
    obtain ⟨hzu, huS⟩ := mem_inter.mp hu
    have hadj := (mem_neighborFinset _ _ _).mp hzu
    exact hS.1 hz huS hadj.ne hadj
  rcases extra_vertex v x hx with ⟨u, hu⟩ | ⟨w, z, htwo, hzw, u, hu⟩
  · exact independent x hxS ⟨u, inter_subset_inter_left hv hu⟩
  · have hsub : insert x (neighbors v) ⊆ S := insert_subset hxS hv
    have hcount := card_le_card (inter_subset_inter_left (s := neighbors w) hsub)
    have hz := full_neighborhood hS w (htwo.trans hcount) hzw
    exact independent z hz ⟨u, inter_subset_inter_left hsub hu⟩

private theorem upper_bound_finset (S : Finset Vertex)
    (hS : IsOddIndependent gpGraph (S : Set Vertex)) : S.card ≤ 3 := by
  by_cases hp : ∃ v, 2 ≤ (neighbors v ∩ S).card
  · obtain ⟨v, hv⟩ := hp
    have hfull := full_neighborhood hS v hv
    exact (card_le_card (no_enlargement hS hfull)).trans_eq (cubic v)
  · let closed (v : Vertex) := insert v (neighbors v)
    have hc (v : Vertex) : (closed v).card = 4 := by
      have hself : v ∉ neighbors v := (mem_neighborFinset _ _ _).not.mpr gpGraph.irrefl
      rw [card_insert_of_notMem hself, cubic]
    have hdisjoint : (S : Set Vertex).PairwiseDisjoint closed := by
      intro a ha b hb hab
      refine disjoint_left.mpr fun v hva hvb => ?_
      rcases mem_insert.mp hva with rfl | hva
      · rcases mem_insert.mp hvb with h | hvb
        · exact hab h
        · exact hS.1 hb ha hab.symm ((mem_neighborFinset _ _ _).mp hvb)
      · rcases mem_insert.mp hvb with rfl | hvb
        · exact hS.1 ha hb hab ((mem_neighborFinset _ _ _).mp hva)
        · have hsub : {a, b} ⊆ neighbors v ∩ S := by
            simp only [Finset.insert_subset_iff, singleton_subset_iff,
              mem_inter, mem_neighborFinset]
            exact ⟨⟨((mem_neighborFinset _ _ _).mp hva).symm, ha⟩,
              ((mem_neighborFinset _ _ _).mp hvb).symm, hb⟩
          have htwo := card_le_card hsub
          rw [card_pair hab] at htwo
          exact hp ⟨v, htwo⟩
    have hpack : (S.biUnion closed).card ≤ 14 :=
      (card_le_univ _).trans_eq order
    rw [card_biUnion hdisjoint, sum_congr rfl (fun v _ => hc v), sum_const, smul_eq_mul] at hpack
    omega

/-- GP(7,2) supplies an additional graph for the existence clause of Problem 37. -/
theorem result :
    Fintype.card Vertex = 14 ∧ gpGraph.Connected ∧ gpGraph.CliqueFree 3 ∧
    gpGraph.IsRegularOfDegree 3 ∧
    (∀ v, IsOddIndependent gpGraph (gpGraph.neighborSet v) ∧
      (gpGraph.neighborSet v).ncard = 3) ∧
    (∀ S : Set Vertex, IsOddIndependent gpGraph S → S.ncard ≤ 3) ∧
    ¬ gpGraph.IsBipartite := by
  refine ⟨order, connected, triangleFree, cubic, ?_, ?_, not_bipartite⟩
  · intro v
    refine ⟨neighborhood_odd v, ?_⟩
    simpa only [coe_neighborFinset] using (Set.ncard_coe_finset _).trans (cubic v)
  · intro S hS
    let T := (Set.toFinite S).toFinset
    have hT : (T : Set Vertex) = S := (Set.toFinite S).coe_toFinset
    rw [← hT, Set.ncard_coe_finset]
    exact upper_bound_finset T (hT ▸ hS)

end D5.S3.Combinatorics.OddIndependence.CaroProblem37
