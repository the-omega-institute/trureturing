/- GID: D5/S3/Combinatorics/OddIndependence/CaroProblem37
   generality: I
   mirror-B: D5/B/S3/Combinatorics/OddIndependence/CaroProblem37
   mirror-E: none(waiver:odd-independence-existence)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Bipartite]
   utility: none
   digest: The generalized Petersen graph GP(7,2) has maximum odd independent open neighborhoods. -/

import D5.S3.Combinatorics.OddIndependence.OddCubeSyndrome
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-! An additional graph for the existence question in Caro et al., arXiv:2509.20763v2, p. 31. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.OddIndependence.CaroProblem37

open Finset SimpleGraph
open OddCubeSyndrome (IsOddIndependent)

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

private abbrev neighbors := gpGraph.neighborFinset

private theorem order : Fintype.card Vertex = 14 := by
  change Fintype.card (Fin 7 ⊕ Fin 7) = 14
  rw [Fintype.card_sum, Fintype.card_fin]

private theorem outer_neighbors (i : ZMod 7) :
    neighbors (.inl i) = {.inl (i + 1), .inl (i + 6), .inr i} := by
  ext (j | j)
  · simp [mem_neighborFinset, gpGraph, adjacent]
    have step : i = j + 1 ↔ j = i + 6 := by
      rw [eq_comm, ← eq_sub_iff_add_eq, sub_eq_add_neg]
      rfl
    rw [step]
  · simp [mem_neighborFinset, gpGraph, adjacent, eq_comm]

private theorem inner_neighbors (i : ZMod 7) :
    neighbors (.inr i) = {.inr (i + 2), .inr (i + 5), .inl i} := by
  ext (j | j)
  · simp [mem_neighborFinset, gpGraph, adjacent, eq_comm]
  · simp [mem_neighborFinset, gpGraph, adjacent]
    have step : i = j + 2 ↔ j = i + 5 := by
      rw [eq_comm, ← eq_sub_iff_add_eq, sub_eq_add_neg]
      rfl
    rw [step]

private theorem cubic : ∀ v, (neighbors v).card = 3 := by
  rintro (i | i)
  · rw [outer_neighbors, card_insert_of_notMem, card_pair (by simp)]
    simp only [mem_insert, mem_singleton, Sum.inl.injEq, add_right_inj, reduceCtorEq, or_false]
    decide
  · rw [inner_neighbors, card_insert_of_notMem, card_pair (by simp)]
    simp only [mem_insert, mem_singleton, Sum.inr.injEq, add_right_inj, reduceCtorEq, or_false]
    decide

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
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := gpGraph.is3Clique_iff.mp hs
  rcases a with (i | i) <;> rcases b with (j | j) <;> rcases c with (k | k)
  all_goals
    have hi := ZMod.val_lt i
    have hj := ZMod.val_lt j
    have hk := ZMod.val_lt k
    simp only [gpGraph, adjacent, ← (ZMod.val_injective 7).eq_iff, ZMod.val_add,
      ZMod.val_one_eq_one_mod, ZMod.val_two_eq_two_mod] at hab hac hbc
    omega

private theorem not_bipartite : ¬ gpGraph.IsBipartite := by
  let p : gpGraph.Walk (.inl 0) (.inl 0) := by
    refine .cons (v := .inl 1) ?_ (.cons (v := .inl 2) ?_
      (.cons (v := .inr 2) ?_ (.cons (v := .inr 0) ?_ (.cons ?_ .nil))))
    · exact Or.inl rfl
    · exact Or.inl rfl
    · rfl
    · exact Or.inr rfl
    · rfl
  have hp : Odd p.length := ⟨2, rfl⟩
  intro h
  have hlow := p.three_le_chromaticNumber_of_odd_loop hp
  exact (by decide : ¬ (3 : ℕ∞) ≤ 2) (hlow.trans h.chromaticNumber_le)

private theorem common_neighbors_le_one (x v : Vertex) (h : x ≠ v) :
    (neighbors x ∩ neighbors v).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [mem_inter, mem_neighborFinset] at ha hb
  rcases ha with ⟨hxa, hva⟩
  rcases hb with ⟨hxb, hvb⟩
  rcases x with (i | i) <;> rcases v with (j | j) <;>
    rcases a with (k | k) <;> rcases b with (l | l)
  all_goals
    have hi := ZMod.val_lt i
    have hj := ZMod.val_lt j
    have hk := ZMod.val_lt k
    have hl := ZMod.val_lt l
    simp only [gpGraph, adjacent, ne_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      ← (ZMod.val_injective 7).eq_iff, ZMod.val_add, ZMod.val_one_eq_one_mod,
      ZMod.val_two_eq_two_mod, Nat.reduceMod] at h hxa hva hxb hvb ⊢
    omega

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
  by_cases h : x = v
  · subst x
    rw [inter_self, cubic]
    exact Or.inr (by decide)
  · have hle := common_neighbors_le_one x v h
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

-- The offset is measured from the center on both rings.
private theorem add_of_offset {i j : ZMod 7} {n : ℕ} (h : (j - i).val = n) :
    j = i + (n : ZMod 7) := by
  rw [← h, ZMod.natCast_zmod_val, add_sub_cancel]

-- Two edges to the enlarged set force a vertex that has an edge back into the set.
private theorem extra_vertex (v x : Vertex) (hx : x ∉ neighbors v) :
    (neighbors x ∩ neighbors v).Nonempty ∨
    ∃ w z : Vertex, 2 ≤ (neighbors w ∩ insert x (neighbors v)).card ∧
      z ∈ neighbors w ∧ (neighbors z ∩ insert x (neighbors v)).Nonempty := by
  by_cases h : (neighbors x ∩ neighbors v).Nonempty
  · exact Or.inl h
  right
  have outside : ¬ gpGraph.Adj v x := (mem_neighborFinset _ _ _).not.mp hx
  have avoid (u : Vertex) (hvu : gpGraph.Adj v u) (hxu : gpGraph.Adj x u) : False :=
    h ⟨u, mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hxu,
      (mem_neighborFinset _ _ _).mpr hvu⟩⟩
  have force (w z y u : Vertex)
      (hwx : gpGraph.Adj w x) (hwy : gpGraph.Adj w y) (hvy : gpGraph.Adj v y)
      (hwz : gpGraph.Adj w z) (hzu : gpGraph.Adj z u) (hvu : gpGraph.Adj v u) :
      ∃ w z : Vertex, 2 ≤ (neighbors w ∩ insert x (neighbors v)).card ∧
        z ∈ neighbors w ∧ (neighbors z ∩ insert x (neighbors v)).Nonempty := by
    have hy := (mem_neighborFinset _ _ _).mpr hvy
    have hxy : x ≠ y := fun heq => hx (heq ▸ hy)
    have hsub : {x, y} ⊆ neighbors w ∩ insert x (neighbors v) :=
      insert_subset
        (mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hwx, mem_insert_self _ _⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr
          ⟨(mem_neighborFinset _ _ _).mpr hwy, mem_insert_of_mem hy⟩))
    have hcard := card_le_card hsub
    rw [card_pair hxy] at hcard
    exact ⟨w, z, hcard, (mem_neighborFinset _ _ _).mpr hwz,
      u, mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hzu,
        mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr hvu)⟩⟩
  rcases v with (i | i) <;> rcases x with (j | j)
  · -- Outer center and outer extra vertex.
    have h0 : (j - i).val ≠ 0 := by
      intro hd
      have hj := add_of_offset hd
      simp at hj
      subst j
      exact avoid (.inr i) rfl rfl
    have h1 : (j - i).val ≠ 1 := by
      intro hd
      exact outside (Or.inl (add_of_offset hd))
    have h2 : (j - i).val ≠ 2 := by
      intro hd
      have hj := add_of_offset hd
      subst j
      exact avoid (.inl (i + 1)) (Or.inl rfl) (Or.inr (by ring))
    have h5 : (j - i).val ≠ 5 := by
      intro hd
      have hj := add_of_offset hd
      subst j
      exact avoid (.inl (i + 6)) (Or.inr (by rw [add_assoc]; simp [show (6 + 1 : ZMod 7) = 0 from rfl]))
        (Or.inl (by ring))
    have h6 : (j - i).val ≠ 6 := by
      intro hd
      exact outside (Or.inr (by rw [add_of_offset hd, add_assoc]; simp [show (6 + 1 : ZMod 7) = 0 from rfl]))
    have hd := ZMod.val_lt (j - i)
    have offsets : (j - i).val = 3 ∨ (j - i).val = 4 := by omega
    rcases offsets with hd | hd
    · have hj := add_of_offset hd
      subst j
      refine force (.inl (i + 2)) (.inr (i + 2)) (.inl (i + 1)) (.inr i) ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (simp [gpGraph, adjacent, add_assoc] <;> decide)
    · have hj := add_of_offset hd
      subst j
      refine force (.inl (i + 5)) (.inr (i + 5)) (.inl (i + 6)) (.inr i) ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (simp [gpGraph, adjacent, add_assoc] <;> decide)
  · -- Outer center and inner extra vertex.
    have h0 : (j - i).val ≠ 0 := by
      intro hd
      have hj := add_of_offset hd
      subst j
      exact outside (by simp [gpGraph, adjacent])
    have h1 : (j - i).val ≠ 1 := by
      intro hd
      exact avoid (.inl (i + 1)) (Or.inl rfl) (add_of_offset hd)
    have h2 : (j - i).val ≠ 2 := by
      intro hd
      exact avoid (.inr i) rfl (Or.inr (add_of_offset hd))
    have h5 : (j - i).val ≠ 5 := by
      intro hd
      have hj := add_of_offset hd
      subst j
      exact avoid (.inr i) rfl (Or.inl (by rw [add_assoc]; simp [show (5 + 2 : ZMod 7) = 0 from rfl]))
    have h6 : (j - i).val ≠ 6 := by
      intro hd
      exact avoid (.inl (i + 6)) (Or.inr (by rw [add_assoc]; simp [show (6 + 1 : ZMod 7) = 0 from rfl]))
        (add_of_offset hd)
    have hd := ZMod.val_lt (j - i)
    have offsets : (j - i).val = 3 ∨ (j - i).val = 4 := by omega
    rcases offsets with hd | hd
    · have hj := add_of_offset hd
      subst j
      refine force (.inr (i + 1)) (.inr (i + 6)) (.inl (i + 1)) (.inl (i + 6)) ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (simp [gpGraph, adjacent, add_assoc] <;> decide)
    · have hj := add_of_offset hd
      subst j
      refine force (.inr (i + 6)) (.inr (i + 1)) (.inl (i + 6)) (.inl (i + 1)) ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (simp [gpGraph, adjacent, add_assoc] <;> decide)
  · -- Inner center and outer extra vertex.
    have h0 : (j - i).val ≠ 0 := by
      intro hd
      have hj := add_of_offset hd
      subst j
      exact outside (by simp [gpGraph, adjacent])
    have h1 : (j - i).val ≠ 1 := by
      intro hd
      exact avoid (.inl i) rfl (Or.inr (add_of_offset hd))
    have h2 : (j - i).val ≠ 2 := by
      intro hd
      exact avoid (.inr (i + 2)) (Or.inl rfl) (add_of_offset hd)
    have h5 : (j - i).val ≠ 5 := by
      intro hd
      exact avoid (.inr (i + 5)) (Or.inr (by rw [add_assoc]; simp [show (5 + 2 : ZMod 7) = 0 from rfl]))
        (add_of_offset hd)
    have h6 : (j - i).val ≠ 6 := by
      intro hd
      have hj := add_of_offset hd
      subst j
      exact avoid (.inl i) rfl (Or.inl (by rw [add_assoc]; simp [show (6 + 1 : ZMod 7) = 0 from rfl]))
    have hd := ZMod.val_lt (j - i)
    have offsets : (j - i).val = 3 ∨ (j - i).val = 4 := by omega
    rcases offsets with hd | hd
    · have hj := add_of_offset hd
      subst j
      refine force (.inl (i + 2)) (.inl (i + 1)) (.inr (i + 2)) (.inl i) ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (simp [gpGraph, adjacent, add_assoc] <;> decide)
    · have hj := add_of_offset hd
      subst j
      refine force (.inl (i + 5)) (.inl (i + 6)) (.inr (i + 5)) (.inl i) ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (simp [gpGraph, adjacent, add_assoc] <;> decide)
  · -- Inner center and inner extra vertex.
    have h0 : (j - i).val ≠ 0 := by
      intro hd
      have hj := add_of_offset hd
      simp at hj
      subst j
      exact avoid (.inl i) rfl rfl
    have h2 : (j - i).val ≠ 2 := by
      intro hd
      exact outside (Or.inl (add_of_offset hd))
    have h3 : (j - i).val ≠ 3 := by
      intro hd
      have hj := add_of_offset hd
      subst j
      exact avoid (.inr (i + 5)) (Or.inr (by rw [add_assoc]; simp [show (5 + 2 : ZMod 7) = 0 from rfl]))
        (Or.inl (by ring))
    have h4 : (j - i).val ≠ 4 := by
      intro hd
      have hj := add_of_offset hd
      subst j
      exact avoid (.inr (i + 2)) (Or.inl rfl) (Or.inr (by ring))
    have h5 : (j - i).val ≠ 5 := by
      intro hd
      exact outside (Or.inr (by rw [add_of_offset hd, add_assoc]; simp [show (5 + 2 : ZMod 7) = 0 from rfl]))
    have hd := ZMod.val_lt (j - i)
    have offsets : (j - i).val = 1 ∨ (j - i).val = 6 := by omega
    rcases offsets with hd | hd
    · have hj := add_of_offset hd
      subst j
      refine force (.inl (i + 1)) (.inl (i + 2)) (.inl i) (.inr (i + 2)) ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (simp [gpGraph, adjacent, add_assoc] <;> decide)
    · have hj := add_of_offset hd
      subst j
      refine force (.inl (i + 6)) (.inl (i + 5)) (.inl i) (.inr (i + 5)) ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (simp [gpGraph, adjacent, add_assoc] <;> decide)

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
