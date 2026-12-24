/- GID: D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicSizeReduction
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroForcing/SubcubicSizeReduction
   mirror-E: none(waiver:structural-proof)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic]
   utility: none
   digest: A strict component score below order thirty-five requires a core of order at most ten. -/

import D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCoreBound
import D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicEligibleGraph
import D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicIncidenceBounds
import D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicTriangleDeletion

/-! # Size reduction for a violating complement component -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicSizeReduction

open Finset SimpleGraph SubcubicLogConcavity SubcubicComponentCounts
open SubcubicEligibleGraph SubcubicIncidenceBounds SubcubicTriangleDeletion
open scoped Sym2

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem card_of_two_roots [Finite V] (G : SimpleGraph V) {a b : V}
    (hcover : ∀ v, G.Reachable a v ∨ G.Reachable b v) :
    Nat.card V ≤ Nat.card G.edgeSet + 2 := by
  classical
  let := Fintype.ofFinite V
  let G' := G ⊔ edge a b
  have hab : G'.Reachable a b := by
    by_cases h : a = b
    · subst b
      exact Reachable.rfl
    · exact (show G'.Adj a b from Or.inr ((edge_adj a b a b).mpr ⟨Or.inl ⟨rfl, rfl⟩, h⟩)).reachable
  have hroot (v : V) : G'.Reachable a v := by
    obtain h | h := hcover v
    · exact h.mono le_sup_left
    · exact hab.trans (h.mono le_sup_left)
  have hc : G'.Connected := (connected_iff_exists_forall_reachable (G := G')).mpr ⟨a, hroot⟩
  have hset : G'.edgeFinset ⊆ insert s(a, b) G.edgeFinset := by
    intro e he
    have hes := mem_edgeFinset.mp he
    change e ∈ (G ⊔ edge a b).edgeSet at hes
    rcases (by rwa [edgeSet_sup, Set.mem_union] at hes :
      e ∈ G.edgeSet ∨ e ∈ (edge a b).edgeSet) with h | h
    · exact mem_insert_of_mem (mem_edgeFinset.mpr h)
    · exact mem_insert.mpr (Or.inl (edgeSet_edge_subset h))
  have hle := (card_le_card hset).trans (card_insert_le s(a, b) G.edgeFinset)
  rw [edgeFinset_card, edgeFinset_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card] at hle
  exact hc.card_vert_le_card_edgeSet_add_one.trans (by omega)

variable {H : SimpleGraph V} [DecidableRel H.Adj] {C : H.ConnectedComponent}

omit [DecidableEq V] [DecidableRel H.Adj] in
private theorem card_component (C : H.ConnectedComponent) :
    Nat.card C = (vertices H C).card := by
  classical
  have he : C ≃ (vertices H C : Type _) :=
    Equiv.subtypeEquivRight fun v => (mem_vertices H C v).symm
  rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem eligible_edges_le_pairs (hH : ∀ v, (H.neighborFinset v).card ≤ 3)
    (hn : 5 ≤ Fintype.card V) :
    Nat.card (eligibleGraph C).edgeSet ≤ (extendible H C 2).card := by
  classical
  let Q := eligibleGraph C
  let : Fintype C := Fintype.ofFinite _
  let val : C ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  refine card_le_card_of_injOn (fun e : Sym2 C => e.toFinset.map val) ?_ ?_
  · intro e
    refine e.inductionOn ?_
    intro a b hab
    change (s(a, b) : Sym2 C).toFinset.map val ∈ extendible H C 2
    rw [Sym2.toFinset_mk_eq, map_insert, map_singleton]
    exact (adj_iff_mem_extendible hH hn C a b).mp (Q.mem_edgeSet.mp (mem_edgeFinset.mp hab))
  · intro e
    refine e.inductionOn ?_
    intro a b hab e'
    refine e'.inductionOn ?_
    intro c d hcd h
    change ((s(a, b) : Sym2 C).toFinset.map val) = (s(c, d).toFinset.map val) at h
    rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at h
    have hset := Finset.map_injective val h
    have hcd' := (Q.mem_edgeSet.mp (mem_edgeFinset.mp hcd)).ne
    have hc : c ∈ ({a, b} : Finset C) := hset.symm ▸ mem_insert_self _ _
    have hd : d ∈ ({a, b} : Finset C) := hset.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · exact (hcd' rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hcd' rfl).elim

/-- A component with a productive triple has enough eligible edges to satisfy the
connectivity-preserving deletion inequality. -/
theorem productive_deletion_bound (hH : ∀ v, (H.neighborFinset v).card ≤ 3)
    (hn : 5 ≤ Fintype.card V) (C : H.ConnectedComponent) (ht : (extendible H C 3).Nonempty) :
    (vertices H C).card + (extendible H C 3).card ≤
      (extendible H C 2).card + 2 + (extendible H C 3).card / 4 := by
  classical
  let : Fintype C := Fintype.ofFinite _
  let Q := eligibleGraph C
  let T := extendible H C 3
  let val : C ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let liftSet (S : Finset V) : Finset C := univ.filter fun v => val v ∈ S
  have hmap {S : Finset V} (hS : S ∈ T) : (liftSet S).map val = S := by
    ext v
    rw [mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, rfl⟩
      exact (mem_filter.mp ha).2
    · intro hv
      have hs := (mem_filter.mp (mem_filter.mp hS).1).2 hv
      exact ⟨⟨v, (mem_vertices H C _).mp hs⟩, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩
  have hinj : Set.InjOn liftSet (↑T : Set (Finset V)) := by
    intro S hs U hu he
    rw [← hmap hs, ← hmap hu, he]
  have hcard {S : Finset V} (hS : S ∈ T) : (liftSet S).card = 3 := by
    rw [← card_map val, hmap hS]
    exact (mem_whiteSets.mp (mem_filter.mp (mem_filter.mp hS).1).1).1
  have hadj {S : Finset V} (hS : S ∈ T) {a b : C}
      (ha : a ∈ liftSet S) (hb : b ∈ liftSet S) (hne : a ≠ b) : Q.Adj a b := by
    have hne' : a.val ≠ b.val := fun h => hne (Subtype.ext h)
    have hp : ({a.val, b.val} : Finset V) ∈ S.powersetCard 2 :=
      mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨(mem_filter.mp ha).2,
        singleton_subset_iff.mpr (mem_filter.mp hb).2⟩, card_pair hne'⟩
    exact (adj_iff_mem_extendible hH hn C a b).mpr (productive_pair_viable
      (mem_biUnion.mpr ⟨S, hS, hp⟩))
  let U := T.image liftSet
  have hU : ∀ S ∈ U, S.card = 3 ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Q.Adj a b := by
    intro S hS
    obtain ⟨S, hs, rfl⟩ := mem_image.mp hS
    exact ⟨hcard hs, fun _ ha _ hb hne => hadj hs ha hb hne⟩
  have hmult (e : Sym2 C) (he : ¬ e.IsDiag) : (through U e).card ≤ 2 := by
    by_cases hne : (through U e).Nonempty
    · obtain ⟨S, hS⟩ := hne
      have hwhite : e.toFinset.map val ∈ whiteSets Hᶜ 2 := by
        revert he hS
        refine e.inductionOn ?_
        intro a b hne hS
        obtain ⟨hs, hsub⟩ := mem_filter.mp hS
        have hab := (hU S hs).2 a (hsub (by simp [Sym2.toFinset_mk_eq]))
          b (hsub (by simp [Sym2.toFinset_mk_eq])) (by simpa using hne)
        rw [Sym2.toFinset_mk_eq, map_insert, map_singleton]
        exact (mem_filter.mp (mem_filter.mp ((adj_iff_mem_extendible hH hn C a b).mp hab)).1).1
      refine (card_le_card_of_injOn (fun S => S.map val) ?_ ?_).trans
        (card_productive_supersets_le_two hH (C := C) hwhite)
      · intro S hS
        obtain ⟨hS, hsub⟩ := mem_filter.mp hS
        obtain ⟨R, hR, rfl⟩ := mem_image.mp hS
        change (liftSet R).map val ∈ T.filter (e.toFinset.map val ⊆ ·)
        rw [hmap hR]
        exact mem_filter.mpr ⟨hR, hmap hR ▸ Finset.map_subset_map.mpr hsub⟩
      · exact (Finset.map_injective val).injOn
    · simp [not_nonempty_iff_eq_empty.mp hne]
  obtain ⟨S, hS⟩ := ht
  obtain ⟨a, b, c, hab, _, _, hSabc⟩ := card_eq_three.mp (hcard hS)
  have he : ∃ a b, Q.Adj a b := ⟨a, b, hadj hS (by simp [hSabc]) (by simp [hSabc]) hab⟩
  obtain ⟨a, b, hroots⟩ := eligible_two_roots C he
  obtain ⟨G', _, hreach, hdelete⟩ := triangle_deletions Q U hU hmult
  have hm := card_of_two_roots G' (a := a) (b := b) (by simpa only [hreach] using hroots)
  have hq := eligible_edges_le_pairs (C := C) hH hn
  have ht' : U.card = T.card := card_image_of_injOn hinj
  rw [card_component C] at hm
  change 4 * Nat.card G'.edgeSet + 3 * U.card ≤ 4 * Nat.card Q.edgeSet at hdelete
  rw [ht'] at hdelete
  change Nat.card Q.edgeSet ≤ _ at hq
  change (vertices H C).card + T.card ≤ (extendible H C 2).card + 2 + T.card / 4
  omega

/-- At ambient order eleven through thirty-four, a component whose score strictly
violates the bound has at most nine vertices, or eight at ambient order at least twelve. -/
theorem violating_component_order_le (hH : ∀ v, (H.neighborFinset v).card ≤ 3)
    (hn : 11 ≤ Fintype.card V) (hn' : Fintype.card V ≤ 34) (C : H.ConnectedComponent)
    (hf : componentCount H 3 C ^ 2 < (Fintype.card V).choose 2 * componentCount H 4 C) :
    (vertices H C).card ≤ 9 ∧
      (12 ≤ Fintype.card V → (vertices H C).card ≤ 8) := by
  have hy := quadruples_le H hH C
  have ht : 1 ≤ (extendible H C 3).card := by
    by_contra! h
    have hz : (extendible H C 3).card = 0 := by omega
    simp only [hz, Nat.mul_zero, Nat.le_zero] at hy
    simp [hy] at hf
  have hpn : (extendible H C 3).card ≤ Fintype.card V :=
    (productive_le_order H hH C).trans (card_le_univ _)
  obtain ⟨hsm, hsq⟩ := productive_pair_bounds H hH C
  exact SubcubicCoreBound.core_order_le hn hn' ht hpn hsm hsq
    (productive_incidence H hH (by omega) C) (productive_lower_bound hH (by omega) C)
    (eligible_lower_bound hH (by omega) C) hy
    (productive_deletion_bound hH (by omega) C (card_pos.mp ht)) hf

/-- Every violating component below ambient order thirty-five lies within the
connected catalog range of order at most ten. -/
theorem small_violating_component (hH : ∀ v, (H.neighborFinset v).card ≤ 3)
    (hn : Fintype.card V ≤ 34) (C : H.ConnectedComponent)
    (hf : componentCount H 3 C ^ 2 < (Fintype.card V).choose 2 * componentCount H 4 C) :
    (vertices H C).card ≤ 10 := by
  by_cases h : 11 ≤ Fintype.card V
  · exact (violating_component_order_le hH h hn C hf).1.trans (by decide)
  · exact (card_le_univ _).trans (by omega)

/-- The order-thirty-five minimum follows from the score inequality on components
of order at most ten at ambient orders five through thirty-four. -/
theorem order35_minimum_of_small_component_bound
    (hsmall : ∀ (n : ℕ), 5 ≤ n → n < 35 →
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        (∀ u, (H.neighborFinset u).card ≤ 3) →
        ∀ C : H.ConnectedComponent, (vertices H C).card ≤ 10 →
          n.choose 2 * componentCount H 4 C ≤ componentCount H 3 C ^ 2) :
    IsLeast {n : ℕ | ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      (∀ u, (H.neighborFinset u).card ≤ 3) ∧
        ∃ i : ℕ, whiteCoefficient Hᶜ (i + 1) ^ 2 <
          whiteCoefficient Hᶜ i * whiteCoefficient Hᶜ (i + 2)} 35 := by
  apply order35_minimum_of_component_bound
  intro n hn hn' H dec hH C
  by_contra! hf
  have hf' : componentCount H 3 C ^ 2 < (Fintype.card (Fin n)).choose 2 *
      componentCount H 4 C := by simpa using hf
  have hm := small_violating_component hH (by simpa using Nat.le_of_lt_succ hn') C hf'
  exact (not_lt_of_ge (hsmall n hn hn' H hH C hm)) hf

#print axioms productive_deletion_bound
#print axioms violating_component_order_le
#print axioms small_violating_component
#print axioms order35_minimum_of_small_component_bound

end D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicSizeReduction
