/- GID: D5/S3/Combinatorics/Graph/Products/BoyerWellHuedFirstGap
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Products/BoyerWellHuedFirstGap
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex]
   utility: none
   digest: A clique with pendants gives a connected corona realizing every first gap in the published range. -/

import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Preorder.Finite

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Products.BoyerWellHuedFirstGap

open Finset SimpleGraph

private abbrev Base (m r : ℕ) := Fin m ⊕ Fin r
private abbrev Vertex (m r : ℕ) := Base m r ⊕ Base m r

variable {m r : ℕ}

private def baseAdj (root : Fin m) : Base m r → Base m r → Prop
  | .inl i, .inl j => i ≠ j
  | .inl i, .inr _ => i = root
  | .inr _, .inl j => j = root
  | .inr _, .inr _ => False

private def corona (root : Fin m) : SimpleGraph (Vertex m r) where
  Adj
    | .inl x, .inl y => baseAdj root x y
    | .inl x, .inr y => x = y
    | .inr x, .inl y => y = x
    | .inr _, .inr _ => False
  symm := by
    constructor
    intro x y
    rcases x with x | x <;> rcases y with y | y
    · rcases x with i | p <;> rcases y with j | q
      · exact Ne.symm
      all_goals exact id
    all_goals exact id
  loopless := by
    constructor
    rintro ((i | p) | x) <;> simp [baseAdj]

private theorem corona_connected (root : Fin m) : (corona (r := r) root).Connected := by
  apply (connected_iff_exists_forall_reachable (G := corona root)).mpr
  refine ⟨.inl (.inl root), ?_⟩
  have base_reachable (x : Base m r) :
      (corona root).Reachable (.inl (.inl root)) (.inl x) := by
    rcases x with i | p
    · by_cases h : root = i
      · subst i
        exact .rfl
      · exact Adj.reachable (G := corona root) h
    · exact Adj.reachable (G := corona root) rfl
  rintro (x | x)
  · exact base_reachable x
  · exact (base_reachable x).trans (Adj.reachable (G := corona root) rfl)

private def clique (m r : ℕ) : Finset (Vertex m r) :=
  univ.map (Function.Embedding.inl.trans Function.Embedding.inl)

@[simp] private theorem mem_clique {v : Vertex m r} :
    v ∈ clique m r ↔ ∃ i : Fin m, v = .inl (.inl i) := by
  simp [clique, eq_comm]

@[simp] private theorem card_clique : (clique m r).card = m := by
  simp [clique]

private theorem one_color_pairs (root : Fin m) {S : Finset (Vertex m r)}
    (hS : Maximal (fun T : Finset (Vertex m r) =>
      ((corona root).induce (T : Set (Vertex m r))).Colorable 1) S)
    (x : Base m r) :
    (Sum.inl x ∈ S ∨ Sum.inr x ∈ S) ∧ ¬ (Sum.inl x ∈ S ∧ Sum.inr x ∈ S) := by
  classical
  have no_edges := eq_bot_iff_forall_not_adj.mp (colorable_one_iff.mp hS.1)
  have exclusive : ¬ (Sum.inl x ∈ S ∧ Sum.inr x ∈ S) := by
    rintro ⟨hb, hl⟩
    exact no_edges ⟨.inl x, hb⟩ ⟨.inr x, hl⟩ rfl
  refine ⟨?_, exclusive⟩
  by_contra! h
  have add_leaf : ((corona root).induce
      ((insert (.inr x) S : Finset (Vertex m r)) : Set (Vertex m r))).Colorable 1 := by
    apply colorable_one_iff.mpr
    apply eq_bot_iff_forall_not_adj.mpr
    rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
    change u ∈ insert (.inr x) S at hu
    change v ∈ insert (.inr x) S at hv
    change (corona root).Adj u v at huv
    rcases mem_insert.mp hu with rfl | hu <;> rcases mem_insert.mp hv with rfl | hv
    · exact (corona root).irrefl huv
    · cases v with
      | inl y =>
        change y = x at huv
        subst y
        exact h.1 hv
      | inr y => exact huv
    · cases u with
      | inl y =>
        change y = x at huv
        subst y
        exact h.1 hu
      | inr y => exact huv
    · exact no_edges ⟨u, hu⟩ ⟨v, hv⟩ huv
  exact h.2 (hS.2 add_leaf (subset_insert _ _) (mem_insert_self _ _))

private theorem one_color_card (root : Fin m) {S : Finset (Vertex m r)}
    (hS : Maximal (fun T : Finset (Vertex m r) =>
      ((corona root).induce (T : Set (Vertex m r))).Colorable 1) S) :
    S.card = m + r := by
  classical
  have hcard : (univ : Finset (Base m r)).card = m + r := by simp [Base]
  rw [← hcard]
  refine card_bij (fun v _ => Sum.elim id id v) (fun _ _ => mem_univ _) ?_ ?_
  · intro u hu v hv huv
    cases u with
    | inl x =>
      cases v with
      | inl y => exact congrArg Sum.inl huv
      | inr y =>
        change x = y at huv
        subst y
        exact ((one_color_pairs root hS x).2 ⟨hu, hv⟩).elim
    | inr x =>
      cases v with
      | inl y =>
        change x = y at huv
        subst y
        exact ((one_color_pairs root hS x).2 ⟨hv, hu⟩).elim
      | inr y => exact congrArg Sum.inr huv
  · intro x _
    rcases (one_color_pairs root hS x).1 with hb | hl
    · exact ⟨.inl x, hb, rfl⟩
    · exact ⟨.inr x, hl, rfl⟩

private theorem colorable_iff_card_clique (root : Fin m) {k : ℕ} (hk : 2 ≤ k)
    (S : Finset (Vertex m r)) :
    ((corona root).induce (S : Set (Vertex m r))).Colorable k ↔
      (S ∩ clique m r).card ≤ k := by
  classical
  constructor
  · intro hcolor
    let f (v : ↑(S ∩ clique m r)) : (S : Set (Vertex m r)) :=
      ⟨v, (mem_inter.mp v.property).1⟩
    have hadj : Pairwise (fun x y => ((corona root).induce (S : Set (Vertex m r))).Adj (f x) (f y)) := by
      intro x y hxy
      obtain ⟨i, hi⟩ := mem_clique.mp (mem_inter.mp x.property).2
      obtain ⟨j, hj⟩ := mem_clique.mp (mem_inter.mp y.property).2
      change (corona root).Adj x.val y.val
      rw [hi, hj]
      intro heq
      change i = j at heq
      subst j
      exact hxy (Subtype.ext (hi.trans hj.symm))
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
      hcolor.card_le_of_pairwise_adj f hadj
  · intro hcard
    let chosen := S ∩ clique m r
    let index : chosen ↪ Fin k :=
      (Fintype.equivFin chosen).toEmbedding.trans
        (Fin.castLEEmb (by simpa only [Fintype.card_coe] using hcard))
    let zero : Fin k := ⟨0, by omega⟩
    let one : Fin k := ⟨1, by omega⟩
    let other (c : Fin k) := if c = zero then one else zero
    have other_ne (c : Fin k) : other c ≠ c := by
      by_cases h : c = zero
      · subst c
        simp [other, one, zero, Fin.ext_iff]
      · simpa [other, h] using Ne.symm h
    let cliqueColor (i : Fin m) : Fin k :=
      if h : Sum.inl (Sum.inl i) ∈ chosen then index ⟨_, h⟩ else zero
    have distinguish {i j : Fin m} (hi : Sum.inl (Sum.inl i) ∈ S)
        (hj : Sum.inl (Sum.inl j) ∈ S) (hne : i ≠ j) :
        cliqueColor i ≠ cliqueColor j := by
      have hi' : Sum.inl (Sum.inl i) ∈ chosen := mem_inter.mpr ⟨hi, mem_clique.mpr ⟨i, rfl⟩⟩
      have hj' : Sum.inl (Sum.inl j) ∈ chosen := mem_inter.mpr ⟨hj, mem_clique.mpr ⟨j, rfl⟩⟩
      simp only [cliqueColor, dite_eq_left hi', dite_eq_left hj']
      intro heq
      exact hne (Sum.inl.inj (Sum.inl.inj (congrArg Subtype.val (index.injective heq))))
    let baseColor : Base m r → Fin k
      | .inl i => cliqueColor i
      | .inr _ => other (cliqueColor root)
    let color : Vertex m r → Fin k
      | .inl x => baseColor x
      | .inr x => other (baseColor x)
    refine ⟨Coloring.mk (fun v => color v.val) ?_⟩
    rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
    change (corona root).Adj u v at huv
    change color u ≠ color v
    rcases u with x | x <;> rcases v with y | y
    · rcases x with i | p <;> rcases y with j | q
      · exact distinguish hu hv huv
      · change i = root at huv
        subst i
        exact (other_ne _).symm
      · change j = root at huv
        subst j
        exact other_ne _
      · exact huv.elim
    · change x = y at huv
      subst y
      exact (other_ne _).symm
    · change y = x at huv
      subst x
      exact other_ne _
    · exact huv.elim

private theorem maximal_card_at_least_two (root : Fin m) {k : ℕ} (hk : 2 ≤ k)
    {S : Finset (Vertex m r)}
    (hS : Maximal (fun T : Finset (Vertex m r) =>
      ((corona root).induce (T : Set (Vertex m r))).Colorable k) S) :
    S.card = m + r + r + min k m := by
  classical
  have upper := (colorable_iff_card_clique root hk S).mp hS.1
  have all_nonclique (v : Vertex m r) (hv : v ∉ clique m r) : v ∈ S := by
    apply hS.2 _ (subset_insert _ _) (mem_insert_self _ _)
    apply (colorable_iff_card_clique root hk _).mpr
    rwa [inter_comm (insert v S), inter_insert_of_notMem hv, inter_comm]
  have clique_count : (S ∩ clique m r).card = min k m := by
    have upper_m : (S ∩ clique m r).card ≤ m := by
      simpa using card_le_card (inter_subset_right (s₁ := S) (s₂ := clique m r))
    apply le_antisymm (le_min upper upper_m)
    by_contra! hlt
    have hmiss : (S ∩ clique m r).card < (clique m r).card := by
      rw [card_clique]
      exact lt_of_lt_of_le hlt (min_le_right _ _)
    obtain ⟨x, hx⟩ := sdiff_nonempty_of_card_lt_card hmiss
    obtain ⟨hxC, hxI⟩ := mem_sdiff.mp hx
    have hxS : x ∉ S := fun hs => hxI (mem_inter.mpr ⟨hs, hxC⟩)
    apply hxS
    apply hS.2 _ (subset_insert _ _) (mem_insert_self _ _)
    apply (colorable_iff_card_clique root hk _).mpr
    rw [inter_comm, inter_insert_of_mem hxC, card_insert_of_notMem]
    · rw [inter_comm]
      exact Nat.succ_le_of_lt (lt_of_lt_of_le hlt (min_le_left _ _))
    · simpa [inter_comm] using hxI
  have hdiff : S \ clique m r = univ \ clique m r := by
    ext v
    simp only [mem_sdiff, mem_univ, true_and]
    exact ⟨And.right, fun hv => ⟨all_nonclique v hv, hv⟩⟩
  have total : (univ : Finset (Vertex m r)).card = (m + r) + (m + r) := by
    simp [Vertex, Base]
  have nonclique_count : (S \ clique m r).card = m + r + r := by
    rw [hdiff]
    have h := card_sdiff_add_card_inter (univ : Finset (Vertex m r)) (clique m r)
    rw [univ_inter, card_clique, total] at h
    omega
  rw [← card_sdiff_add_card_inter S (clique m r), nonclique_count, clique_count]

/-- The existence question in §5 of Boyer, Kuenzel, Lyle and Pellico.
The graph applies the corona rule of Goddard, Kuenzel and Melville, §3.2,
DOI 10.1016/j.dam.2022.06.010. -/
theorem result (a j : ℕ) (hj : 4 ≤ j) (ha : j + 2 ≤ a) :
    ∃ (V : Type) (F : Fintype V) (G : SimpleGraph V) (order : ℕ → ℕ),
      @Fintype.card V F = 2 * a ∧ G.Connected ∧ order 1 = a ∧ order 2 = a + j ∧
        ∀ k : ℕ, 1 ≤ k →
          (∃ S : Finset V, Maximal (fun T : Finset V => (G.induce (T : Set V)).Colorable k) S) ∧
          ∀ S : Finset V,
            Maximal (fun T : Finset V => (G.induce (T : Set V)).Colorable k) S →
              S.card = order k := by
  classical
  let m := a - j + 2
  let r := j - 2
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hbase : m + r = a := by dsimp [m, r]; omega
  let root : Fin m := ⟨0, by omega⟩
  let order (k : ℕ) := if k = 1 then a else m + r + r + min k m
  refine ⟨Vertex m r, inferInstance, corona root, order, ?_, corona_connected root, ?_, ?_, ?_⟩
  · simp [Vertex, Base, hbase, two_mul]
  · simp [order]
  · have hmin : min 2 m = 2 := min_eq_left hm
    simp only [order, Nat.reduceEqDiff, ite_false, hbase, hmin]
    dsimp [r]
    omega
  · intro k hk
    constructor
    · let P : Set (Finset (Vertex m r)) :=
        {T | ((corona root).induce (T : Set (Vertex m r))).Colorable k}
      have hP : P.Nonempty := by
        refine ⟨∅, ?_⟩
        exact ⟨Coloring.mk (fun v => (notMem_empty v.val v.property).elim)
          (fun {v} => (notMem_empty v.val v.property).elim)⟩
      exact (Set.toFinite P).exists_maximal hP
    · intro S hS
      by_cases h : k = 1
      · subst k
        simpa [order, hbase] using one_color_card root hS
      · simpa [order, h] using maximal_card_at_least_two root (by omega : 2 ≤ k) hS

#print axioms result

end D5.S3.Combinatorics.Graph.Products.BoyerWellHuedFirstGap
