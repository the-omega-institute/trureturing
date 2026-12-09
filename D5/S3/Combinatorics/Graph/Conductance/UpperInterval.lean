/- GID: D5/S3/Combinatorics/Graph/Conductance/UpperInterval
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Conductance/UpperInterval
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The minimum rational conductance of a finite simple graph with positive degrees avoids the open interval (5/7, 3/4). -/

import D5.S3.Combinatorics.Graph.Conductance.SortedPairCuts
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

/-! Small-order cases and leaf removal complete the conductance-gap proof. -/

namespace ConductanceUpper

open Finset SimpleGraph
open scoped Sym2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem exists_triangle_of_order_seven_degree_two
    (hn : Fintype.card V = 7) (hm : G.edgeFinset.card = 16) (v : V)
    (hv : G.degree v = 2) :
    ∃ S : Finset V, S.card = 3 ∧ G.IsClique (S : Set V) ∧
      ∀ x ∈ S, x ≠ v ∧ ¬ G.Adj v x := by
  let U : Set V := {v}ᶜ
  let H := G.induce U
  have hU : Fintype.card U = 6 := by
    change Fintype.card ↑(({v} : Set V)ᶜ) = 6
    rw [Fintype.card_compl_set, hn]
    simp
  have hH : H.edgeFinset.card = 14 := by
    change (G.induce ({v} : Set V)ᶜ).edgeFinset.card = 14
    rw [G.card_edgeFinset_induce_compl_singleton, G.edgeFinset_deleteIncidenceSet_eq_sdiff,
      card_sdiff_of_subset (G.incidenceFinset_subset v), G.card_incidenceFinset_eq_degree, hm, hv]
  let missing := (⊤ : SimpleGraph U).edgeFinset \ H.edgeFinset
  have hmissing : missing.card = 1 := by
    dsimp only [missing]
    rw [card_sdiff_of_subset (edgeFinset_mono (show H ≤ ⊤ from le_top)),
      card_edgeFinset_top_eq_card_choose_two, hU, hH]
    decide
  have missing_mem {x y : U} (hne : x ≠ y) (hnadj : ¬ G.Adj x.val y.val) :
      s(x, y) ∈ missing := by
    apply mem_sdiff.mpr
    simp only [mem_edgeFinset, mem_edgeSet, top_adj]
    exact ⟨hne, hnadj⟩
  let T := ((G.neighborFinset v)ᶜ).erase v
  have hv_compl : v ∈ (G.neighborFinset v)ᶜ := by simp
  have hT : T.card = 4 := by
    rw [show T = ((G.neighborFinset v)ᶜ).erase v from rfl, card_erase_of_mem hv_compl,
      card_compl, G.card_neighborFinset_eq_degree, hn, hv]
  have nonneighbor {x : V} (hx : x ∈ T) : x ≠ v ∧ ¬ G.Adj v x := by
    simpa [T] using hx
  by_cases hclique : G.IsClique (T : Set V)
  · obtain ⟨S, hST, hS⟩ := exists_subset_card_eq (s := T) (n := 3) (by omega)
    exact ⟨S, hS, fun _ hx _ hy hne => hclique (hST hx) (hST hy) hne,
      fun _ hx => nonneighbor (hST hx)⟩
  · obtain ⟨a, b, hab, hnab⟩ := G.not_isClique_iff.mp hclique
    let a' : U := ⟨a.val, (nonneighbor a.property).1⟩
    let b' : U := ⟨b.val, (nonneighbor b.property).1⟩
    have hab' : a' ≠ b' := fun he => hab (Subtype.ext (congrArg (fun x : U => x.val) he))
    have hab_mem := missing_mem hab' hnab
    have hS : (T.erase a.val).card = 3 := by
      rw [card_erase_of_mem a.property, hT]
    refine ⟨T.erase a.val, hS, ?_, fun _ hx => nonneighbor (mem_erase.mp hx).2⟩
    intro x hx y hy hxy
    obtain ⟨hxa, hxT⟩ := mem_erase.mp hx
    obtain ⟨hya, hyT⟩ := mem_erase.mp hy
    by_contra hnxy
    let x' : U := ⟨x, (nonneighbor hxT).1⟩
    let y' : U := ⟨y, (nonneighbor hyT).1⟩
    have hxy' : x' ≠ y' := fun he => hxy (congrArg Subtype.val he)
    have he := card_le_one.mp hmissing.le _ (missing_mem hxy' hnxy) _ hab_mem
    rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨_, h⟩
    · exact hxa (congrArg Subtype.val h)
    · exact hya (congrArg Subtype.val h)

private theorem triangle_goodCut_of_order_seven
    (hn : Fintype.card V = 7) (hm : G.edgeFinset.card = 16) {v : V} {S : Finset V}
    (hS : S.card = 3) (hclique : G.IsClique (S : Set V))
    (havoid : ∀ x ∈ S, x ≠ v ∧ ¬ G.Adj v x) : GoodCut G S := by
  have hvol : volume G S ≤ 15 := by
    calc
      volume G S ≤ ∑ _x ∈ S, 5 := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hxv, hnvx⟩ := havoid x hx
        have hsub : G.neighborFinset x ⊆ (univ.erase x).erase v := by
          intro y hy
          have hxy := (G.mem_neighborFinset x y).mp hy
          exact mem_erase.mpr ⟨fun hyv => hnvx (hyv ▸ hxy.symm), by simp [hxy.ne.symm]⟩
        have hcard := card_le_card hsub
        rwa [G.card_neighborFinset_eq_degree,
          card_erase_of_mem (by simp [hxv.symm]), card_erase_of_mem (mem_univ x),
          card_univ, hn] at hcard
      _ = 15 := by simp [hS]
  have hint : internal G S = 3 := by
    unfold internal
    have he := congrArg (fun K : SimpleGraph ↑(S : Set V) => Nat.card K.edgeSet)
      (induce_eq_top.mpr hclique)
    simp only [Nat.card_eq_fintype_card, card_edgeSet] at he
    have hcard : Fintype.card ↑(S : Set V) = S.card :=
      (Fintype.card_congr (Equiv.refl (↑(S : Set V)))).trans (Fintype.card_coe S)
    rw [he, card_edgeFinset_top_eq_card_choose_two, hcard, hS]
    decide
  apply (goodCut_iff_of_volume_le G (by omega)).mpr
  refine ⟨card_pos.mp (by omega), ⟨v, mem_compl.mpr ?_⟩, by omega⟩
  exact fun hv => (havoid v hv).1 rfl

/-- The seven-vertex, sixteen-edge case with minimum degree two has a good cut. -/
private theorem goodCut_of_order_seven_of_minDegree_two
    (hn : Fintype.card V = 7) (hm : G.edgeFinset.card = 16) (hd : G.minDegree = 2) :
    ∃ S : Finset V, GoodCut G S := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  obtain ⟨S, hS, hclique, havoid⟩ :=
    exists_triangle_of_order_seven_degree_two G hn hm v (hv.symm.trans hd)
  exact ⟨S, triangle_goodCut_of_order_seven G hn hm hS hclique havoid⟩

end ConductanceUpper

namespace ConductanceUpper

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem goodCut_pair {x y : V} (hxy : G.Adj x y)
    (hcard : 2 < Fintype.card V)
    (hhalf : G.degree x + G.degree y ≤ G.edgeFinset.card)
    (hseven : G.degree x + G.degree y ≤ 7) :
    GoodCut G ({x, y} : Finset V) := by
  have hne := hxy.ne
  have hvol : volume G ({x, y} : Finset V) = G.degree x + G.degree y := by
    simp [volume, hne]
  have hx : (G.neighborFinset x).filter (· ∈ ({x, y} : Finset V)) = {y} := by
    ext z
    simp only [mem_filter, mem_neighborFinset, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hz, rfl | rfl⟩
      · exact (G.loopless.irrefl _ hz).elim
      · rfl
    · rintro rfl
      exact ⟨hxy, Or.inr rfl⟩
  have hy : (G.neighborFinset y).filter (· ∈ ({x, y} : Finset V)) = {x} := by
    ext z
    simp only [mem_filter, mem_neighborFinset, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hz, rfl | rfl⟩
      · rfl
      · exact (G.loopless.irrefl _ hz).elim
    · rintro rfl
      exact ⟨hxy.symm, Or.inl rfl⟩
  have hint := internal_twice G ({x, y} : Finset V)
  rw [Finset.sum_pair hne, hx, hy] at hint
  simp only [card_singleton] at hint
  refine (goodCut_iff_of_volume_le G (hvol.trans_le hhalf)).2 ⟨⟨x, by simp⟩, ?_, ?_⟩
  · rw [← Finset.card_pos, Finset.card_compl]
    simp [hne]
    omega
  · omega

omit [DecidableEq V] in
private theorem eq_top_of_card_three_of_min_degree_two
    (hn : Fintype.card V = 3) (hdeg : ∀ x, 2 ≤ G.degree x) :
    G = ⊤ := by
  apply (eq_top_iff_forall_isUniversal).2
  intro x
  apply (G.degree_eq_card_sub_one x).1
  have hlt := G.degree_lt_card_verts x
  have hmin := hdeg x
  omega

private theorem false_of_card_four_of_no_goodCut
    (hn : Fintype.card V = 4) (h : ¬ ∃ S, GoodCut G S)
    (hdeg : ∀ x, 2 ≤ G.degree x) :
    False := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hmin := G.le_minDegree_of_forall_le_degree 2 hdeg
  have hdensity := twice_edges_ge_half_volume_density G h hdeg
  have hm : 6 ≤ G.edgeFinset.card := by omega
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨y, hxy⟩ := (G.degree_pos_iff_exists_adj x).1 (by have := hdeg x; omega)
  have hx := G.degree_lt_card_verts x
  have hy := G.degree_lt_card_verts y
  exact h ⟨{x, y}, goodCut_pair G hxy (by omega) (by omega) (by omega)⟩

private theorem eq_top_of_card_five_of_no_goodCut
    (hn : Fintype.card V = 5) (h : ¬ ∃ S, GoodCut G S)
    (hdeg : ∀ x, 2 ≤ G.degree x) :
    G = ⊤ := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hmin := G.le_minDegree_of_forall_le_degree 2 hdeg
  have hdensity := twice_edges_ge_half_volume_density G h hdeg
  have hm : 9 ≤ G.edgeFinset.card := by omega
  apply eq_top_iff_forall_ne_adj.2
  intro x y hxy
  by_contra hmissing
  have hx : G.degree x < Fintype.card V - 1 :=
    (G.degree_lt_card_sub_one x).2 fun hu => hmissing (hu hxy)
  obtain ⟨z, hxz⟩ := (G.degree_pos_iff_exists_adj x).1 (by have := hdeg x; omega)
  have hz := G.degree_lt_card_verts z
  exact h ⟨{x, z}, goodCut_pair G hxz (by omega) (by omega) (by omega)⟩

end ConductanceUpper

namespace ConductanceUpper

open Finset SimpleGraph
open scoped BigOperators

set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def IsStar : Prop := ∃ c, ∀ x y, G.Adj x y ↔ (x = c ∧ y ≠ c) ∨ (y = c ∧ x ≠ c)

private def UpperGapTheorem : Prop :=
  (∀ v, 0 < G.degree v) → 2 ≤ Fintype.card V →
    (∃ S, GoodCut G S) ∨ IsStar G ∨
    (G = ⊤ ∧ (Fintype.card V = 3 ∨ Fintype.card V = 5))

private abbrev Without (a : V) := ↥(({a} : Set V)ᶜ)

private theorem degree_induce_without_leaf {a b : V} (hab : G.Adj a b)
    (hunique : ∀ v, G.Adj a v → v = b) (x : Without a) :
    G.degree x.val = (G.induce ({a}ᶜ : Set V)).degree x + if x.val = b then 1 else 0 := by
  classical
  by_cases hxb : x.val = b
  · have ha : a ∈ G.neighborFinset x.val := by
      rw [hxb]
      exact (G.mem_neighborFinset _ _).2 hab.symm
    have hfilter : G.neighborFinset x.val ∩ (({a} : Set V)ᶜ).toFinset =
        (G.neighborFinset x.val).erase a := by
      ext v
      simp [and_comm]
    have h := congrArg Finset.card
      (SimpleGraph.map_neighborFinset_induce (G := G) (s := ({a}ᶜ : Set V)) x)
    rw [card_map, card_neighborFinset_eq_degree, hfilter, card_erase_of_mem ha,
      card_neighborFinset_eq_degree] at h
    have hpos := (G.degree_pos_iff_exists_adj x.val).2 ⟨a, (G.mem_neighborFinset _ _).1 ha⟩
    rw [ite_eq_left hxb]
    omega
  · have hsub : G.neighborSet x.val ⊆ ({a}ᶜ : Set V) := by
      intro y hy
      change y ≠ a
      intro hy_eq
      subst y
      exact hxb (hunique _ (show G.Adj x.val a from hy).symm)
    have h := SimpleGraph.degree_induce_of_neighborSet_subset (G := G) (v := x) hsub
    simpa only [ite_eq_right hxb, Nat.add_zero] using h.symm

/-- A cut in the induced graph after deleting a leaf lifts to a cut in the original graph. -/
private theorem goodCut_lift_of_degree_eq_one {a : V} (ha : G.degree a = 1)
    (hcut : ∃ S, GoodCut (G.induce ({a}ᶜ : Set V)) S) : ∃ T, GoodCut G T := by
  classical
  obtain ⟨b, hab, hunique⟩ := degree_eq_one_iff_existsUnique_adj.mp ha
  let H := G.induce ({a}ᶜ : Set V)
  let b' : Without a := ⟨b, hab.ne.symm⟩
  let e : Without a ↪ V := Function.Embedding.subtype (· ∈ ({a}ᶜ : Set V))
  obtain ⟨S, hs, hsc, hcut, hb⟩ :
      ∃ S : Finset (Without a), S.Nonempty ∧ Sᶜ.Nonempty ∧
        7 * crossing H S ≤ 5 * min (volume H S) (volume H Sᶜ) ∧ b' ∉ S := by
    obtain ⟨S, hs, hsc, hcut⟩ := hcut
    by_cases hb : b' ∈ S
    · refine ⟨Sᶜ, hsc, by simpa only [compl_compl] using hs, ?_,
        fun h => mem_compl.mp h hb⟩
      rw [crossing_compl, compl_compl, min_comm]
      exact hcut
    · exact ⟨S, hs, hsc, hcut, hb⟩
  let T := S.map e
  have hmem (x : Without a) : x.val ∈ T ↔ x ∈ S := mem_map' e
  have hleaf (A : Finset (Without a)) : a ∉ A.map e := by
    intro h
    obtain ⟨x, _, hxa⟩ := mem_map.mp h
    exact x.property hxa
  have hbT : b ∉ T := fun h => hb ((hmem b').1 h)
  have hcompl : Tᶜ = insert a (Sᶜ.map e) := by
    ext v
    by_cases hva : v = a
    · subst v
      exact iff_of_true (mem_compl.mpr (hleaf S)) (mem_insert_self _ _)
    · let x : Without a := ⟨v, hva⟩
      change x.val ∈ Tᶜ ↔ x.val ∈ insert a (Sᶜ.map e)
      rw [mem_compl, hmem, mem_insert, or_iff_right hva]
      exact mem_compl.symm.trans (mem_map' e).symm
  have hcross : crossing H S = crossing G T := by
    unfold crossing
    apply card_bij (fun p _ => (p.1.val, p.2.val))
    · rintro ⟨x, y⟩ hp
      simp only [mem_filter, mem_product, mem_compl] at hp ⊢
      exact ⟨⟨(hmem x).2 hp.1.1, fun hy => hp.1.2 ((hmem y).1 hy)⟩, hp.2⟩
    · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    · rintro ⟨x, y⟩ hp
      simp only [mem_filter, mem_product, mem_compl] at hp
      have hxa : x ≠ a := fun h => hleaf S (show a ∈ T from h ▸ hp.1.1)
      have hya : y ≠ a := by
        intro h
        subst y
        exact hbT ((hunique x hp.2.symm) ▸ hp.1.1)
      let x' : Without a := ⟨x, hxa⟩
      let y' : Without a := ⟨y, hya⟩
      refine ⟨(x', y'), ?_, rfl⟩
      simp only [mem_filter, mem_product, mem_compl]
      exact ⟨⟨(hmem x').1 hp.1.1, fun hy => hp.1.2 ((hmem y').2 hy)⟩, hp.2⟩
  have hmap (A : Finset (Without a)) :
      volume G (A.map e) = volume H A + if b' ∈ A then 1 else 0 := by
    rw [volume, sum_map]
    calc
      (∑ x ∈ A, G.degree (e x)) =
          ∑ x ∈ A, (H.degree x + if x = b' then 1 else 0) := by
        apply sum_congr rfl
        intro x _
        change G.degree x.val = H.degree x + (if x = b' then 1 else 0)
        rw [degree_induce_without_leaf G hab hunique x]
        by_cases h : x = b'
        · subst x
          simp only [H, b']
        · have hval : x.val ≠ b := fun hval => h (Subtype.ext hval)
          simp only [ite_eq_right h, ite_eq_right hval, H]
      _ = _ := by simp only [sum_add_distrib, Finset.sum_ite_eq', volume]
  have hvol : volume G T = volume H S := by
    simpa only [ite_eq_right hb, Nat.add_zero] using hmap S
  have hvolc : volume G Tᶜ = volume H Sᶜ + 2 := by
    rw [hcompl, volume, sum_insert (hleaf Sᶜ), ha]
    change 1 + volume G (Sᶜ.map e) = volume H Sᶜ + 2
    rw [hmap, ite_eq_left (mem_compl.mpr hb)]
    omega
  obtain ⟨x, hx⟩ := hs
  obtain ⟨y, hy⟩ := hsc
  refine ⟨T, ⟨x.val, (hmem x).2 hx⟩, ⟨y.val, ?_⟩, ?_⟩
  · exact mem_compl.mpr fun hyT => (mem_compl.mp hy) ((hmem y).1 hyT)
  · rw [← hcross, hvol, hvolc]
    apply hcut.trans
    apply Nat.mul_le_mul_left
    exact le_min (min_le_left _ _) ((min_le_right _ _).trans (by omega))

private theorem star_of_universal_of_no_other_edges {c : V} (hc : G.IsUniversal c)
    (hedge : ∀ ⦃x y⦄, G.Adj x y → x = c ∨ y = c) : IsStar G := by
  refine ⟨c, fun x y => ⟨fun h => ?_, ?_⟩⟩
  · rcases hedge h with rfl | rfl
    · exact Or.inl ⟨rfl, h.ne.symm⟩
    · exact Or.inr ⟨rfl, h.ne⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact hc h.symm
    · exact (hc h.symm).symm

private theorem star_of_card_two (hdeg : ∀ x, 0 < G.degree x) (hcard : Fintype.card V = 2) :
    IsStar G := by
  have hpos : 0 < Fintype.card V := by omega
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp hpos
  have hc : G.IsUniversal c := (G.degree_eq_card_sub_one c).1 (by
    have := G.degree_lt_card_verts c
    have := hdeg c
    omega)
  have hrest : (({c} : Finset V)ᶜ).card ≤ 1 := by
    simp [Finset.card_compl, hcard]
  apply star_of_universal_of_no_other_edges G hc
  intro x y hxy
  by_cases hx : x = c
  · exact Or.inl hx
  · right
    by_contra hy
    exact hxy.ne (Finset.card_le_one_iff.mp hrest
      (mem_compl.mpr (notMem_singleton.mpr hx))
      (mem_compl.mpr (notMem_singleton.mpr hy)))

private theorem star_of_induced_star_at_neighbor {a b : V}
    (hab : G.Adj a b) (hunique : ∀ v, G.Adj a v → v = b) (c : Without a)
    (hcenter : ∀ x y : Without a, (G.induce ({a}ᶜ : Set V)).Adj x y ↔
      (x = c ∧ y ≠ c) ∨ (y = c ∧ x ≠ c)) (hbc : b = c.val) : IsStar G := by
  apply star_of_universal_of_no_other_edges G (c := c.val)
  · intro x hcx
    by_cases hxa : x = a
    · subst x
      exact hbc ▸ hab.symm
    · let x' : Without a := ⟨x, hxa⟩
      exact (hcenter c x').2 (Or.inl ⟨rfl, fun h => hcx (congrArg Subtype.val h).symm⟩)
  · intro x y hxy
    by_cases hxa : x = a
    · subst x
      exact Or.inr ((hunique y hxy).trans hbc)
    by_cases hya : y = a
    · subst y
      exact Or.inl ((hunique x hxy.symm).trans hbc)
    let x' : Without a := ⟨x, hxa⟩
    let y' : Without a := ⟨y, hya⟩
    rcases (hcenter x' y').1 hxy with ⟨hx, _⟩ | ⟨hy, _⟩
    · exact Or.inl (congrArg Subtype.val hx)
    · exact Or.inr (congrArg Subtype.val hy)

private theorem volume_leaf_pair {a b : V} (ha : G.degree a = 1) (hab : G.Adj a b) :
    volume G {a, b} = G.degree b + 1 := by
  rw [volume, sum_insert (by simpa using hab.ne), sum_singleton, ha, Nat.add_comm]

private theorem crossing_leaf_pair {a b : V} (ha : G.degree a = 1) (hab : G.Adj a b) :
    crossing G {a, b} = G.degree b - 1 := by
  have hfilter (x y : V) (hxy : G.Adj x y) :
      (G.neighborFinset x).filter (· ∈ ({x, y} : Finset V)) = {y} := by
    ext v
    simp only [mem_filter, mem_neighborFinset, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h, rfl | hv⟩
      · exact (h.ne rfl).elim
      · exact hv
    · rintro rfl
      exact ⟨hxy, Or.inr rfl⟩
  have hi := internal_twice G ({a, b} : Finset V)
  rw [sum_insert (by simpa using hab.ne), sum_singleton, hfilter a b hab] at hi
  have hf : (G.neighborFinset b).filter (· ∈ ({a, b} : Finset V)) = {a} := by
    simpa only [pair_comm a b] using hfilter b a hab.symm
  rw [hf, card_singleton, card_singleton] at hi
  have hv := volume_eq_twice_internal_add_crossing G ({a, b} : Finset V)
  rw [volume_leaf_pair G ha hab, hi] at hv
  omega

private theorem star_or_goodCut_of_neighbor_degree_two {a b : V}
    (ha : G.degree a = 1) (hab : G.Adj a b) (hunique : ∀ v, G.Adj a v → v = b)
    (hb : G.degree b = 2) (hdeg : ∀ x, 0 < G.degree x) (hcard : 3 ≤ Fintype.card V) :
    IsStar G ∨ ∃ T, GoodCut G T := by
  let T : Finset V := {a, b}
  have hT : T.card = 2 := by simp [T, hab.ne]
  have hTc : Tᶜ.card = Fintype.card V - 2 := by rw [Finset.card_compl, hT]
  by_cases hsmall : Fintype.card V = 3
  · left
    have hbUniversal : G.IsUniversal b := (G.degree_eq_card_sub_one b).1 (by omega)
    apply star_of_universal_of_no_other_edges G hbUniversal
    intro x y hxy
    by_cases hxa : x = a
    · subst x
      exact Or.inr (hunique y hxy)
    by_cases hya : y = a
    · subst y
      exact Or.inl (hunique x hxy.symm)
    by_cases hxb : x = b
    · exact Or.inl hxb
    · right
      by_contra hyb
      have hrest : Tᶜ.card ≤ 1 := by omega
      exact hxy.ne (Finset.card_le_one_iff.mp hrest
        (by simp [T, hxa, hxb] : x ∈ Tᶜ) (by simp [T, hya, hyb] : y ∈ Tᶜ))
  · right
    have hvolc : 2 ≤ volume G Tᶜ := by
      calc
        2 ≤ Tᶜ.card := by omega
        _ = ∑ _x ∈ Tᶜ, (1 : ℕ) := by simp
        _ ≤ volume G Tᶜ := sum_le_sum fun x _ => hdeg x
    refine ⟨T, ⟨a, by simp [T]⟩, card_pos.mp (by omega), ?_⟩
    have hvol : volume G T = 3 := by rw [show T = {a, b} from rfl, volume_leaf_pair G ha hab, hb]
    have hcross : crossing G T = 1 := by
      rw [show T = {a, b} from rfl, crossing_leaf_pair G ha hab, hb]
    have hmin : 2 ≤ min (volume G T) (volume G Tᶜ) := le_min (by omega) hvolc
    rw [hcross]
    omega

private theorem goodCut_of_universal_on {T : Finset V} {b : V} (hb : b ∈ T)
    (hadj : ∀ v ∈ T, b ≠ v → G.Adj b v) (hproper : T.card < Fintype.card V)
    (hvol : volume G T ≤ G.edgeFinset.card) (hbound : volume G T ≤ 7 * (T.card - 1)) :
    GoodCut G T := by
  have hc : (G.induce (T : Set V)).Connected := by
    apply Connected.of_isUniversal (v := (⟨b, hb⟩ : ↥(T : Set V)))
    intro v hv
    exact hadj v.val v.property (fun h => hv (Subtype.ext h))
  have hinternal := internal_add_one_ge_card G hc
  have hcomp : Tᶜ.Nonempty := card_pos.mp (by rw [Finset.card_compl]; omega)
  exact (goodCut_iff_of_volume_le G hvol).2 ⟨⟨b, hb⟩, hcomp, by omega⟩

private theorem goodCut_of_induced_clique {a b : V} (ha : G.degree a = 1)
    (hab : G.Adj a b) (hunique : ∀ v, G.Adj a v → v = b)
    (htop : G.induce ({a}ᶜ : Set V) = ⊤)
    (hsize : Fintype.card (Without a) = 3 ∨ Fintype.card (Without a) = 5) :
    ∃ T, GoodCut G T := by
  classical
  let H := G.induce ({a}ᶜ : Set V)
  let b' : Without a := ⟨b, hab.ne.symm⟩
  have hcard : Fintype.card (Without a) = Fintype.card V - 1 := by
    rw [Fintype.card_compl_set, Set.card_singleton]
  have hcomplete : ∀ x : Without a, H.IsUniversal x :=
    eq_top_iff_forall_isUniversal.mp htop
  have hdegree (x : Without a) :
      G.degree x.val = Fintype.card (Without a) - 1 + if x.val = b then 1 else 0 := by
    rw [degree_induce_without_leaf G hab hunique x]
    rw [(H.degree_eq_card_sub_one x).2 (hcomplete x)]
  have hdegree_b : G.degree b = Fintype.card (Without a) - 1 + 1 := by
    simpa [b'] using hdegree b'
  have hedges : H.edgeFinset.card = (Fintype.card (Without a)).choose 2 := by
    have he := congrArg (fun K : SimpleGraph (Without a) => Nat.card K.edgeSet) htop
    simpa only [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
      card_edgeFinset_top_eq_card_choose_two] using he
  have hdelete : H.edgeFinset.card = G.edgeFinset.card - 1 := by
    exact (G.card_edgeFinset_induce_compl_singleton a).trans
      ((G.card_edgeFinset_deleteIncidenceSet a).trans (congrArg (G.edgeFinset.card - ·) ha))
  rcases hsize with hthree | hfive
  · have he : G.edgeFinset.card = 4 := by
      rw [hthree, show (3 : ℕ).choose 2 = 3 by decide] at hedges
      omega
    have hv : volume G {a, b} = 4 := by
      rw [volume_leaf_pair G ha hab, hdegree_b, hthree]
    have hc : ({a, b} : Finset V).card = 2 := by simp [hab.ne]
    refine ⟨{a, b}, goodCut_of_universal_on G (b := b) (by simp) ?_
      (by omega) (by omega) (by omega)⟩
    intro v hvT hbv
    rcases mem_insert.mp hvT with rfl | hvT
    · exact hab.symm
    · exact (hbv (mem_singleton.mp hvT).symm).elim
  · have : Nontrivial (Without a) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hw⟩ := exists_ne b'
    have hwa : w.val ≠ a := w.property
    have hwb : w.val ≠ b := fun he => hw (Subtype.ext he)
    have he : G.edgeFinset.card = 11 := by
      rw [hfive, show (5 : ℕ).choose 2 = 10 by decide] at hedges
      omega
    have hbw : G.Adj b w.val := hcomplete b' hw.symm
    have hwdeg : G.degree w.val = 4 := by rw [hdegree, hfive, ite_eq_right hwb]
    let T : Finset V := {a, b, w.val}
    have haT : a ∉ ({b, w.val} : Finset V) := by simp [hab.ne, hwa.symm]
    have hbT : b ∉ ({w.val} : Finset V) := by simpa using hwb.symm
    have hc : T.card = 3 := by
      change (insert a (insert b ({w.val} : Finset V))).card = 3
      rw [card_insert_of_notMem haT, card_insert_of_notMem hbT, card_singleton]
    have hv : volume G T = 10 := by
      change (∑ x ∈ insert a (insert b {w.val}), G.degree x) = 10
      rw [sum_insert haT, sum_insert hbT, sum_singleton, ha, hdegree_b, hfive, hwdeg]
      decide
    refine ⟨T, goodCut_of_universal_on G (b := b) (by simp [T]) ?_
      (by omega) (by omega) (by omega)⟩
    intro v hvT hbv
    rcases mem_insert.mp hvT with rfl | hvT
    · exact hab.symm
    rcases mem_insert.mp hvT with rfl | hvT
    · exact (hbv rfl).elim
    · rw [mem_singleton.mp hvT]
      exact hbw

/-- The minimum-degree-two classification supplies the remaining case of the upper gap. -/
private theorem upperGap_of_minDegreeTwo
    (hcore : ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], 2 ≤ Fintype.card W → (∀ x, 2 ≤ H.degree x) →
      (¬ ∃ S, GoodCut H S) → H = ⊤ ∧ (Fintype.card W = 3 ∨ Fintype.card W = 5)) :
    UpperGapTheorem G := by
  suffices aux : ∀ n (W : Type u) [Fintype W] [DecidableEq W] (K : SimpleGraph W)
      [DecidableRel K.Adj], Fintype.card W = n → UpperGapTheorem K from
    aux (Fintype.card V) V G rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ _ K _ hcard
    unfold UpperGapTheorem
    intro hdeg htwo
    classical
    by_cases hcut : ∃ S, GoodCut K S
    · exact Or.inl hcut
    by_cases hsmall : Fintype.card W = 2
    · exact Or.inr (Or.inl (star_of_card_two K hdeg hsmall))
    by_cases hleaf : ∃ a, K.degree a = 1
    · obtain ⟨a, ha⟩ := hleaf
      obtain ⟨b, hab, hunique⟩ := degree_eq_one_iff_existsUnique_adj.mp ha
      let H := K.induce ({a}ᶜ : Set W)
      let b' : Without a := ⟨b, hab.ne.symm⟩
      have hcardH : Fintype.card (Without a) = Fintype.card W - 1 := by
        rw [Fintype.card_compl_set, Set.card_singleton]
      have htwoH : 2 ≤ Fintype.card (Without a) := by omega
      have hlt : Fintype.card (Without a) < n := by omega
      have : Nonempty W := ⟨a⟩
      have : Nontrivial (Without a) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hconnH : H.Connected :=
        (connected_of_no_goodCut K hcut).induce_compl_singleton_of_degree_eq_one ha
      have hdegH (x : Without a) : 0 < H.degree x :=
        hconnH.preconnected.degree_pos_of_nontrivial x
      rcases ih (Fintype.card (Without a)) hlt (Without a) H rfl hdegH htwoH with
        hcutH | hstarH | ⟨htop, hsize⟩
      · exact (hcut (goodCut_lift_of_degree_eq_one K ha hcutH)).elim
      · obtain ⟨c, hc⟩ := hstarH
        by_cases hbc : b = c.val
        · exact Or.inr (Or.inl (star_of_induced_star_at_neighbor K hab hunique c hc hbc))
        · have hb'c : b' ≠ c := fun h => hbc (congrArg Subtype.val h)
          have hdegreeH : H.degree b' = 1 := by
            apply degree_eq_one_iff_existsUnique_adj.mpr
            refine ⟨c, (hc b' c).2 (Or.inr ⟨rfl, hb'c⟩), ?_⟩
            intro x hx
            exact ((hc b' x).1 hx).elim (fun h => (hb'c h.1).elim) And.left
          have hdegreeK : K.degree b = 2 := by
            have h := degree_induce_without_leaf K hab hunique b'
            change K.degree b = H.degree b' + (if b = b then 1 else 0) at h
            simpa [hdegreeH] using h
          rcases star_or_goodCut_of_neighbor_degree_two K ha hab hunique hdegreeK hdeg
            (by omega) with hstar | hcutK
          · exact Or.inr (Or.inl hstar)
          · exact (hcut hcutK).elim
      · exact (hcut (goodCut_of_induced_clique K ha hab hunique htop hsize)).elim
    · exact Or.inr (Or.inr (hcore K htwo (fun x => by
        have hx := hdeg x
        have hne : K.degree x ≠ 1 := fun h => hleaf ⟨x, h⟩
        omega) hcut))

end ConductanceUpper

namespace ConductanceUpper

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

local notation "n" => Fintype.card V
local notation "m" => G.edgeFinset.card

/-- With minimum degree at least two, the only graphs without a good cut are
the complete graphs on three or five vertices. -/
private theorem classify_of_minDegreeTwo
    (hn : 2 ≤ n) (hdeg : ∀ v, 2 ≤ G.degree v) (hcut : ¬ ∃ S, GoodCut G S) :
    G = ⊤ ∧ (n = 3 ∨ n = 5) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn₃ : 3 ≤ n := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have hlower := hdeg v
    have hupper := G.degree_lt_card_verts v
    omega
  by_cases hthree : n = 3
  · exact ⟨eq_top_of_card_three_of_min_degree_two G hthree hdeg, Or.inl hthree⟩
  by_cases hfour : n = 4
  · exact (false_of_card_four_of_no_goodCut G hfour hcut hdeg).elim
  by_cases hfive : n = 5
  · exact ⟨eq_top_of_card_five_of_no_goodCut G hfive hcut hdeg, Or.inr hfive⟩
  have horder : (6 ≤ n ∧ n % 2 = 0) ∨ (9 ≤ n ∧ n % 2 = 1) ∨
      (n = 7 ∧ 17 ≤ m) := by
    by_cases hseven : n = 7
    · have hmin := G.le_minDegree_of_forall_le_degree 2 hdeg
      have hdensity := twice_edges_ge_half_volume_density G hcut hdeg
      have hm₁₆ : 16 ≤ m := by omega
      by_cases hm : m = 16
      · have hmin₂ : G.minDegree = 2 := by omega
        exact (hcut (goodCut_of_order_seven_of_minDegree_two G hseven hm hmin₂)).elim
      · exact Or.inr (Or.inr ⟨hseven, by omega⟩)
    · omega
  exact (hcut (exists_goodCut_of_sorted_pairing G hn hcut hdeg horder)).elim

private theorem upperGap : UpperGapTheorem G :=
  upperGap_of_minDegreeTwo G (fun H => classify_of_minDegreeTwo H)

end ConductanceUpper

namespace ConductanceUpper

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of crossing edges divided by the smaller of the two degree sums. -/
def rationalConductance (S : Finset V) : Rat :=
  (crossing G S : Rat) / (min (volume G S) (volume G Sᶜ) : Rat)

/-- Both sides of the vertex split are nonempty. -/
def NontrivialSplit (S : Finset V) : Prop := S.Nonempty ∧ Sᶜ.Nonempty

private theorem rationalConductance_le_iff_goodCut
    (hdeg : ∀ v, 0 < G.degree v) {S : Finset V}
    (hS : NontrivialSplit S) :
    rationalConductance G S ≤ 5 / 7 ↔ GoodCut G S := by
  have volume_pos {T : Finset V} (hT : T.Nonempty) : 0 < volume G T := by
    obtain ⟨v, hv⟩ := hT
    exact Finset.sum_pos' (fun x _ => Nat.zero_le (G.degree x)) ⟨v, hv, hdeg v⟩
  have hmin : 0 < min (volume G S) (volume G Sᶜ) :=
    lt_min (volume_pos hS.1) (volume_pos hS.2)
  have hden : 0 < (min (volume G S) (volume G Sᶜ) : Rat) := by
    exact_mod_cast hmin
  unfold rationalConductance GoodCut
  rw [div_le_iff₀ hden, div_mul_eq_mul_div, le_div_iff₀ (by decide : (0 : Rat) < 7),
    mul_comm (crossing G S : Rat) 7]
  constructor
  · intro h
    exact ⟨hS.1, hS.2, by exact_mod_cast h⟩
  · rintro ⟨_, _, h⟩
    exact_mod_cast h

end ConductanceUpper

namespace ConductanceUpper

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
private theorem star_volume_of_center_notMem {c : V}
    (hAdj : ∀ x y, G.Adj x y ↔ (x = c ∧ y ≠ c) ∨ (y = c ∧ x ≠ c))
    {S : Finset V} (hc : c ∉ S) : volume G S = S.card := by
  have hDegree (x : V) (hx : x ∈ S) : G.degree x = 1 := by
    have hxc : x ≠ c := fun h => hc (h ▸ hx)
    have hNeighbors : G.neighborFinset x = {c} := by
      ext y
      simp [hAdj, hxc]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hNeighbors, card_singleton]
  unfold volume
  rw [Finset.sum_const_nat hDegree, Nat.mul_one]

private theorem star_crossing_of_center_notMem {c : V}
    (hAdj : ∀ x y, G.Adj x y ↔ (x = c ∧ y ≠ c) ∨ (y = c ∧ x ≠ c))
    {S : Finset V} (hc : c ∉ S) : crossing G S = S.card := by
  have hProduct :
      ((S ×ˢ Sᶜ).filter fun p : V × V => G.Adj p.1 p.2) = S ×ˢ {c} := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_compl, mem_singleton, hAdj]
    constructor
    · rintro ⟨⟨hx, _⟩, h | h⟩
      · exact (hc (h.1 ▸ hx)).elim
      · exact ⟨hx, h.1⟩
    · rintro ⟨hx, rfl⟩
      exact ⟨⟨hx, hc⟩, Or.inr ⟨rfl, fun h => hc (h ▸ hx)⟩⟩
  rw [crossing, hProduct, card_product, card_singleton, Nat.mul_one]

private theorem star_crossing_eq_min_volume (hStar : IsStar G) (S : Finset V) :
    crossing G S = min (volume G S) (volume G Sᶜ) := by
  obtain ⟨c, hAdj⟩ := hStar
  have hLe (T : Finset V) : crossing G T ≤ volume G T := by
    rw [volume_eq_twice_internal_add_crossing]
    omega
  by_cases hc : c ∈ S
  · have hc' : c ∉ Sᶜ := by simpa using hc
    have hEq : crossing G S = volume G Sᶜ := by
      rw [← crossing_compl G S, star_crossing_of_center_notMem G hAdj hc',
        star_volume_of_center_notMem G hAdj hc']
    rw [← hEq, min_eq_right (hLe S)]
  · have hEq : crossing G S = volume G S := by
      rw [star_crossing_of_center_notMem G hAdj hc, star_volume_of_center_notMem G hAdj hc]
    rw [← hEq, min_eq_left]
    simpa only [crossing_compl] using hLe Sᶜ

private theorem rationalConductance_star (hStar : IsStar G) {S : Finset V}
    (hS : NontrivialSplit S) : rationalConductance G S = 1 := by
  have hPos : 0 < crossing G S := by
    obtain ⟨c, hAdj⟩ := hStar
    by_cases hc : c ∈ S
    · have hc' : c ∉ Sᶜ := by simpa using hc
      rw [← crossing_compl G S, star_crossing_of_center_notMem G hAdj hc']
      exact card_pos.mpr hS.2
    · rw [star_crossing_of_center_notMem G hAdj hc]
      exact card_pos.mpr hS.1
  have hRat : (0 : Rat) < crossing G S := by exact_mod_cast hPos
  unfold rationalConductance
  rw [← Nat.cast_min, ← star_crossing_eq_min_volume G hStar S, div_self (ne_of_gt hRat)]

private theorem crossing_top (S : Finset V) :
    crossing (⊤ : SimpleGraph V) S = S.card * Sᶜ.card := by
  unfold crossing
  rw [filter_true_of_mem, card_product]
  rintro ⟨x, y⟩ hp
  obtain ⟨hx, hy⟩ := mem_product.mp hp
  simpa using (fun h : x = y => (mem_compl.mp hy) (h ▸ hx))

private theorem volume_top (S : Finset V) :
    volume (⊤ : SimpleGraph V) S = S.card * (Fintype.card V - 1) := by
  unfold volume
  apply Finset.sum_const_nat
  intro x _
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_top,
    card_compl, card_singleton]

private theorem rationalConductance_top (S : Finset V) :
    rationalConductance (⊤ : SimpleGraph V) S =
      ((S.card * Sᶜ.card : ℕ) : Rat) /
        ((min (S.card * (Fintype.card V - 1)) (Sᶜ.card * (Fintype.card V - 1)) : ℕ) : Rat) := by
  rw [rationalConductance, crossing_top, volume_top, volume_top, Nat.cast_min]

private theorem rationalConductance_K3 (hCard : Fintype.card V = 3) {S : Finset V}
    (hS : NontrivialSplit S) : rationalConductance (⊤ : SimpleGraph V) S = 1 := by
  have hLeft := card_pos.mpr hS.1
  have hRight := card_pos.mpr hS.2
  have hCompl := card_compl S
  have hSizes : (S.card = 1 ∧ Sᶜ.card = 2) ∨ (S.card = 2 ∧ Sᶜ.card = 1) := by omega
  rcases hSizes with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
    rw [rationalConductance_top, hCard, hA, hB] <;> norm_num

private theorem rationalConductance_K5 (hCard : Fintype.card V = 5) {S : Finset V}
    (hS : NontrivialSplit S) :
    rationalConductance (⊤ : SimpleGraph V) S =
      if min S.card Sᶜ.card = 1 then 1 else 3 / 4 := by
  have hLeft := card_pos.mpr hS.1
  have hRight := card_pos.mpr hS.2
  have hCompl := card_compl S
  have hSizes : (S.card = 1 ∧ Sᶜ.card = 4) ∨ (S.card = 2 ∧ Sᶜ.card = 3) ∨
      (S.card = 3 ∧ Sᶜ.card = 2) ∨ (S.card = 4 ∧ Sᶜ.card = 1) := by omega
  rcases hSizes with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
    rw [rationalConductance_top, hCard, hA, hB] <;> norm_num

private theorem exists_min_rationalConductance_K5 (hCard : Fintype.card V = 5) :
    ∃ S : Finset V, S.card = 2 ∧ NontrivialSplit S ∧
      rationalConductance (⊤ : SimpleGraph V) S = 3 / 4 ∧
      ∀ T, NontrivialSplit T →
        rationalConductance (⊤ : SimpleGraph V) S ≤ rationalConductance (⊤ : SimpleGraph V) T := by
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (α := V) (by omega)
  let S : Finset V := {a, b}
  have hLeft : S.card = 2 := by simp [S, hab]
  have hRight : Sᶜ.card = 3 := by rw [card_compl, hCard, hLeft]
  have hS : NontrivialSplit S :=
    ⟨card_pos.mp (by omega), card_pos.mp (by omega)⟩
  have hValue : rationalConductance (⊤ : SimpleGraph V) S = 3 / 4 := by
    rw [rationalConductance_K5 hCard hS, hLeft, hRight]
    norm_num
  refine ⟨S, hLeft, hS, hValue, ?_⟩
  intro T hT
  rw [hValue, rationalConductance_K5 hCard hT]
  split <;> norm_num

end ConductanceUpper

namespace ConductanceUpper

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [adjDec : DecidableRel G.Adj]

/-- No attained rational conductance minimum lies strictly between `5/7` and `3/4`.
The minimum is taken over nontrivial vertex splits, under positive degrees and at
least two vertices. -/
theorem no_attained_rational_min_in_open_gap
    (hdeg : ∀ v, 0 < G.degree v) (hcard : 2 ≤ Fintype.card V) :
    ¬ ∃ S, NontrivialSplit S ∧
      (∀ T, NontrivialSplit T → rationalConductance G S ≤ rationalConductance G T) ∧
      5 / 7 < rationalConductance G S ∧ rationalConductance G S < 3 / 4 := by
  rintro ⟨S, hS, hmin, hlo, hhi⟩
  rcases upperGap G hdeg hcard with hcut | hstar | ⟨htop, hsize⟩
  · obtain ⟨T, hT⟩ := hcut
    have hsplitT : NontrivialSplit T := ⟨hT.1, hT.2.1⟩
    have hbound : rationalConductance G S ≤ 5 / 7 :=
      (hmin T hsplitT).trans ((rationalConductance_le_iff_goodCut G hdeg hsplitT).2 hT)
    exact (not_lt_of_ge hbound) hlo
  · rw [rationalConductance_star G hstar hS] at hhi
    norm_num at hhi
  · subst G
    have hAdjDec : (‹DecidableRel (⊤ : SimpleGraph V).Adj›) =
        SimpleGraph.Top.adjDecidable V := Subsingleton.elim _ _
    have hhiTop :
        @rationalConductance V _ _ (⊤ : SimpleGraph V) (SimpleGraph.Top.adjDecidable V) S <
          3 / 4 := by
      exact (congrArg (fun dec => @rationalConductance V _ _ (⊤ : SimpleGraph V) dec S)
        hAdjDec) ▸ hhi
    rcases hsize with hthree | hfive
    · rw [rationalConductance_K3 hthree hS] at hhiTop
      norm_num at hhiTop
    · obtain ⟨T, _, _, hvalue, hminT⟩ := exists_min_rationalConductance_K5 hfive
      have hbound := hminT S hS
      rw [hvalue] at hbound
      exact (not_lt_of_ge hbound) hhiTop

end ConductanceUpper
