/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaCliqueDegree
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaCliqueDegree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Complete graphs force a sharp order bound in abelian Cayley hosts. -/

import D5.S3.Combinatorics.Graph.CayleyGraphs.SquareGridDegree
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
For the existence question in Problem 3 of Fokam Souop and Bitjoka
(arXiv:2611.38617v1), a clique uses enough of the degree budget to make its
difference set a subgroup. Connectedness then confines the embedding to at most
two cosets. The two layers over the cyclic group of order `d` attain the bound.
-/

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaCliqueDegree

open SimpleGraph Finset
open scoped Pointwise

universe u v

private theorem sub_mem_small_difference {A : Type*} [AddCommGroup A] [DecidableEq A]
    (C : Finset A) (hsmall : 2 * (C - C).card < 3 * C.card)
    {x y : A} (hx : x ∈ C - C) (hy : y ∈ C - C) : x - y ∈ C - C := by
  let translate (t : A) := C.map (Equiv.addLeft t).toEmbedding
  have overlap {t : A} (ht : t ∈ C - C) :
      2 * C.card ≤ (C - C).card + (C ∩ translate t).card := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp ht
    have hcontain : C ∪ translate (a - b) ⊆ (C - C).map (Equiv.addLeft a).toEmbedding := by
      intro z hz
      rcases mem_union.mp hz with hz | hz
      · exact mem_map.mpr ⟨z - a, Finset.mem_sub.mpr ⟨z, hz, a, ha, rfl⟩, by
          change a + (z - a) = z
          abel⟩
      · obtain ⟨c, hc, rfl⟩ := mem_map.mp hz
        exact mem_map.mpr ⟨c - b, Finset.mem_sub.mpr ⟨c, hc, b, hb, rfl⟩, by
          change a + (c - b) = (a - b) + c
          abel⟩
    have hcard := card_le_card hcontain
    rw [card_map] at hcard
    have hsum := card_union_add_card_inter C (translate (a - b))
    rw [show (translate (a - b)).card = C.card from card_map _] at hsum
    omega
  obtain ⟨z, hz⟩ := inter_nonempty_of_card_lt_card_add_card
    (inter_subset_left : C ∩ translate x ⊆ C) (inter_subset_left : C ∩ translate y ⊆ C)
    (by have := overlap hx; have := overlap hy; omega)
  obtain ⟨a, ha, hza⟩ := mem_map.mp (mem_inter.mp (mem_inter.mp hz).1).2
  obtain ⟨b, hb, hzb⟩ := mem_map.mp (mem_inter.mp (mem_inter.mp hz).2).2
  change x + a = z at hza
  change y + b = z at hzb
  refine Finset.mem_sub.mpr ⟨b, hb, a, ha, ?_⟩
  rw [show b = z - y by rw [← hzb]; abel, show a = z - x by rw [← hza]; abel]
  abel

private theorem card_le_two_mul {d : ℕ} (hd : 3 ≤ d)
    {A : Type u} [AddCommGroup A] (S : Finset A)
    (hzero : 0 ∉ S) (hneg : ∀ s ∈ S, -s ∈ S) (hS : S.card = d)
    {V : Type v} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (e : G ↪g addCayley (S : Set A)) (clique : completeGraph (Fin d) ↪g G) :
    Fintype.card V ≤ 2 * d := by
  classical
  let embedding : completeGraph (Fin d) ↪g addCayley (S : Set A) := clique.trans e
  let f := embedding.toEmbedding
  let C := (univ : Finset (Fin d)).map f
  let B := C - C
  let T := insert 0 S
  have hC : C.card = d := by simp [C]
  have hT : T.card = d + 1 := by simp [T, card_insert_of_notMem hzero, hS]
  have hBT : B ⊆ T := by
    intro s hs
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.mp hs
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := mem_map.mp hy
    by_cases hij : i = j
    · subst j
      simp [T]
    · have hadj := embedding.map_adj_iff.mpr ((top_adj j i).mpr (Ne.symm hij))
      exact mem_insert_of_mem ((CayleySquare.cayley_adj_iff (S : Set A) hzero hneg _ _).mp hadj)
  obtain ⟨a, ha⟩ : C.Nonempty := card_pos.mp (by omega)
  have hzeroB : 0 ∈ B := Finset.mem_sub.mpr ⟨a, ha, a, ha, sub_self a⟩
  have hBLower : d ≤ B.card := by
    rw [← hC, ← card_map (f := (Equiv.subRight a).toEmbedding) (s := C)]
    exact card_le_card (by
      intro z hz
      obtain ⟨c, hc, rfl⟩ := mem_map.mp hz
      exact Finset.mem_sub.mpr ⟨c, hc, a, ha, rfl⟩)
  have hBUpper := card_le_card hBT
  let H : AddSubgroup A := AddSubgroup.ofSub (B : Set A) ⟨0, hzeroB⟩
    (by
      intro x hx y hy
      change x + -y ∈ B
      rw [← sub_eq_add_neg x y]
      exact sub_mem_small_difference C (show 2 * B.card < 3 * C.card by omega) hx hy)
  have hstep : ∃ t : A, t + t = 0 ∧ (B.card = T.card → t = 0) ∧
      ∀ s ∈ S, s ∈ H ∨ s = t := by
    by_cases hfull : B.card = T.card
    · have heq : B = T := eq_of_subset_of_card_le hBT hfull.ge
      refine ⟨0, zero_add 0, fun _ => rfl, fun s hs => Or.inl ?_⟩
      change s ∈ B
      rw [heq]
      exact mem_insert_of_mem hs
    · have hcard : (T \ B).card = 1 := by rw [card_sdiff_of_subset hBT]; omega
      obtain ⟨t, ht⟩ := card_eq_one.mp hcard
      have ht' := mem_sdiff.mp (ht.symm ▸ mem_singleton_self t)
      have htS : t ∈ S := (mem_insert.mp ht'.1).resolve_left (fun h => ht'.2 (h ▸ hzeroB))
      have hnegT : -t ∈ T := mem_insert_of_mem (hneg t htS)
      have hnegB : -t ∉ B := fun h => ht'.2
        (show t ∈ H from neg_neg t ▸ H.neg_mem (show -t ∈ H from h))
      have hnegEq : -t = t := mem_singleton.mp (ht ▸ mem_sdiff.mpr ⟨hnegT, hnegB⟩)
      refine ⟨t, ?_, fun h => (hfull h).elim, fun s hs => ?_⟩
      · rw [← neg_add_cancel t, hnegEq]
      · by_cases hsB : s ∈ B
        · exact Or.inl hsB
        · exact Or.inr (mem_singleton.mp (ht ▸ mem_sdiff.mpr ⟨mem_insert_of_mem hs, hsB⟩))
  obtain ⟨t, ht, htfull, hstep⟩ := hstep
  let r := e (clique ⟨0, by omega⟩)
  let P := B ∪ B.map (Equiv.addLeft t).toEmbedding
  have memP (x : A) : x ∈ P ↔ x ∈ H ∨ x - t ∈ H := by
    change x ∈ B ∪ B.map _ ↔ x ∈ B ∨ x - t ∈ B
    rw [mem_union]
    refine or_congr_right ?_
    constructor
    · intro hx
      obtain ⟨b, hb, hbx⟩ := mem_map.mp hx
      change t + b = x at hbx
      rwa [← hbx, add_comm, add_sub_cancel_right]
    · intro hx
      exact mem_map.mpr ⟨x - t, hx, by change t + (x - t) = x; abel⟩
  have hreach (x : A) (hx : (addCayley (S : Set A)).Reachable r x) : x - r ∈ P := by
    rw [reachable_iff_reflTransGen] at hx
    induction hx with
    | refl =>
      rw [sub_self]
      exact (memP _).mpr (Or.inl H.zero_mem)
    | @tail x y _ hxy ih =>
      have hs := (CayleySquare.cayley_adj_iff (S : Set A) hzero hneg x y).mp hxy
      have hsum : y - r = (x - r) + (y - x) := by abel
      rcases hstep _ hs with hs | hs
      · rcases (memP _).mp ih with h | h
        · exact (memP _).mpr (Or.inl (hsum ▸ H.add_mem h hs))
        · exact (memP _).mpr (Or.inr (by
            rw [hsum, show x - r + (y - x) - t = (x - r - t) + (y - x) by abel]
            exact H.add_mem h hs))
      · rw [hsum, hs]
        rcases (memP _).mp ih with h | h
        · exact (memP _).mpr (Or.inr (by rwa [add_sub_cancel_right]))
        · exact (memP _).mpr (Or.inl (by
            rwa [show x - r + t = x - r - t by
              rw [sub_eq_add_neg (x - r) t, ← eq_neg_of_add_eq_zero_left ht]]))
  have himage : univ.map (e.toEmbedding.trans (Equiv.subRight r).toEmbedding) ⊆ P := by
    intro x hx
    obtain ⟨w, _, rfl⟩ := mem_map.mp hx
    exact hreach (e w) ((hG.preconnected _ w).map e.toHom)
  have horder := card_le_card himage
  rw [card_map, card_univ] at horder
  by_cases hfull : B.card = T.card
  · have hPB : P = B := by
      ext x
      have hx := memP x
      rw [htfull hfull, sub_zero, or_self] at hx
      exact hx
    rw [hPB] at horder
    omega
  · have hP := card_union_le B (B.map (Equiv.addLeft t).toEmbedding)
    rw [card_map] at hP
    change P.card ≤ _ at hP
    omega

private theorem attaining_host (d : ℕ) [NeZero d] :
    ∃ S : Finset (ZMod d × ZMod 2),
      0 ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = d ∧
      (addCayley (S : Set (ZMod d × ZMod 2))).Connected ∧
      (addCayley (S : Set (ZMod d × ZMod 2))).IsRegularOfDegree d ∧
      Nonempty (completeGraph (Fin d) ↪g addCayley (S : Set (ZMod d × ZMod 2))) ∧
      Fintype.card (ZMod d × ZMod 2) = 2 * d := by
  let horizontal : ZMod d ↪ ZMod d × ZMod 2 := ⟨fun a => (a, 0), fun _ _ h => congrArg Prod.fst h⟩
  let layer := (univ.erase 0).map horizontal
  let S := insert (0, 1) layer
  have memLayer {a : ZMod d} {b : ZMod 2} : (a, b) ∈ layer ↔ a ≠ 0 ∧ b = 0 := by
    constructor
    · intro h
      obtain ⟨c, hc, he⟩ := mem_map.mp h
      change (c, 0) = (a, b) at he
      cases he
      exact ⟨(mem_erase.mp hc).1, rfl⟩
    · rintro ⟨ha, rfl⟩
      exact mem_map.mpr ⟨a, mem_erase.mpr ⟨ha, mem_univ _⟩, rfl⟩
  have hzero : 0 ∉ S := by change (0, 0) ∉ S; simp [S, memLayer]
  have hneg : ∀ s ∈ S, -s ∈ S := by
    rintro ⟨a, b⟩ hs
    rcases mem_insert.mp hs with he | he
    · rw [he]
      exact mem_insert.mpr (Or.inl (by simp [ZMod.neg_eq_self_mod_two]))
    · obtain ⟨ha, rfl⟩ := memLayer.mp he
      exact mem_insert_of_mem (memLayer.mpr (by simpa using ha))
  have hS : S.card = d := by
    have hv : (0, 1) ∉ layer := by simp [memLayer]
    rw [show S = insert (0, 1) layer from rfl, card_insert_of_notMem hv]
    simp only [layer, card_map, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    have hd := NeZero.pos d
    omega
  let G := addCayley (S : Set (ZMod d × ZMod 2))
  have adjIff (x y : ZMod d × ZMod 2) : G.Adj x y ↔ y - x ∈ S :=
    CayleySquare.cayley_adj_iff _ hzero hneg x y
  have hconnected : G.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨(0, 0), fun ⟨a, b⟩ => ?_⟩
    have horizontalPath : G.Reachable (0, 0) (a, 0) := by
      by_cases ha : a = 0
      · subst a
        exact Reachable.refl _
      · exact Adj.reachable ((adjIff _ _).mpr (by
          simpa only [Prod.mk_sub_mk, sub_zero] using
            mem_insert_of_mem (memLayer.mpr ⟨ha, rfl⟩)))
    have hb : b = 0 ∨ b = 1 := by
      have hlt := ZMod.val_lt b
      rcases show b.val = 0 ∨ b.val = 1 by omega with h | h
      · exact Or.inl (ZMod.val_injective 2 (by simpa using h))
      · exact Or.inr (ZMod.val_injective 2 (by rwa [ZMod.val_one'' (by decide : 2 ≠ 1)]))
    rcases hb with rfl | rfl
    · exact horizontalPath
    · exact horizontalPath.trans (Adj.reachable ((adjIff _ _).mpr (by
        simpa only [Prod.mk_sub_mk, sub_self, sub_zero] using
          mem_insert_self (0, 1) layer)))
  have hclique : Nonempty (completeGraph (Fin d) ↪g G) := by
    let labels := (ZMod.finEquiv d).toEquiv.toEmbedding.trans horizontal
    refine ⟨{ toEmbedding := labels, map_rel_iff' := ?_ }⟩
    intro i j
    change G.Adj (labels i) (labels j) ↔ _
    rw [adjIff, top_adj]
    change ((ZMod.finEquiv d j - ZMod.finEquiv d i, (0 : ZMod 2) - 0) ∈ S) ↔ i ≠ j
    rw [sub_zero, mem_insert, memLayer]
    simp only [Prod.mk.injEq, zero_ne_one, and_false, false_or, and_true, sub_ne_zero]
    exact ((ZMod.finEquiv d).injective.ne_iff).trans ne_comm
  refine ⟨S, hzero, hneg, hS, hconnected, ?_, hclique, ?_⟩
  · intro x
    have hdegree := CayleyGridDegree.cayley_regular S hzero hneg x
    rw [← card_neighborSet_eq_degree] at hdegree ⊢
    simp only [← Nat.card_eq_fintype_card] at hdegree ⊢
    exact hdegree.trans hS
  · rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.mul_comm]

/-- The complete graph on `d` vertices forces order at most `2 * d`, and this bound is sharp. -/
theorem result (d : ℕ) (hd : 3 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    (completeGraph (Fin d)).maxDegree = d - 1 ∧
    (∀ {A : Type u} [AddCommGroup A] [Finite A] (S : Finset A),
      0 ∉ S → (∀ s ∈ S, -s ∈ S) → S.card = d →
      ∀ {V : Type v} [Fintype V] {G : SimpleGraph V}, G.Connected →
        (G ↪g addCayley (S : Set A)) → (completeGraph (Fin d) ↪g G) →
        Fintype.card V ≤ 2 * d) ∧
    (∃ S : Finset (ZMod d × ZMod 2),
      0 ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = d ∧
      (addCayley (S : Set (ZMod d × ZMod 2))).Connected ∧
      (addCayley (S : Set (ZMod d × ZMod 2))).IsRegularOfDegree d ∧
      Nonempty (completeGraph (Fin d) ↪g addCayley (S : Set (ZMod d × ZMod 2))) ∧
      Fintype.card (ZMod d × ZMod 2) = 2 * d) := by
  let : NeZero d := ⟨by omega⟩
  refine ⟨by rw [maxDegree_top, Fintype.card_fin], ?_, attaining_host d⟩
  intro A _ _ S hzero hneg hS V _ G hG e clique
  exact card_le_two_mul hd S hzero hneg hS hG e clique

end D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaCliqueDegree
