/- GID: D5/S3/Combinatorics/Graph/BlockIncidence
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Induced blocks and the incidence tree of a finite connected graph. -/

import D5.S3.Combinatorics.Graph.Brooks.Cuts
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.OnePointGluing

/-!
# Block incidence of finite graphs
-/

open SimpleGraph
open D5.S3.Combinatorics.Graph.UnicyclicMinimization (OnePoint)

namespace D5.S3.Combinatorics.Graph

universe u
variable {V : Type u}

/-- A cut of a finite connected nontrivial graph splits it into two strictly
smaller connected induced graphs, each still nontrivial. -/
theorem exists_cutSplit [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {x : V} (hx : ¬ (G.induce ({x}ᶜ : Set V)).Connected) :
    ∃ (A B : Set V) (p : OnePoint A B V),
      p.left p.a = x ∧ G = p.graph (G.induce A) (G.induce B) ∧
      (G.induce A).Connected ∧ (G.induce B).Connected ∧
      2 ≤ Nat.card A ∧ 2 ≤ Nat.card B ∧ Nat.card A < Nat.card V ∧
      Nat.card B < Nat.card V := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨w, hw⟩ := exists_ne x
  obtain ⟨d, e, hd, he, hsep⟩ := BrooksSubcubic.exists_unreachable_of_cutVertex G x w hw hx
  obtain ⟨L, R, hL, hR, hxL, hxR, hdisj, hcover, hcross, hconnL, hconnR⟩ :=
    BrooksSubcubic.cut_partition_of_unreachable G hG x d e hd he hsep
  let A : Set V := (↑(insert x L) : Set V)
  let B : Set V := (↑(insert x R) : Set V)
  have cover (v : V) : v ∈ A ∨ v ∈ B := by
    have hv : v ∈ insert x (L ∪ R) := by rw [hcover]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_union] at hv
    change v ∈ insert x L ∨ v ∈ insert x R
    simp only [Finset.mem_insert]
    tauto
  have onlyRoot {v : V} (ha : v ∈ A) (hb : v ∈ B) : v = x := by
    change v ∈ insert x L at ha
    change v ∈ insert x R at hb
    rcases Finset.mem_insert.mp ha with h | h
    · exact h
    rcases Finset.mem_insert.mp hb with k | k
    · exact k
    exact (Finset.disjoint_left.mp hdisj h k).elim
  let p : OnePoint A B V :=
    { left := ⟨Subtype.val, Subtype.val_injective⟩
      right := ⟨Subtype.val, Subtype.val_injective⟩
      a := ⟨x, by simp [A]⟩
      b := ⟨x, by simp [B]⟩
      identify := by
        intro a b
        change a.val = b.val ↔ _
        constructor
        · intro h
          have hv : a.val = x := onlyRoot a.property (h.symm ▸ b.property)
          exact ⟨Subtype.ext hv, Subtype.ext (h.symm.trans hv)⟩
        · rintro ⟨rfl, rfl⟩
          rfl
      cover := by
        intro v
        rcases cover v with h | h
        · exact Or.inl ⟨⟨v, h⟩, rfl⟩
        · exact Or.inr ⟨⟨v, h⟩, rfl⟩ }
  obtain ⟨l, hl⟩ := hL
  obtain ⟨r, hr⟩ := hR
  have leftOnly : l ∈ A ∧ l ∉ B := by
    refine ⟨by simp [A, hl], fun h => ?_⟩
    exact hxL ((onlyRoot (by simp [A, hl]) h) ▸ hl)
  have rightOnly : r ∈ B ∧ r ∉ A := by
    refine ⟨by simp [B, hr], fun h => ?_⟩
    exact hxR ((onlyRoot h (by simp [B, hr])) ▸ hr)
  have hAc : 2 ≤ Nat.card A := by
    change 1 < Nat.card A
    rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff]
    exact ⟨⟨l, leftOnly.1⟩, p.a, fun h => hxL ((show l = x from congrArg Subtype.val h) ▸ hl)⟩
  have hBc : 2 ≤ Nat.card B := by
    change 1 < Nat.card B
    rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff]
    exact ⟨⟨r, rightOnly.1⟩, p.b, fun h => hxR ((show r = x from congrArg Subtype.val h) ▸ hr)⟩
  refine ⟨A, B, p, rfl, ?_, hconnL, hconnR, hAc, hBc, ?_, ?_⟩
  · have leftEdge {v w : V} (hv : v ∈ A) (hw : w ∈ A) (h : G.Adj v w) :
        ((G.induce A).map p.left).Adj v w :=
      (map_adj _ _ _ _).mpr ⟨⟨v, hv⟩, ⟨w, hw⟩, h, rfl, rfl⟩
    have rightEdge {v w : V} (hv : v ∈ B) (hw : w ∈ B) (h : G.Adj v w) :
        ((G.induce B).map p.right).Adj v w :=
      (map_adj _ _ _ _).mpr ⟨⟨v, hv⟩, ⟨w, hw⟩, h, rfl, rfl⟩
    have cross {v w : V} (ha : v ∈ A) (hb : w ∈ B) (h : G.Adj v w) :
        (p.graph (G.induce A) (G.induce B)).Adj v w := by
      by_cases hv : v ∈ B
      · exact Or.inr (rightEdge hv hb h)
      by_cases hw : w ∈ A
      · exact Or.inl (leftEdge ha hw h)
      have hvx : v ≠ x := fun heq => hv (heq.symm ▸ p.b.property)
      have hwx : w ≠ x := fun heq => hw (heq.symm ▸ p.a.property)
      exact (hcross v (Finset.mem_insert.mp ha |>.resolve_left hvx)
        w (Finset.mem_insert.mp hb |>.resolve_left hwx) h).elim
    ext v w
    change G.Adj v w ↔ ((G.induce A).map p.left).Adj v w ∨
      ((G.induce B).map p.right).Adj v w
    constructor
    · intro h
      rcases cover v with hv | hv <;> rcases cover w with hw | hw
      · exact Or.inl (leftEdge hv hw h)
      · exact cross hv hw h
      · exact (cross hw hv h.symm).symm
      · exact Or.inr (rightEdge hv hw h)
    · rintro (h | h)
      · obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj _ _ _ _).mp h
        exact hab
      · obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj _ _ _ _).mp h
        exact hab
  · simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_lt rightOnly.2
  · simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_lt leftOnly.2

end D5.S3.Combinatorics.Graph
