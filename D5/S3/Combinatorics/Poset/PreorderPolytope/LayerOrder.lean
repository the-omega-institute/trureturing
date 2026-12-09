/- GID: D5/S3/Combinatorics/Poset/PreorderPolytope/LayerOrder
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/PreorderPolytope/LayerOrder
   mirror-E: none(waiver:symbolic-preorder-polytope-proof)
   anchors: []
   utility: none
   digest: Realize consecutive-rank covers as a finite partial order. -/

import D5.S3.Combinatorics.Poset.PreorderPolytope.CoverTable
import Mathlib.Order.RelSeries
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-! Realize consecutive-rank covers as a finite partial order. -/

namespace ClarkeDavisHigashitani

namespace Column

theorem eq_of_mem_iff {c d : Column}
    (h : ∀ b : Bool, b ∈ c.vertices ↔ b ∈ d.vertices) : c = d := by
  cases c <;> cases d <;> first
  | rfl
  | have h0 := h false; have h1 := h true; simp [vertices] at h0 h1

theorem mem_swap_iff (c : Column) (swapBit b : Bool) :
    (b ^^ swapBit) ∈ (c.swap swapBit).vertices ↔ b ∈ c.vertices := by
  cases c <;> cases swapBit <;> cases b <;> decide

end Column

namespace Cover

theorem mem_relabel_iff (c : Cover) (lower upper a b : Bool) :
    (a ^^ lower) ∈ ((c.relabel lower upper).column (b ^^ upper)).vertices ↔
      a ∈ (c.column b).vertices := by
  obtain ⟨l, r⟩ := c
  cases upper <;> cases b <;> exact Column.mem_swap_iff _ _ _

theorem eq_of_column_mem_iff {c d : Cover}
    (h : ∀ a b : Bool, a ∈ (c.column b).vertices ↔ a ∈ (d.column b).vertices) : c = d :=
  Prod.ext (Column.eq_of_mem_iff fun a => h a false) (Column.eq_of_mem_iff fun a => h a true)

end Cover

namespace CoverDiagram

def atRank : CoverDiagram n → Fin n → Cover
  | .nil => Fin.elim0
  | .cons c d => Fin.cons c d.atRank

theorem relabels_iff {d e : CoverDiagram n} {lower upper : Bool} :
    Relabels d e lower upper ↔
      ∃ flip : Fin (n + 1) → Bool,
        flip 0 = lower ∧ flip (Fin.last n) = upper ∧
        ∀ i : Fin n, e.atRank i = (d.atRank i).relabel (flip i.castSucc) (flip i.succ) := by
  induction d generalizing lower upper with
  | nil =>
    cases e
    constructor
    · intro h
      exact ⟨fun _ => lower, rfl, h, fun i => i.elim0⟩
    · rintro ⟨flip, h0, h1, _⟩
      exact h0.symm.trans h1
  | @cons n c d ih =>
    cases e with
    | cons k e =>
      constructor
      · rintro ⟨middle, rfl, h⟩
        obtain ⟨flip, h0, h1, h⟩ := ih.mp h
        refine ⟨Fin.cons lower flip, rfl, ?_, ?_⟩
        · rw [← Fin.succ_last, Fin.cons_succ, h1]
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [atRank, h0]
          · simpa [atRank, ← Fin.succ_castSucc] using h j
      · rintro ⟨flip, h0, h1, h⟩
        refine ⟨flip (0 : Fin (n + 1)).succ, ?_, ih.mpr ?_⟩
        · simpa [atRank, h0] using h 0
        · refine ⟨flip ∘ Fin.succ, rfl, ?_, ?_⟩
          · simpa [Function.comp_def, Fin.succ_last] using h1
          · intro j
            simpa [atRank, Function.comp_def, ← Fin.succ_castSucc] using h j.succ

end CoverDiagram

/-- Rank zero is the single minimum. A pair (i,b) is the vertex b of rank i+1. -/
abbrev Vertex (n : Nat) := Option (Fin (n + 1) × Bool)

namespace Vertex

def rank : Vertex n → Nat
  | none => 0
  | some (i, _) => i.val + 1

def Edge (d : CoverDiagram n) : Vertex n → Vertex n → Prop
  | none, some (j, _) => j = 0
  | some (i, a), some (j, b) =>
    ∃ k : Fin n, k.castSucc = i ∧ k.succ = j ∧ a ∈ ((d.atRank k).column b).vertices
  | _, _ => False

theorem edge_between_iff (d : CoverDiagram n) (i : Fin n) (a b : Bool) :
    Edge d (some (i.castSucc, a)) (some (i.succ, b)) ↔
      a ∈ ((d.atRank i).column b).vertices := by
  constructor
  · rintro ⟨j, h, _, hm⟩
    rwa [Fin.castSucc_inj.mp h] at hm
  · exact fun h => ⟨i, rfl, rfl, h⟩

theorem rank_edge {d : CoverDiagram n} {x y : Vertex n} (h : Edge d x y) :
    y.rank = x.rank + 1 := by
  cases y with
  | none => cases x <;> contradiction
  | some y =>
    obtain ⟨j, b⟩ := y
    cases x with
    | none =>
      change j = 0 at h
      subst j
      rfl
    | some x =>
      obtain ⟨i, a⟩ := x
      obtain ⟨k, rfl, rfl, _⟩ := h
      rfl

theorem predecessor (d : CoverDiagram n) {v : Vertex n} (h : v ≠ none) :
    ∃ u, Edge d u v := by
  cases v with
  | none => contradiction
  | some v =>
    obtain ⟨i, b⟩ := v
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨none, rfl⟩
    · obtain ⟨a, ha⟩ := ((d.atRank j).column b).vertices_nonempty
      exact ⟨some (j.castSucc, a), (edge_between_iff d j a b).2 ha⟩

theorem rank_mono_path {d : CoverDiagram n} {x y : Vertex n}
    (h : Relation.ReflTransGen (Edge d) x y) : x.rank ≤ y.rank := by
  induction h with
  | refl => exact le_rfl
  | tail _ edge ih => rw [rank_edge edge]; exact Nat.le_succ_of_le ih

theorem eq_of_rank_eq_of_path {d : CoverDiagram n} {x y : Vertex n}
    (h : Relation.ReflTransGen (Edge d) x y) (hr : x.rank = y.rank) : x = y := by
  rcases h.cases_tail with rfl | ⟨z, hz, he⟩
  · rfl
  · have := rank_mono_path hz
    have := rank_edge he
    omega

theorem path_from_minimum (d : CoverDiagram n) (v : Vertex n) :
    Relation.ReflTransGen (Edge d) none v := by
  induction k : v.rank using Nat.strong_induction_on generalizing v with
  | h k ih =>
    by_cases hv : v = none
    · subst v
      exact .refl
    · obtain ⟨u, hu⟩ := predecessor d hv
      have hr := rank_edge hu
      exact (ih u.rank (by omega) u rfl).tail hu

end Vertex

/-- Reachability in the consecutive-rank cover graph. -/
structure DiagramOrder (d : CoverDiagram n) where
  vertex : Vertex n

namespace DiagramOrder

instance (d : CoverDiagram n) : PartialOrder (DiagramOrder d) where
  le x y := Relation.ReflTransGen (Vertex.Edge d) x.vertex y.vertex
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm x y hxy hyx := by
    cases x
    cases y
    congr
    exact Vertex.eq_of_rank_eq_of_path hxy
      (le_antisymm (Vertex.rank_mono_path hxy) (Vertex.rank_mono_path hyx))

instance (d : CoverDiagram n) : OrderBot (DiagramOrder d) where
  bot := ⟨none⟩
  bot_le x := Vertex.path_from_minimum d x.vertex

def rank (x : DiagramOrder d) : Nat := x.vertex.rank

theorem rank_strictMono (d : CoverDiagram n) : StrictMono (@rank n d) := by
  intro x y h
  apply lt_of_le_of_ne (Vertex.rank_mono_path h.le)
  intro hRank
  exact h.ne (by cases x; cases y; congr; exact Vertex.eq_of_rank_eq_of_path h.le hRank)

theorem covBy_iff_edge {d : CoverDiagram n} {x y : DiagramOrder d} :
    x ⋖ y ↔ Vertex.Edge d x.vertex y.vertex := by
  constructor
  · intro h
    have hle : Relation.ReflTransGen (Vertex.Edge d) x.vertex y.vertex := h.le
    rcases hle.cases_tail with heq | ⟨z, hz, he⟩
    · exact (h.ne (by cases x; cases y; congr; exact heq.symm)).elim
    · have hzy : (⟨z⟩ : DiagramOrder d) < y := by
        refine lt_of_le_of_ne (.single he) ?_
        intro e
        have := Vertex.rank_edge he
        have := congrArg rank e
        change z.rank = y.vertex.rank at this
        omega
      have hxz : x ≤ (⟨z⟩ : DiagramOrder d) := hz
      have heq : (⟨z⟩ : DiagramOrder d) = x :=
        (h.eq_or_eq hxz hzy.le).resolve_right hzy.ne
      have hv : z = x.vertex := congrArg DiagramOrder.vertex heq
      exact hv ▸ he
  · intro h
    have hr := Vertex.rank_edge h
    refine ⟨lt_of_le_of_ne (.single h) ?_, ?_⟩
    · intro e
      have := congrArg rank e
      change x.vertex.rank = y.vertex.rank at this
      omega
    · intro z hx hy
      have h₁ := rank_strictMono d hx
      have h₂ := rank_strictMono d hy
      change x.vertex.rank < z.vertex.rank at h₁
      change z.vertex.rank < y.vertex.rank at h₂
      omega

theorem rank_covBy {d : CoverDiagram n} {x y : DiagramOrder d} (h : x ⋖ y) :
    y.rank = x.rank + 1 :=
  Vertex.rank_edge (covBy_iff_edge.1 h)

instance (d : CoverDiagram n) : Finite (DiagramOrder d) :=
  Finite.of_injective DiagramOrder.vertex (fun x y h => by cases x; cases y; congr)

end DiagramOrder

end ClarkeDavisHigashitani
