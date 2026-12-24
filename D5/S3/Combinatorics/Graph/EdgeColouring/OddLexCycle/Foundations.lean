/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Foundations
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/Foundations
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Native simple-graph total-coloring carriers and a matrix-backed proper line-graph coloring for finite bipartite graphs. -/

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.ZMod.Basic
import D5.S3.Combinatorics.Graph.ModularEdgeColoring.RegularMatchings

namespace OddLexCycle

open SimpleGraph Finset
open scoped BigOperators

variable {V W α : Type*}

def lex (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := G.Adj x.1 y.1 ∨ x.1 = y.1 ∧ H.Adj x.2 y.2
  symm.symm _ _ := fun h => h.elim (fun h => Or.inl h.symm)
    (fun ⟨he, h⟩ => Or.inr ⟨he.symm, h.symm⟩)
  loopless.irrefl x := by simp

instance (G : SimpleGraph V) (H : SimpleGraph W) [DecidableEq V]
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (lex G H).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∧ _))

def edgeOf {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : G.edgeSet :=
  ⟨s(u, v), h⟩

theorem edgeOf_symm {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    edgeOf h.symm = edgeOf h :=
  Subtype.ext (Sym2.eq_swap)

theorem edgeOf_injective {G : SimpleGraph V} {u v w : V}
    (hv : G.Adj u v) (hw : G.Adj u w) (h : edgeOf hv = edgeOf hw) : v = w := by
  rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, he⟩ | ⟨_, he⟩
  · exact he
  · exact (hv.ne he.symm).elim

structure Total (G : SimpleGraph V) (α : Type*) where
  vertex : G.Coloring α
  edge : G.lineGraph.Coloring α
  incident : ∀ {u v : V} (h : G.Adj u v), vertex u ≠ edge (edgeOf h)

def Total.atVertex {G : SimpleGraph V} (c : Total G α) (u : V) :
    Option (G.neighborSet u) → α
  | none => c.vertex u
  | some v => c.edge (edgeOf v.property)

def Total.colors {G : SimpleGraph V} (c : Total G α) (u : V) : Set α :=
  Set.range (c.atVertex u)

def Total.AVD {G : SimpleGraph V} (c : Total G α) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → c.colors u ≠ c.colors v

def AVDColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : Total G (Fin k), c.AVD

theorem Total.atVertex_injective {G : SimpleGraph V} (c : Total G α) (u : V) :
    Function.Injective (c.atVertex u) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exact (c.incident b.property h).elim
  | some a =>
    cases b with
    | none => exact (c.incident a.property h.symm).elim
    | some b =>
      congr 1
      apply Subtype.ext
      by_contra hab
      exact (c.edge.valid (lineGraph_adj_iff_exists.mpr
        ⟨fun he => hab (edgeOf_injective a.property b.property he),
          u, by simp [edgeOf], by simp [edgeOf]⟩)) h

private theorem color_zero_one_matrix {R C : Type*} [Fintype R] [Fintype C]
    (p : R → C → Prop) [DecidableRel p] (d : ℕ) (hd : 0 < d)
    (hr : ∀ i, (∑ j, if p i j then (1 : ℕ) else 0) ≤ d)
    (hc : ∀ j, (∑ i, if p i j then (1 : ℕ) else 0) ≤ d) :
    ∃ color : { z : R × C // p z.1 z.2 } → Fin d,
      (∀ a b, a.val.1 = b.val.1 → color a = color b → a = b) ∧
      (∀ a b, a.val.2 = b.val.2 → color a = color b → a = b) := by
  classical
  let count : ℕ := ∑ i, ∑ j, if p i j then (1 : ℕ) else 0
  let r := d - count % d
  have htotal : count + r = d * (count / d + 1) := by
    have hmod := Nat.mod_add_div count d
    have hr := Nat.mod_lt count hd
    rw [Nat.mul_add, Nat.mul_one]
    dsimp only [r]
    omega
  let M : Matrix (R ⊕ Fin r) (C ⊕ Fin r) ℤ := fun i j =>
    match i, j with
    | .inl i, .inl j => if p i j then 1 else 0
    | .inr i, .inr j => if i = j then 1 else 0
    | _, _ => 0
  have hnonneg (i j) : 0 ≤ M i j := by
    cases i <;> cases j <;> simp only [M] <;> first | decide | (split <;> decide)
  have hrow₁ (i : R) :
      ∑ j, M (.inl i) j = ((∑ j, if p i j then (1 : ℕ) else 0 : ℕ) : ℤ) := by
    simp [M, Fintype.sum_sum_type]
  have hrow₂ (i : Fin r) : ∑ j, M (.inr i) j = 1 := by
    simp [M, Fintype.sum_sum_type]
  have hcol₁ (j : C) :
      ∑ i, M i (.inl j) = ((∑ i, if p i j then (1 : ℕ) else 0 : ℕ) : ℤ) := by
    simp [M, Fintype.sum_sum_type]
  have hcol₂ (j : Fin r) : ∑ i, M i (.inr j) = 1 := by
    simp [M, Fintype.sum_sum_type]
  have hrow (i) : ∑ j, M i j ≤ (d : ℤ) := by
    cases i with
    | inl i => rw [hrow₁]; exact_mod_cast hr i
    | inr i => rw [hrow₂]; exact_mod_cast hd
  have hcol (j) : ∑ i, M i j ≤ (d : ℤ) := by
    cases j with
    | inl j => rw [hcol₁]; exact_mod_cast hc j
    | inr j => rw [hcol₂]; exact_mod_cast hd
  have hsum : ∑ i, ∑ j, M i j = (d : ℤ) * (↑(count / d + 1) : ℤ) := by
    rw [Fintype.sum_sum_type]
    simp only [hrow₁, hrow₂, ← Nat.cast_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Nat.cast_add]
    exact_mod_cast htotal
  obtain ⟨E, _, hInj, hcount, _, _⟩ :=
    Matrix.RegularPadding.exists_projected_matchings M d (count / d + 1) hnonneg hrow hcol hsum
  have membership (a : { z : R × C // p z.1 z.2 }) :
      ∃ t, (Sum.inl a.val.1, Sum.inl a.val.2) ∈ E t := by
    have hn := hcount (.inl a.val.1) (.inl a.val.2)
    have ha := a.property
    simp only [M, ha, ite_true] at hn
    have hcard : (univ.filter fun t => (Sum.inl a.val.1, Sum.inl a.val.2) ∈ E t).card = 1 := by
      exact_mod_cast hn.symm
    obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 <
      (univ.filter fun t => (Sum.inl a.val.1, Sum.inl a.val.2) ∈ E t).card)
    exact ⟨t, (mem_filter.mp ht).2⟩
  choose color hmem using membership
  refine ⟨color, ?_, ?_⟩
  · intro a b hrow ht
    have he := (hInj (color a)).1 (hmem a) (ht ▸ hmem b) (congrArg Sum.inl hrow)
    exact Subtype.ext (Prod.ext (Sum.inl.inj (congrArg Prod.fst he))
      (Sum.inl.inj (congrArg Prod.snd he)))
  · intro a b hcol ht
    have he := (hInj (color a)).2 (hmem a) (ht ▸ hmem b) (congrArg Sum.inl hcol)
    exact Subtype.ext (Prod.ext (Sum.inl.inj (congrArg Prod.fst he))
      (Sum.inl.inj (congrArg Prod.snd he)))

/-- The zero-one matrix construction gives a native proper edge coloring of the base. -/
theorem bipartite_lineGraph_colorable [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsBipartite) : G.lineGraph.Colorable G.maxDegree := by
  classical
  by_cases hd : G.maxDegree = 0
  · have hb := G.maxDegree_eq_zero_iff.mp hd
    refine ⟨Coloring.mk (fun e => ?_) ?_⟩
    · exact (show False from by simpa [hb] using e.property).elim
    · intro a
      exact (show False from by simpa [hb] using a.property).elim
  obtain ⟨X,Y,hXY⟩ := hG.exists_isBipartiteWith
  let p : X → Y → Prop := fun a b => G.Adj a.val b.val
  have hrow (a : X) : (∑ b : Y, if p a b then (1 : ℕ) else 0) ≤ G.maxDegree := by
    classical
    rw [Finset.sum_boole]
    refine le_trans ?_ (G.degree_le_maxDegree a)
    rw [← Fintype.card_coe, ← G.card_neighborSet_eq_degree]
    exact Fintype.card_le_of_injective
      (fun b => (⟨b.val.val, (mem_filter.mp b.property).2⟩ : G.neighborSet a))
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : G.neighborSet _ => x.val) h)))
  have hcol (b : Y) : (∑ a : X, if p a b then (1 : ℕ) else 0) ≤ G.maxDegree := by
    classical
    rw [Finset.sum_boole]
    refine le_trans ?_ (G.degree_le_maxDegree b)
    rw [← Fintype.card_coe, ← G.card_neighborSet_eq_degree]
    exact Fintype.card_le_of_injective
      (fun a => (⟨a.val.val, (show G.Adj a.val.val b.val from (mem_filter.mp a.property).2).symm⟩ : G.neighborSet b))
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : G.neighborSet _ => x.val) h)))
  obtain ⟨color, hX, hY⟩ := color_zero_one_matrix p _ (Nat.pos_of_ne_zero hd) hrow hcol
  let Cell := {z : X × Y // p z.1 z.2}
  let encode (a : Cell) : Sym2 V := s(a.val.1.val, a.val.2.val)
  have rep (e : G.edgeSet) : ∃ a : Cell, encode a = e.val := by
    obtain ⟨e,he⟩ := e
    induction e using Sym2.ind with
    | h u v =>
      have h : G.Adj u v := he
      rcases hXY.mem_of_adj h with ⟨hu,hv⟩ | ⟨hu,hv⟩
      · exact ⟨⟨(⟨u,hu⟩,⟨v,hv⟩),h⟩,rfl⟩
      · exact ⟨⟨(⟨v,hv⟩,⟨u,hu⟩),h.symm⟩,Sym2.eq_swap⟩
  choose cell hcell using rep
  refine ⟨Coloring.mk (fun e => color (cell e)) ?_⟩
  intro e f h ht
  obtain ⟨hne,v,he,hf⟩ := lineGraph_adj_iff_exists.mp h
  rw [← hcell e] at he
  rw [← hcell f] at hf
  change v ∈ s((cell e).val.1.val,(cell e).val.2.val) at he
  change v ∈ s((cell f).val.1.val,(cell f).val.2.val) at hf
  have same : cell e = cell f := by
    rcases Sym2.mem_iff.mp he with he | he <;> rcases Sym2.mem_iff.mp hf with hf | hf
    · exact hX _ _ (Subtype.ext (he.symm.trans hf)) ht
    · exact (Set.disjoint_left.mp hXY.disjoint
        (he.symm ▸ (cell e).val.1.property) (hf.symm ▸ (cell f).val.2.property)).elim
    · exact (Set.disjoint_left.mp hXY.disjoint
        (hf.symm ▸ (cell f).val.1.property) (he.symm ▸ (cell e).val.2.property)).elim
    · exact hY _ _ (Subtype.ext (he.symm.trans hf)) ht
  exact hne (Subtype.ext ((hcell e).symm.trans ((congrArg encode same).trans (hcell f))))

end OddLexCycle
