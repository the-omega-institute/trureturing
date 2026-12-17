/- GID: D5/S3/Combinatorics/EdgeLabeling/LauConjecture31Refutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/LauConjecture31Refutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Finite]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/EdgeLabeling/LauConjecture31Refutation.claim; result=D5/S3/Combinatorics/EdgeLabeling/LauConjecture31Refutation.result; claim=D5/S3/Combinatorics/EdgeLabeling/LauConjecture31Refutation.claim
   digest: A triangle with three leaves at each hub refutes both clauses of Lau's Conjecture 3.1. -/

/-
Admission basis: open-problem-resolution, issue #43368.
The certified instance is the triangle with three leaves at each vertex.
The live proof uses the 67 lower bound at the two lightest hubs, the 279
upper bound across all leaves, and the competing bounds 95 and 123 for the
three leaves at the lightest hub. The only public theorem is the designated
refutation result. The remaining definitions and lemmas supply its model
and proof.
-/

import D5.S3.Combinatorics.Graph.UnicyclicMinimization.GraphBasics
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Prod

/-!
# Counterexample to Lau's Conjecture 3.1

The statement and weight convention are from Gee-Choon Lau, *Cut-and-merge
constructions for graphs with small local antimagic (total) chromatic number II:
Graphs with pendant vertices*, arXiv:2612.16288v1, Sections 1 and 3.

The witness is a triangle with three leaves per hub. Counting each incident
label once on the relevant subsets bounds the sums at the two lightest hubs,
at all nine leaves, and at the leaves of the lightest hub.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators Sym2

open D5.S3.Combinatorics.Graph.UnicyclicMinimization (IsUnicyclic)

namespace D5.S3.Combinatorics.EdgeLabeling.LauConjecture31Refutation

private abbrev V := Fin 12
private abbrev EdgeIndex := Fin 12
private abbrev Slot := V ⊕ EdgeIndex

private def hub (h : Fin 3) : V := h.castLE (by decide)

private def leaf (h i : Fin 3) : V :=
  ⟨3 + 3 * h.val + i.val, by omega⟩

/-- Edge indices 0,1,2 omit the corresponding hub. Every other edge
has the same index as its leaf endpoint. -/
private def start (e : EdgeIndex) : V :=
  if e.val < 3 then ⟨(e.val + 1) % 3, by omega⟩
  else ⟨(e.val - 3) / 3, by omega⟩

private def finish (e : EdgeIndex) : V :=
  if e.val < 3 then ⟨(e.val + 2) % 3, by omega⟩ else e

private def graph : SimpleGraph V where
  Adj u v := ∃ e : EdgeIndex, (start e = u ∧ finish e = v) ∨
    (start e = v ∧ finish e = u)
  symm := ⟨by
    rintro u v ⟨e, he⟩
    exact ⟨e, he.symm⟩⟩
  loopless := ⟨by
    rintro u ⟨e, he | he⟩
    all_goals
      exact (show ∀ e : EdgeIndex, start e ≠ finish e by decide) e
        (he.1.trans he.2.symm)⟩

private instance graphAdjDecidable : DecidableRel graph.Adj := fun u v =>
  inferInstanceAs (Decidable (∃ e : EdgeIndex, (start e = u ∧ finish e = v) ∨
    (start e = v ∧ finish e = u)))

private def incident (v : V) : Finset EdgeIndex :=
  univ.filter (fun e => start e = v ∨ finish e = v)

private def slots (v : V) : Finset Slot :=
  insert (.inl v) ((incident v).image Sum.inr)

private abbrev Labeling := Slot ≃ Fin 24

private def label (L : Labeling) (s : Slot) : ℕ := (L s).val + 1

private def weight (L : Labeling) (v : V) : ℕ := ∑ s ∈ slots v, label L s

private def Local (L : Labeling) : Prop :=
  ∀ u v, graph.Adj u v → weight L u ≠ weight L v

private def count (L : Labeling) : ℕ := (univ.image (weight L)).card

private def leaves : Finset V := univ.filter (fun v => 3 ≤ v.val)

private def leavesAt (h : Fin 3) : Finset V := univ.image (leaf h)

private theorem label_injective (L : Labeling) : Function.Injective (label L) := by
  intro x y h
  exact L.injective (Fin.ext (Nat.succ.inj h))

private theorem label_pos (L : Labeling) (x : Slot) : 0 < label L x :=
  Nat.succ_pos _

private theorem label_le (L : Labeling) (x : Slot) : label L x ≤ 24 :=
  (L x).isLt

/-- The increasing enumeration of distinct positive integers dominates
the enumeration 1 through their number of elements. -/
private theorem sum_lower {α : Type} (s : Finset α) (f : α → ℕ)
    (hf : Function.Injective f) (hpos : ∀ x, 0 < f x) :
    (∑ i : Fin s.card, (i.val + 1)) ≤ ∑ x ∈ s, f x := by
  let t := s.image f
  have ht : t.card = s.card := card_image_of_injective s hf
  let a := t.orderEmbOfFin ht
  have ha : ∀ n (hn : n < s.card), n + 1 ≤ a ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn
      obtain ⟨x, _, hx⟩ := mem_image.mp (t.orderEmbOfFin_mem ht ⟨0, hn⟩)
      exact hx ▸ hpos x
    | succ n ih =>
      intro hn
      have hn' : n < s.card := by omega
      have hs : a ⟨n, hn'⟩ < a ⟨n + 1, hn⟩ :=
        a.strictMono (show (⟨n, hn'⟩ : Fin s.card) < ⟨n + 1, hn⟩ from Nat.lt_succ_self n)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hn') hs)
  calc
    (∑ i : Fin s.card, (i.val + 1)) ≤ ∑ i : Fin s.card, a i :=
      sum_le_sum (fun i _ => ha i.val i.isLt)
    _ = ∑ y ∈ t, y := by
      rw [← t.image_orderEmbOfFin_univ ht, sum_image a.injective.injOn]
    _ = ∑ x ∈ s, f x := sum_image hf.injOn

private theorem label_sum_lower (L : Labeling) (s : Finset Slot) {k : ℕ}
    (hk : s.card = k) :
    (∑ i : Fin k, (i.val + 1)) ≤ ∑ x ∈ s, label L x := by
  subst k
  exact sum_lower s (label L) (label_injective L) (label_pos L)

private theorem label_sum_upper (L : Labeling) (s : Finset Slot) {k : ℕ}
    (hk : s.card = k) :
    (∑ x ∈ s, label L x) ≤ 25 * k - (∑ i : Fin k, (i.val + 1)) := by
  let f : Slot → ℕ := fun x => 25 - label L x
  have hfi : Function.Injective f := by
    intro x y h
    apply label_injective L
    have hx := label_le L x
    have hy := label_le L y
    dsimp [f] at h
    omega
  have hfp (x : Slot) : 0 < f x := by
    have hx := label_le L x
    dsimp [f]
    omega
  have hlo := sum_lower s f hfi hfp
  rw [hk] at hlo
  have hsum : (∑ x ∈ s, f x) + (∑ x ∈ s, label L x) = 25 * k := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ s, (25 : ℕ) := by
        apply sum_congr rfl
        intro x _
        have hx := label_le L x
        dsimp [f]
        omega
      _ = _ := by simp [hk, Nat.mul_comm]
  omega

private theorem hub_adj : ∀ h k : Fin 3, h ≠ k → graph.Adj (hub h) (hub k) := by decide

private theorem leaf_adj :
    ∀ (h : Fin 3) (v : V), v ∈ leavesAt h → graph.Adj (hub h) v := by decide

private theorem leavesAt_subset : ∀ h : Fin 3, leavesAt h ⊆ leaves := by decide

private theorem leavesAt_card : ∀ h : Fin 3, (leavesAt h).card = 3 := by decide

private theorem leaves_other_card : ∀ h : Fin 3, (leaves \ leavesAt h).card = 6 := by decide

private theorem hub_union_card : ∀ h k : Fin 3, h ≠ k →
    (slots (hub h) ∪ slots (hub k)).card = 11 := by decide

private theorem hub_inter_card : ∀ h k : Fin 3, h ≠ k →
    (slots (hub h) ∩ slots (hub k)).card = 1 := by decide

private theorem two_hub_bound (L : Labeling) {h k : Fin 3} (hne : h ≠ k) :
    67 ≤ weight L (hub h) + weight L (hub k) := by
  have hu := label_sum_lower L _ (hub_union_card h k hne)
  have hi := label_sum_lower L _ (hub_inter_card h k hne)
  have h11 : (∑ i : Fin 11, (i.val + 1)) = 66 := by decide
  have h1 : (∑ i : Fin 1, (i.val + 1)) = 1 := by decide
  rw [h11] at hu
  rw [h1] at hi
  unfold weight
  rw [← sum_union_inter]
  omega

private theorem leaves_disjoint :
    ∀ u v : V, u ∈ leaves → v ∈ leaves → u ≠ v → Disjoint (slots u) (slots v) := by
  decide

private theorem all_leaf_bound (L : Labeling) : (∑ v ∈ leaves, weight L v) ≤ 279 := by
  have hd : (leaves : Set V).PairwiseDisjoint slots := by
    intro u hu v hv hne
    exact leaves_disjoint u v hu hv hne
  have hc : (leaves.biUnion slots).card = 18 := by decide
  have hs := label_sum_upper L _ hc
  have h18 : 25 * 18 - (∑ i : Fin 18, (i.val + 1)) = 279 := by decide
  rw [h18, sum_biUnion hd] at hs
  exact hs

private def leafVertexSlots (h : Fin 3) : Finset Slot := (leavesAt h).image Sum.inl

private def leafEdgeSlots (h : Fin 3) : Finset Slot :=
  (leavesAt h).image (fun v => Sum.inr v)

private theorem leaf_slot_split : ∀ (h : Fin 3),
    ((leavesAt h).biUnion slots) = leafVertexSlots h ∪ leafEdgeSlots h := by decide

private theorem leaf_edge_subset : ∀ h : Fin 3, leafEdgeSlots h ⊆ slots (hub h) := by decide

private theorem leaf_split_disjoint : ∀ h : Fin 3,
    Disjoint (leafVertexSlots h) (leafEdgeSlots h) := by decide

private theorem one_hub_leaf_bound (L : Labeling) (h : Fin 3) :
    (∑ v ∈ leavesAt h, weight L v) ≤ 69 + weight L (hub h) := by
  have hd : (leavesAt h : Set V).PairwiseDisjoint slots := by
    intro u hu v hv hne
    exact leaves_disjoint u v (leavesAt_subset h hu) (leavesAt_subset h hv) hne
  have hc : ∀ h : Fin 3, (leafVertexSlots h).card = 3 := by decide
  have hv := label_sum_upper L _ (hc h)
  have h3 : 25 * 3 - (∑ i : Fin 3, (i.val + 1)) = 69 := by decide
  rw [h3] at hv
  have he : (∑ s ∈ leafEdgeSlots h, label L s) ≤ weight L (hub h) :=
    sum_le_sum_of_subset (leaf_edge_subset h)
  unfold weight at *
  rw [← sum_biUnion hd, leaf_slot_split h, sum_union (leaf_split_disjoint h)]
  omega

private theorem hub_weights_injective {L : Labeling} (hL : Local L) :
    Function.Injective (fun h => weight L (hub h)) := by
  intro h k heq
  by_contra hne
  exact hL _ _ (hub_adj h k hne) heq

private theorem hub_weight_cover {L : Labeling} (hL : Local L) (hc : count L ≤ 3)
    (v : V) : ∃ h : Fin 3, weight L (hub h) = weight L v := by
  let H := (univ : Finset (Fin 3)).image (fun h => weight L (hub h))
  have hH : H.card = 3 := by
    rw [card_image_of_injective _ (hub_weights_injective hL)]
    decide
  have hsub : H ⊆ (univ : Finset V).image (weight L) := by
    intro w hw
    obtain ⟨h, _, rfl⟩ := mem_image.mp hw
    exact mem_image_of_mem _ (mem_univ (hub h))
  have heq := eq_of_subset_of_card_le hsub (by rw [hH]; exact hc)
  have hv : weight L v ∈ H := heq ▸ mem_image_of_mem (weight L) (mem_univ v)
  obtain ⟨h, _, hh⟩ := mem_image.mp hv
  exact ⟨h, hh⟩

private theorem two_smallest (f : Fin 3 → ℕ) :
    ∃ h k : Fin 3, h ≠ k ∧ (∀ t, f h ≤ f t) ∧ (∀ t, t ≠ h → f k ≤ f t) := by
  let s : Finset ℕ := univ.image f
  have hs : s.Nonempty := ⟨f 0, mem_image_of_mem f (mem_univ 0)⟩
  obtain ⟨h, _, hh⟩ := mem_image.mp (s.min'_mem hs)
  let t : Finset (Fin 3) := univ.erase h
  have ht : t.Nonempty := by
    have hcard : t.card = 2 := by simp [t]
    exact card_pos.mp (by omega)
  obtain ⟨k, hk, hkw⟩ := mem_image.mp ((t.image f).min'_mem (ht.image f))
  refine ⟨h, k, (mem_erase.mp hk).1.symm, ?_, ?_⟩
  · intro j
    rw [hh]
    exact s.min'_le _ (mem_image_of_mem f (mem_univ j))
  · intro j hj
    rw [hkw]
    exact (t.image f).min'_le _ (mem_image_of_mem f (mem_erase.mpr ⟨hj, mem_univ j⟩))

/-- Every local labeling has at least four weights, with no restrictions on
the placement of its labels. -/
private theorem four_le_count (L : Labeling) (hL : Local L) : 4 ≤ count L := by
  by_contra h
  have hc : count L ≤ 3 := by omega
  obtain ⟨p, q, hpq, hp, hq⟩ := two_smallest (fun h => weight L (hub h))
  let a := weight L (hub p)
  let b := weight L (hub q)
  have hab : 67 ≤ a + b := two_hub_bound L hpq
  have hp' : ∀ v : V, a ≤ weight L v := by
    intro v
    obtain ⟨t, ht⟩ := hub_weight_cover hL hc v
    rw [← ht]
    exact hp t
  have hq' : ∀ v ∈ leavesAt p, b ≤ weight L v := by
    intro v hv
    obtain ⟨t, ht⟩ := hub_weight_cover hL hc v
    rw [← ht]
    refine hq t ?_
    intro htp
    subst t
    exact hL _ _ (leaf_adj p v hv) ht
  have hat : 3 * b ≤ ∑ v ∈ leavesAt p, weight L v := by
    calc
      3 * b = ∑ _v ∈ leavesAt p, b := by simp [leavesAt_card]
      _ ≤ _ := sum_le_sum hq'
  have hother : 6 * a ≤ ∑ v ∈ leaves \ leavesAt p, weight L v := by
    calc
      6 * a = ∑ _v ∈ leaves \ leavesAt p, a := by simp [leaves_other_card]
      _ ≤ _ := sum_le_sum (fun v _ => hp' v)
  have htotal := all_leaf_bound L
  rw [← sum_sdiff (leavesAt_subset p)] at htotal
  have hblock : (∑ v ∈ leavesAt p, weight L v) ≤ 69 + a := one_hub_leaf_bound L p
  omega

/-- The displayed labeling uses indices one less than the positive labels. For the triangle edges the order is BC, CA, AB. -/
private def witnessIndex : Slot → Fin 24
  | .inl v => if h : v.val < 3 then v.castLE (by decide) else ⟨26 - v.val, by omega⟩
  | .inr e =>
    if e = 0 then 4 else if e = 1 then 5 else if e = 2 then 3
    else ⟨e.val + 3, by omega⟩

private theorem witness_injective : Function.Injective witnessIndex := by
  change ∀ x y : Slot, witnessIndex x = witnessIndex y → x = y
  decide

private theorem witness_surjective : Function.Surjective witnessIndex := by
  change ∀ y : Fin 24, ∃ x : Slot, witnessIndex x = y
  decide

private noncomputable def witness : Labeling :=
  Equiv.ofBijective witnessIndex ⟨witness_injective, witness_surjective⟩

private theorem witness_weights :
    ∀ v : V, weight witness v =
      if v = 0 then 35 else if v = 1 then 44 else if v = 2 then 56 else 31 := by
  decide

private theorem witness_local : Local witness := by
  unfold Local
  simp only [witness_weights]
  decide

private theorem witness_count : count witness = 4 := by
  unfold count
  rw [show weight witness = _ from funext witness_weights]
  decide

private def edgePair (e : EdgeIndex) : Sym2 V := s(start e, finish e)

private theorem edgePair_mem (e : EdgeIndex) : edgePair e ∈ graph.edgeSet :=
  graph.mem_edgeSet.mpr ⟨e, Or.inl ⟨rfl, rfl⟩⟩

private theorem edgePair_injective : Function.Injective edgePair := by
  change ∀ e f : EdgeIndex, edgePair e = edgePair f → e = f
  decide

/-- The indices enumerate the actual unordered edges of the Mathlib graph. -/
private noncomputable def edgeEquiv : EdgeIndex ≃ graph.edgeSet :=
  Equiv.ofBijective (fun e => ⟨edgePair e, edgePair_mem e⟩) <| by
    constructor
    · intro e f he
      exact edgePair_injective (congrArg Subtype.val he)
    · rintro ⟨⟨u, v⟩, huv⟩
      obtain ⟨e, he | he⟩ := graph.mem_edgeSet.mp huv
      · exact ⟨e, Subtype.ext (by simp [edgePair, he.1, he.2])⟩
      · exact ⟨e, Subtype.ext (by simp [edgePair, he.1, he.2, Sym2.eq_swap])⟩

private theorem edgeEquiv_incidence (e : EdgeIndex) (v : V) :
    e ∈ incident v ↔ (edgeEquiv e).val ∈ graph.incidenceSet v := by
  rw [SimpleGraph.edge_mem_incidenceSet_iff]
  change e ∈ incident v ↔ v ∈ edgePair e
  simp [incident, edgePair, Sym2.mem_iff, eq_comm]

private theorem reaches_from_zero :
    ∀ v : V, v = 0 ∨ graph.Adj 0 v ∨ ∃ u : V, graph.Adj 0 u ∧ graph.Adj u v := by
  decide

private theorem graph_connected : graph.Connected := by
  refine graph.connected_iff_exists_forall_reachable.mpr ⟨0, fun v => ?_⟩
  rcases reaches_from_zero v with rfl | h | ⟨u, hu, hv⟩
  · exact SimpleGraph.Reachable.rfl
  · exact h.reachable
  · exact hu.reachable.trans hv.reachable

private def color (v : V) : Fin 3 :=
  if h : v.val < 3 then ⟨v.val, h⟩ else ⟨((start v).val + 1) % 3, by omega⟩

private theorem color_valid : ∀ u v : V, graph.Adj u v → color u ≠ color v := by decide

private theorem graph_chromaticNumber : graph.chromaticNumber = 3 := by
  apply le_antisymm
  · exact SimpleGraph.chromaticNumber_le_iff_colorable.mpr
      ⟨SimpleGraph.Coloring.mk color (fun h => color_valid _ _ h)⟩
  · exact SimpleGraph.le_chromaticNumber_of_pairwise_adj (by simp) hub hub_adj

/-- Adding one to a finite index gives exactly the inclusive label interval. -/
private def labelIntervalEquiv (n : ℕ) : Fin n ≃ Set.Icc (1 : ℕ) n where
  toFun i := ⟨i.val + 1, Nat.succ_pos _, i.isLt⟩
  invFun x := ⟨x.val - 1, by have := x.prop.2; have := x.prop.1; omega⟩
  left_inv i := Fin.ext (by simp)
  right_inv x := Subtype.ext (by have := x.prop.1; dsimp; omega)

/-- A bijection from the vertex and edge types to the inclusive label interval. -/
private abbrev GraphLabeling {α : Type} (G : SimpleGraph α) :=
  (α ⊕ G.edgeSet) ≃ Set.Icc (1 : ℕ) (Nat.card α + Nat.card G.edgeSet)

/-- The vertex label plus the labels on its Mathlib incident edges. -/
private noncomputable def graphWeight {α : Type} [Finite α] (G : SimpleGraph α)
    (L : GraphLabeling G) (v : α) : ℕ := by
  classical
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  exact (L (.inl v)).val +
    ∑ e ∈ (univ : Finset G.edgeSet).filter (fun e => e.val ∈ G.incidenceSet v), (L (.inr e)).val

private def GraphLocal {α : Type} [Finite α] (G : SimpleGraph α) (L : GraphLabeling G) : Prop :=
  ∀ u v, G.Adj u v → graphWeight G L u ≠ graphWeight G L v

private noncomputable def graphCount {α : Type} [Finite α] (G : SimpleGraph α)
    (L : GraphLabeling G) : ℕ := by
  letI : Fintype α := Fintype.ofFinite α
  exact (univ.image (graphWeight G L)).card

/-- The minimum over the proper local antimagic total labelings is attained. -/
def HasLATNumber {α : Type} [Finite α] (G : SimpleGraph α) (n : ℕ) : Prop :=
  (∀ L : GraphLabeling G, GraphLocal G L → n ≤ graphCount G L) ∧
  ∃ L : GraphLabeling G, GraphLocal G L ∧ graphCount G L = n

private theorem graph_label_card : Nat.card V + Nat.card graph.edgeSet = 24 := by
  rw [← Nat.card_congr edgeEquiv]
  simp

private noncomputable def slotEquiv : Slot ≃ (V ⊕ graph.edgeSet) :=
  Equiv.sumCongr (Equiv.refl _) edgeEquiv

private noncomputable def pullLabel (L : GraphLabeling graph) : Labeling :=
  slotEquiv.trans (L.trans ((labelIntervalEquiv _).symm.trans (finCongr graph_label_card)))

private noncomputable def pushLabel (L : Labeling) : GraphLabeling graph :=
  slotEquiv.symm.trans (L.trans ((finCongr graph_label_card).symm.trans (labelIntervalEquiv _)))

private theorem pull_pushLabel (L : Labeling) : pullLabel (pushLabel L) = L := by
  ext s
  simp [pullLabel, pushLabel]

private theorem pullLabel_vertex (L : GraphLabeling graph) (v : V) :
    (L (.inl v)).val = label (pullLabel L) (.inl v) := by
  change (L (.inl v)).val = (L (.inl v)).val - 1 + 1
  have h := (L (.inl v)).prop.1
  omega

private theorem pullLabel_edge (L : GraphLabeling graph) (e : EdgeIndex) :
    (L (.inr (edgeEquiv e))).val = label (pullLabel L) (.inr e) := by
  change (L (.inr (edgeEquiv e))).val = (L (.inr (edgeEquiv e))).val - 1 + 1
  have h := (L (.inr (edgeEquiv e))).prop.1
  omega

open scoped Classical in
private theorem graphWeight_reindex {α ι : Type} [Finite α] [Fintype ι]
    (G : SimpleGraph α) (E : ι ≃ G.edgeSet) (L : GraphLabeling G) (v : α) :
    graphWeight G L v = (L (.inl v)).val +
      ∑ e : ι, if (E e).val ∈ G.incidenceSet v then (L (.inr (E e))).val else 0 := by
  classical
  let : Fintype G.edgeSet := Fintype.ofFinite _
  unfold graphWeight
  rw [sum_filter]
  apply congrArg ((L (.inl v)).val + ·)
  exact (Fintype.sum_equiv E _ _ (fun _ => rfl)).symm

/-- Equality of the indexed weight and the Mathlib weight. The filter
by endpoint membership restricts the sum to the incident edges. -/
private theorem graphWeight_eq (L : GraphLabeling graph) (v : V) :
    graphWeight graph L v = weight (pullLabel L) v := by
  have hnot : Sum.inl v ∉ (incident v).image (Sum.inr : EdgeIndex → Slot) := by simp
  rw [weight, slots, sum_insert hnot, sum_image Sum.inr_injective.injOn,
    graphWeight_reindex graph edgeEquiv, pullLabel_vertex]
  apply congrArg (label (pullLabel L) (.inl v) + ·)
  calc
    _ = ∑ e : EdgeIndex, if e ∈ incident v then label (pullLabel L) (.inr e) else 0 := by
      apply sum_congr rfl
      intro e _
      rw [pullLabel_edge]
      split_ifs with h₁ h₂ h₂
      · rfl
      · exact (h₂ ((edgeEquiv_incidence e v).mpr h₁)).elim
      · exact (h₁ ((edgeEquiv_incidence e v).mp h₂)).elim
      · rfl
    _ = _ := by rw [← sum_filter, filter_univ_mem]

private theorem graph_four_le_count (L : GraphLabeling graph) (hL : GraphLocal graph L) :
    4 ≤ graphCount graph L := by
  have hw : graphWeight graph L = weight (pullLabel L) := funext (graphWeight_eq L)
  have h : Local (pullLabel L) := by
    simpa only [GraphLocal, Local, hw] using hL
  have hc : graphCount graph L = count (pullLabel L) := by
    unfold graphCount count
    rw [hw]
    congr 2
    ext v
    simp
  rw [hc]
  exact four_le_count _ h

private theorem graph_lat_four : HasLATNumber graph 4 := by
  refine ⟨graph_four_le_count, pushLabel witness, ?_, ?_⟩
  · have hw : graphWeight graph (pushLabel witness) = weight witness := by
      funext v
      rw [graphWeight_eq, pull_pushLabel]
    simpa only [GraphLocal, Local, hw] using witness_local
  · have hw : graphWeight graph (pushLabel witness) = weight witness := by
      funext v
      rw [graphWeight_eq, pull_pushLabel]
    unfold graphCount
    rw [hw]
    rw [← witness_count]
    unfold count
    congr 2
    ext v
    simp

private noncomputable def isoPullLabel {α β : Type} {G : SimpleGraph α} {H : SimpleGraph β}
    (f : G ≃g H) (L : GraphLabeling H) : GraphLabeling G :=
  (Equiv.sumCongr f.toEquiv f.mapEdgeSet).trans
    (L.trans (Equiv.subtypeEquivRight (fun _ => by
      rw [Nat.card_congr f.toEquiv, Nat.card_congr f.mapEdgeSet])))

private theorem iso_graphWeight {α β : Type} [Finite α] [Finite β]
    {G : SimpleGraph α} {H : SimpleGraph β} (f : G ≃g H)
    (L : GraphLabeling H) (v : α) :
    graphWeight H L (f v) = graphWeight G (isoPullLabel f L) v := by
  classical
  let : Fintype G.edgeSet := Fintype.ofFinite _
  rw [graphWeight_reindex H f.mapEdgeSet]
  unfold graphWeight
  rw [sum_filter]
  apply congrArg ((L (.inl (f v))).val + ·)
  apply sum_congr rfl
  intro e _
  have he : (f.mapEdgeSet e).val ∈ H.incidenceSet (f v) ↔ e.val ∈ G.incidenceSet v := by
    rw [H.edge_mem_incidenceSet_iff, G.edge_mem_incidenceSet_iff]
    change f v ∈ Sym2.map f e.val ↔ v ∈ e.val
    simp [Sym2.mem_map, f.injective.eq_iff]
  simp only [he]
  rfl

private theorem iso_graphCount {α β : Type} [Finite α] [Finite β]
    {G : SimpleGraph α} {H : SimpleGraph β} (f : G ≃g H) (L : GraphLabeling H) :
    graphCount H L = graphCount G (isoPullLabel f L) := by
  classical
  let : Fintype α := Fintype.ofFinite α
  let : Fintype β := Fintype.ofFinite β
  have hw : graphWeight G (isoPullLabel f L) = graphWeight H L ∘ f :=
    funext fun v => (iso_graphWeight f L v).symm
  unfold graphCount
  rw [hw, ← image_image, image_univ_of_surjective f.surjective]

private theorem iso_graphLocal {α β : Type} [Finite α] [Finite β]
    {G : SimpleGraph α} {H : SimpleGraph β} (f : G ≃g H) (L : GraphLabeling H) :
    GraphLocal H L ↔ GraphLocal G (isoPullLabel f L) := by
  constructor
  · intro h u v huv
    rw [← iso_graphWeight, ← iso_graphWeight]
    exact h _ _ (f.map_adj_iff.mpr huv)
  · intro h u v huv
    obtain ⟨u, rfl⟩ := f.surjective u
    obtain ⟨v, rfl⟩ := f.surjective v
    rw [iso_graphWeight, iso_graphWeight]
    exact h _ _ (f.map_adj_iff.mp huv)

private theorem hasLATNumber_of_iso {α β : Type} [Finite α] [Finite β]
    {G : SimpleGraph α} {H : SimpleGraph β} (f : G ≃g H) {n : ℕ}
    (h : HasLATNumber G n) : HasLATNumber H n := by
  obtain ⟨hlower, L, hL, heq⟩ := h
  constructor
  · intro M hM
    rw [iso_graphCount f]
    exact hlower _ ((iso_graphLocal f M).mp hM)
  · refine ⟨isoPullLabel f.symm L, (iso_graphLocal f.symm L).mp hL, ?_⟩
    rw [← iso_graphCount f.symm, heq]

/-- The disjoint union of a family on the dependent sum of its vertex types. -/
def disjointUnion {ι : Type} {β : ι → Type} (G : ∀ i, SimpleGraph (β i)) :
    SimpleGraph (Σ i, β i) :=
  ⨆ i, (G i).map (Function.Embedding.sigmaMk i)

/-- The disjoint union of a singleton family is isomorphic to its member. -/
private def singletonUnionIso {α : Type} (G : SimpleGraph α) :
    G ≃g disjointUnion (ι := Unit) (β := fun _ => α) (fun _ => G) where
  toEquiv := (Equiv.uniqueSigma (α := Unit) (fun _ => α)).symm
  map_rel_iff' := by
    intro u v
    change (disjointUnion (fun _ : Unit => G)).Adj ⟨(), u⟩ ⟨(), v⟩ ↔ G.Adj u v
    rw [disjointUnion, SimpleGraph.iSup_adj]
    constructor
    · rintro ⟨⟨⟩, h⟩
      exact SimpleGraph.map_adj_apply.mp h
    · exact fun h => ⟨(), SimpleGraph.map_adj_apply.mpr h⟩

private theorem graph_unicyclic : IsUnicyclic graph := by
  refine ⟨graph_connected, ?_⟩
  exact (Nat.card_congr edgeEquiv).symm

/-- Connected unicyclic tripartite graphs in the sense of Conjecture 3.1. -/
private def InClass {α : Type} [Finite α] (G : SimpleGraph α) : Prop :=
  IsUnicyclic G ∧ G.chromaticNumber = 3

private theorem graph_in_class : InClass graph :=
  ⟨graph_unicyclic, graph_chromaticNumber⟩

private def ConnectedClause : Prop :=
  ∀ (α : Type) [Finite α] (G : SimpleGraph α), InClass G → HasLATNumber G 3

private def UnionClause : Prop :=
  ∀ (ι : Type) [Finite ι] (β : ι → Type) [∀ i, Finite (β i)]
    (G : ∀ i, SimpleGraph (β i)), (∀ i, InClass (G i)) → HasLATNumber (disjointUnion G) 3

/-- Both assertions of Lau's Conjecture 3.1, arXiv:2612.16288v1, p. 13. -/
def claim : Prop := ConnectedClause ∧ UnionClause

private theorem lat_number_unique {α : Type} [Finite α] {G : SimpleGraph α} {m n : ℕ}
    (hm : HasLATNumber G m) (hn : HasLATNumber G n) : m = n := by
  obtain ⟨hmLower, L, hL, hmCard⟩ := hm
  obtain ⟨hnLower, M, hM, hnCard⟩ := hn
  exact le_antisymm (hnCard ▸ hmLower M hM) (hmCard ▸ hnLower L hL)

private theorem singleton_union_lat_four :
    HasLATNumber (disjointUnion (ι := Unit) (β := fun _ => V) (fun _ => graph)) 4 :=
  hasLATNumber_of_iso (singletonUnionIso graph) graph_lat_four

/-- The one-member union has minimum four, contradicting the second sentence. -/
theorem result : ¬ claim := by
  intro h
  have hThree := h.2 Unit (fun _ => V) (fun _ => graph) (fun _ => graph_in_class)
  exact Nat.succ_ne_self 3 (lat_number_unique singleton_union_lat_four hThree)

end D5.S3.Combinatorics.EdgeLabeling.LauConjecture31Refutation
