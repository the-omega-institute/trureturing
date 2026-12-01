/- GID: D5/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CycleSystems/GraphicCycleSystem
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cycle systems on actual edges of finite simple graphs. -/

import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Powerset

/-! Corry et al., arXiv:2509.11460v1, Definitions 3.1 and 3.3 on graphic circuits. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.CorryCycleSystems

open SimpleGraph
open scoped Sym2

variable {V : Type} {α : Type} {E : Type}

/-- The edge set of a simple closed cycle in the graph. -/
def Circuit [DecidableEq V] (G : SimpleGraph V) (C : Finset (Sym2 V)) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.edges.toFinset = C

def IsUnionOfCircuits [DecidableEq V] (G : SimpleGraph V) (A : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ A, ∃ C ⊆ A, Circuit G C ∧ e ∈ C

def UniqueUnion (F : Finset (Finset E)) : Set E :=
  {e | ∃! A, A ∈ F ∧ e ∈ A}

noncomputable def corank (G : SimpleGraph V) : ℕ :=
  Nat.card G.edgeSet + Nat.card G.ConnectedComponent - Nat.card V

def IsCycleSystem [DecidableEq V] (G : SimpleGraph V)
    (F : Finset (Finset (Sym2 V))) : Prop :=
  F.card = corank G ∧ (∀ A ∈ F, IsUnionOfCircuits G A) ∧
    ∀ S ⊆ F, S.Nonempty → ∃ C, Circuit G C ∧ (C : Set (Sym2 V)) ⊆ UniqueUnion S

abbrev CycleSystems [DecidableEq V] (G : SimpleGraph V) :=
  {F : Finset (Finset (Sym2 V)) // IsCycleSystem G F}

noncomputable def cycleSystemCount [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  Nat.card (CycleSystems G)

private theorem corank_connected {G : SimpleGraph V} (h : G.Connected) :
    corank G = Nat.card G.edgeSet + 1 - Nat.card V := by
  have : Subsingleton G.ConnectedComponent := h.preconnected.subsingleton_connectedComponent
  have : Nonempty G.ConnectedComponent := by
    obtain ⟨v⟩ := h.nonempty
    exact ⟨G.connectedComponentMk v⟩
  simp [corank, Nat.card_unique]

private theorem circuit_subgraph [DecidableEq V] {G : SimpleGraph V} {C : Finset (Sym2 V)}
    (h : Circuit G C) :
    ∃ H ≤ G, H.edgeSet = (C : Set (Sym2 V)) ∧ H.IsCycles ∧ C.Nonempty := by
  obtain ⟨v, p, hp, rfl⟩ := h
  refine ⟨p.toSubgraph.spanningCoe, p.toSubgraph.spanningCoe_le, ?_, hp.isCycles_spanningCoe_toSubgraph, ?_⟩
  · simp [Walk.edgeSet_toSubgraph, Walk.edgeSet]
  · cases p with
    | nil => exact (hp.not_nil (by simp)).elim
    | cons h p => simp [Walk.edges_cons]

private theorem triangle_circuit [DecidableEq V] {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) :
    Circuit G {s(x,y), s(y,z), s(z,x)} := by
  refine ⟨x, .cons hxy (.cons hyz (.cons hzx .nil)), ?_, ?_⟩
  · simp [Walk.cons_isCycle_iff, Walk.isPath_def, hxy.ne, hyz.ne, hzx.ne, Ne.symm]
  · simp

private theorem quadrilateral_circuit [DecidableEq V] {G : SimpleGraph V} {x y z w : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzw : G.Adj z w) (hwx : G.Adj w x)
    (hxz : x ≠ z) (hyw : y ≠ w) :
    Circuit G {s(x,y), s(y,z), s(z,w), s(w,x)} := by
  refine ⟨x, .cons hxy (.cons hyz (.cons hzw (.cons hwx .nil))), ?_, ?_⟩
  · simp [Walk.cons_isCycle_iff, Walk.isPath_def, hxy.ne, hyz.ne, hzw.ne,
      hwx.ne, hxz, hyw, Ne.symm]
  · simp

section Blocks
variable [DecidableEq α] [DecidableEq E]

private def blocks (P : α → Finset E) (s : Finset α) : Finset E :=
  s.biUnion P

omit [DecidableEq α] in
private theorem mem_blocks {P : α → Finset E} {s : Finset α} {e : E} :
    e ∈ blocks P s ↔ ∃ i ∈ s, e ∈ P i :=
  Finset.mem_biUnion

private theorem mem_blocks_iff {P : α → Finset E}
    (hd : Pairwise (fun i j => Disjoint (P i) (P j))) {s : Finset α}
    {i : α} {e : E} (he : e ∈ P i) :
    e ∈ blocks P s ↔ i ∈ s := by
  constructor
  · intro h
    obtain ⟨j, hj, hej⟩ := mem_blocks.mp h
    have : i = j := by
      by_contra hij
      exact Finset.disjoint_left.mp (hd hij) he hej
    simpa [this] using hj
  · exact fun hi => mem_blocks.mpr ⟨i, hi, he⟩

private theorem blocks_injective {P : α → Finset E}
    (hd : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hn : ∀ i, (P i).Nonempty) : Function.Injective (blocks P) := by
  intro s t h
  ext i
  obtain ⟨e, he⟩ := hn i
  rw [← mem_blocks_iff hd he, h, mem_blocks_iff hd he]

private theorem uniqueUnion_image_blocks {P : α → Finset E}
    (hd : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hn : ∀ i, (P i).Nonempty) (S : Finset (Finset α)) {i : α} {e : E} (he : e ∈ P i) :
    e ∈ UniqueUnion (S.image (blocks P)) ↔ i ∈ UniqueUnion S := by
  change (∃! A, A ∈ S.image (blocks P) ∧ e ∈ A) ↔ (∃! s, s ∈ S ∧ i ∈ s)
  constructor
  · rintro ⟨A, ⟨hA, heA⟩, hu⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hA
    refine ⟨s, ⟨hs, (mem_blocks_iff hd he).mp heA⟩, ?_⟩
    rintro t ⟨ht, hit⟩
    exact blocks_injective hd hn (hu _ ⟨Finset.mem_image_of_mem _ ht, (mem_blocks_iff hd he).mpr hit⟩)
  · rintro ⟨s, ⟨hs, hi⟩, hu⟩
    refine ⟨blocks P s, ⟨Finset.mem_image_of_mem _ hs, (mem_blocks_iff hd he).mpr hi⟩, ?_⟩
    rintro A ⟨hA, heA⟩
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hA
    exact congrArg (blocks P) (hu _ ⟨ht, (mem_blocks_iff hd he).mp heA⟩)

end Blocks

private theorem image_injective {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) : Function.Injective (Finset.image f) := by
  intro s t h
  ext x
  simpa only [Finset.mem_image, hf.eq_iff, exists_eq_right] using
    (show f x ∈ s.image f ↔ f x ∈ t.image f by rw [h])

private theorem exists_subset_image_eq {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} {T : Finset α} {S : Finset β} (hS : S ⊆ T.image f) :
    ∃ U ⊆ T, U.image f = S := by
  classical
  refine ⟨T.filter (fun i => f i ∈ S), Finset.filter_subset _ _, ?_⟩
  ext y
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨i, ⟨_, hi⟩, rfl⟩
    exact hi
  · intro hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hS hy)
    exact ⟨i, ⟨hi, hy⟩, rfl⟩

end D5.S3.Combinatorics.Graph.CorryCycleSystems
