import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! Readout of a six-cycle chain from packed placements. -/

namespace YoshidaCycleProbe

/-- The values on diagonal pairs are immaterial. -/
abbrev Coloring (n : ℕ) := Sym2 (Fin n) → Bool

def Monochromatic {n : ℕ} (c : Coloring n) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ b : Bool, ∀ e ∈ G.edgeSet, c e = b

def HasCycle {n : ℕ} (c : Coloring n) : Prop :=
  ∃ f : Fin 6 ↪ Fin n, Monochromatic c ((SimpleGraph.cycleGraph 6).map f)

/-- Yoshida's chain with the links represented by subgraphs of the complete host. -/
def HasChain {n : ℕ} (c : Coloring n) : Prop :=
  ∃ L : Fin 6 → (⊤ : SimpleGraph (Fin n)).Subgraph,
    (∀ i, Nat.card (L i).edgeSet = i.val + 1) ∧
    (∀ i, Monochromatic c (L i).spanningCoe) ∧
    (∀ i j, i ≠ j → Disjoint (L i).edgeSet (L j).edgeSet) ∧
    (∀ i : Fin 5, Nonempty ((L i.castSucc).coe.Copy (L i.succ).coe)) ∧
    Nonempty ((L 5).coe ≃g SimpleGraph.cycleGraph 6)

def cycleEdge (i : Fin 6) : Sym2 (Fin 6) := s(i, i + 1)

private theorem cycleEdge_injective : Function.Injective cycleEdge := by decide

private theorem cycle_adj (a b : Fin 6) :
    (SimpleGraph.cycleGraph 6).Adj a b ↔ b = a + 1 ∨ a = b + 1 := by
  decide +revert

def slice (s : Finset (Fin 6)) : SimpleGraph (Fin 6) where
  Adj a b := (a ∈ s ∧ b = a + 1) ∨ (b ∈ s ∧ a = b + 1)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => (show a ≠ a + 1 by decide +revert) (h.elim And.right And.right)⟩

private theorem slice_mem_edge (s : Finset (Fin 6)) (e : Sym2 (Fin 6)) :
    e ∈ (slice s).edgeSet ↔ ∃ i ∈ s, cycleEdge i = e := by
  induction e using Sym2.inductionOn with
  | hf a b =>
    change (a ∈ s ∧ b = a + 1) ∨ (b ∈ s ∧ a = b + 1) ↔ _
    constructor
    · rintro (⟨ha, rfl⟩ | ⟨hb, rfl⟩)
      · exact ⟨a, ha, rfl⟩
      · exact ⟨b, hb, Sym2.eq_swap⟩
    · rintro ⟨i, hi, he⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hi, rfl⟩
      · exact Or.inr ⟨hi, rfl⟩

private theorem slice_card (s : Finset (Fin 6)) :
    Nat.card (slice s).edgeSet = s.card := by
  have he : (slice s).edgeSet = ↑(s.image cycleEdge) := by
    ext e
    simpa only [Finset.mem_coe, Finset.mem_image] using slice_mem_edge s e
  rw [he, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ cycleEdge_injective]

private theorem slice_univ : slice Finset.univ = SimpleGraph.cycleGraph 6 := by
  ext a b
  simpa only [slice, Finset.mem_univ, true_and] using (cycle_adj a b).symm

private theorem slice_le {s t : Finset (Fin 6)} (h : s ⊆ t) : slice s ≤ slice t :=
  fun _ _ h' => h'.imp (fun p => ⟨h p.1, p.2⟩) (fun p => ⟨h p.1, p.2⟩)

def placedEdge {n : ℕ} (f : Fin 6 → Fin n) (i : Fin 6) : Sym2 (Fin n) :=
  s(f i, f (i + 1))

private theorem placed_mem_edge {n : ℕ} (s : Finset (Fin 6)) (f : Fin 6 ↪ Fin n)
    (e : Sym2 (Fin n)) :
    e ∈ ((slice s).map f).edgeSet ↔ ∃ i ∈ s, placedEdge f i = e := by
  rw [SimpleGraph.edgeSet_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rcases (slice_mem_edge s d).mp hd with ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨cycleEdge i, (slice_mem_edge s _).mpr ⟨i, hi, rfl⟩, rfl⟩

/-- A row gives a nested family of cycle slices and independent placements. -/
structure Row where
  masks : Fin 6 → Finset (Fin 6)
  place : Fin 6 → Fin 6 → Fin 8
  color : Fin 6 → Bool

def decode (mask placement colors : ℕ) : Row where
  masks j := Finset.univ.filter (fun i => mask.testBit (6 * j.val + i.val))
  place j i := Fin.ofNat 8 (placement >>> (18 * j.val + 3 * i.val))
  color j := colors.testBit j.val

def Valid (r : Row) : Prop :=
  (∀ j, (r.masks j).card = j.val + 1) ∧
  (∀ j : Fin 5, r.masks j.castSucc ⊆ r.masks j.succ) ∧
  (∀ j, Function.Injective (r.place j)) ∧
  (∀ j k, j ≠ k → ∀ i ∈ r.masks j, ∀ x ∈ r.masks k,
    placedEdge (r.place j) i ≠ placedEdge (r.place k) x)

instance (r : Row) : Decidable (Valid r) := by
  unfold Valid
  infer_instance

def Fits (c : Coloring 8) (r : Row) : Prop :=
  ∀ j i, i ∈ r.masks j → c (placedEdge (r.place j) i) = r.color j

instance (c : Coloring 8) (r : Row) : Decidable (Fits c r) := by
  unfold Fits
  infer_instance

private def placeCopy {n : ℕ} (G : SimpleGraph (Fin 6)) (f : Fin 6 ↪ Fin n) :
    G.Copy (⊤ : SimpleGraph (Fin n)) :=
  ⟨⟨f, fun h => (show f _ ≠ f _ from f.injective.ne h.ne)⟩, f.injective⟩

private theorem placeCopy_edges {n : ℕ} (G : SimpleGraph (Fin 6)) (f : Fin 6 ↪ Fin n) :
    (placeCopy G f).toSubgraph.edgeSet = (G.map f).edgeSet := by
  rw [SimpleGraph.Copy.toSubgraph, SimpleGraph.Subgraph.edgeSet_map,
    SimpleGraph.Subgraph.edgeSet_top, SimpleGraph.edgeSet_map]
  rfl

theorem row_sound {c : Coloring 8} {r : Row} (h : Valid r) (hc : Fits c r) :
    HasChain c := by
  let f : Fin 6 → Fin 6 ↪ Fin 8 := fun j => ⟨r.place j, h.2.2.1 j⟩
  let G := fun j => slice (r.masks j)
  let g := fun j => placeCopy (G j) (f j)
  have hedges (j : Fin 6) : (g j).toSubgraph.edgeSet = ((G j).map (f j)).edgeSet :=
    placeCopy_edges _ _
  refine ⟨fun j => (g j).toSubgraph, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [hedges j, SimpleGraph.edgeSet_map]
    have hcard := Nat.card_congr (Equiv.Set.image (f j).sym2Map (G j).edgeSet
      (f j).sym2Map.injective).symm
    exact hcard.trans ((slice_card _).trans (h.1 j))
  · intro j
    refine ⟨r.color j, fun e he => ?_⟩
    rw [SimpleGraph.Subgraph.edgeSet_spanningCoe, hedges j] at he
    rcases (placed_mem_edge _ _ _).mp he with ⟨i, hi, rfl⟩
    exact hc j i hi
  · intro j k hjk
    rw [hedges j, hedges k]
    refine Set.disjoint_left.mpr (fun e he hf => ?_)
    rcases (placed_mem_edge _ _ _).mp he with ⟨i, hi, rfl⟩
    rcases (placed_mem_edge _ _ _).mp hf with ⟨x, hx, hEq⟩
    exact h.2.2.2 j k hjk i hi x hx hEq.symm
  · intro j
    have next := SimpleGraph.Copy.ofLE (G j.castSucc) (G j.succ) (slice_le (h.2.1 j))
    exact ⟨(g j.succ).isoToSubgraph.toCopy.comp
      (next.comp (g j.castSucc).isoToSubgraph.symm.toCopy)⟩
  · have hs : G 5 = SimpleGraph.cycleGraph 6 := by
      have := Finset.eq_univ_of_card (r.masks 5) (by simpa using h.1 5)
      change slice (r.masks 5) = SimpleGraph.cycleGraph 6
      rw [this, slice_univ]
    exact ⟨(g 5).isoToSubgraph.symm.trans (hs ▸ SimpleGraph.Iso.refl)⟩

theorem chain_has_cycle {n : ℕ} {c : Coloring n} (h : HasChain c) : HasCycle c := by
  rcases h with ⟨L, _, hm, _, _, ⟨iso⟩⟩
  let g := iso.symm.toEmbedding.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨g, ?_⟩
  rcases hm 5 with ⟨b, hb⟩
  refine ⟨b, fun e he => hb e ?_⟩
  rw [SimpleGraph.edgeSet_map] at he
  rcases he with ⟨e, he, rfl⟩
  rw [SimpleGraph.Subgraph.edgeSet_spanningCoe, ← (L 5).image_coe_edgeSet_coe]
  refine ⟨Sym2.map iso.symm e, ?_, ?_⟩
  · induction e using Sym2.inductionOn with
    | hf u v => exact iso.symm.toCopy.toHom.map_adj he
  · induction e using Sym2.inductionOn with
    | hf u v => rfl

def avoider : Coloring 7 := Sym2.lift ⟨fun a b =>
  (a.val < 5) == (b.val < 5), fun a b => by simp [BEq.comm]⟩

private def side (v : Fin 7) : Bool := decide (v.val < 5)

private theorem small_side {k : ℕ} (f : Fin k → Fin 7) (hf : Function.Injective f)
    (h : ∀ i, side (f i) = false) : k ≤ 2 := by
  let g : Fin k → Fin 2 := fun i => ⟨(f i).val - 5, by have hi := (f i).isLt; omega⟩
  have hg : Function.Injective g := by
    intro a b hab
    apply hf
    apply Fin.ext
    have ha : 5 ≤ (f a).val := by simpa [side] using h a
    have hb : 5 ≤ (f b).val := by simpa [side] using h b
    have he := congrArg Fin.val hab
    change (f a).val - 5 = (f b).val - 5 at he
    omega
  simpa using Fintype.card_le_of_injective g hg

private theorem large_side {k : ℕ} (f : Fin k → Fin 7) (hf : Function.Injective f)
    (h : ∀ i, side (f i) = true) : k ≤ 5 := by
  let g : Fin k → Fin 5 := fun i => ⟨(f i).val, by simpa [side] using h i⟩
  have hg : Function.Injective g := by
    intro a b hab
    have he := congrArg (fun x : Fin 5 => x.val) hab
    exact hf (Fin.ext he)
  simpa using Fintype.card_le_of_injective g hg

private def evenSlot (i : Fin 3) : Fin 6 := ⟨2 * i.val, by omega⟩
private def oddSlot (i : Fin 3) : Fin 6 := ⟨2 * i.val + 1, by omega⟩

private theorem evenSlot_injective : Function.Injective evenSlot := by decide
private theorem oddSlot_injective : Function.Injective oddSlot := by decide

private theorem constant_sides : ∀ p : Fin 6 → Bool,
    (∀ i : Fin 6, (p i == p (i + 1)) = true) → ∀ i, p i = p 0 := by decide

private theorem alternating_sides : ∀ p : Fin 6 → Bool,
    (∀ i : Fin 6, (p i == p (i + 1)) = false) →
    (∀ i, p (evenSlot i) = false) ∨ (∀ i, p (oddSlot i) = false) := by decide

private theorem avoider_has_no_placement (f : Fin 6 → Fin 7) (hf : Function.Injective f) :
    ¬∃ b : Bool, ∀ i : Fin 6, avoider (placedEdge f i) = b := by
  rintro ⟨b, h⟩
  change ∀ i : Fin 6, (side (f i) == side (f (i + 1))) = b at h
  cases b
  · rcases alternating_sides (side ∘ f) h with h' | h'
    · have := small_side (f ∘ evenSlot) (hf.comp evenSlot_injective) h'
      omega
    · have := small_side (f ∘ oddSlot) (hf.comp oddSlot_injective) h'
      omega
  · have heq := constant_sides (side ∘ f) h
    cases hb : side (f 0)
    · have := small_side f hf (fun i => (heq i).trans hb)
      omega
    · have := large_side f hf (fun i => (heq i).trans hb)
      omega

theorem k7_avoids_cycle : ¬ HasCycle avoider := by
  rintro ⟨f, b, h⟩
  refine avoider_has_no_placement f f.injective ⟨b, fun i => h _ ?_⟩
  rw [← slice_univ]
  exact (placed_mem_edge _ _ _).mpr ⟨i, Finset.mem_univ _, rfl⟩

/--
info: 'YoshidaCycleProbe.row_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms row_sound

/--
info: 'YoshidaCycleProbe.chain_has_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chain_has_cycle

/--
info: 'YoshidaCycleProbe.k7_avoids_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms k7_avoids_cycle

end YoshidaCycleProbe
