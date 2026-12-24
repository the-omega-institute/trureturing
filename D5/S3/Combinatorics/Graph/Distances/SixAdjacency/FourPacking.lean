/- GID: D5/S3/Combinatorics/Graph/Distances/SixAdjacency/FourPacking
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/SixAdjacency/FourPacking
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four-point packings and their pair counts. -/

module

public import D5.S3.Combinatorics.Graph.Distances.SixAdjacency.TransversalDesign
public import Mathlib.Data.Finset.Powerset

/-! # Four-point packings and their pair counts -/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.SixAdjacency.Packing

structure FourPacking (V : Type) where
  Index : Type
  finite : Fintype Index
  blocks : Index → Finset V
  card_blocks : ∀ b, (blocks b).card = 4
  shared_pair : ∀ {b c x y}, x ≠ y → x ∈ blocks b → y ∈ blocks b →
    x ∈ blocks c → y ∈ blocks c → b = c

namespace FourPacking

variable {V W : Type}

def count (P : FourPacking V) : ℕ := @Fintype.card P.Index P.finite

def empty (V : Type) : FourPacking V where
  Index := Fin 0
  finite := inferInstance
  blocks b := b.elim0
  card_blocks b := b.elim0
  shared_pair := fun {b} => b.elim0

@[simp] theorem count_empty (V : Type) : (empty V).count = 0 := by
  exact Fintype.card_fin 0

def map (P : FourPacking V) (e : V ↪ W) : FourPacking W where
  Index := P.Index
  finite := P.finite
  blocks b := (P.blocks b).map e
  card_blocks b := by rw [Finset.card_map, P.card_blocks]
  shared_pair := by
    intro b c x y hxy hxb hyb hxc hyc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hxb
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hyb
    exact P.shared_pair (fun h => hxy (congrArg e h)) hv hw
      (Finset.mem_map' e |>.mp hxc) (Finset.mem_map' e |>.mp hyc)

@[simp] theorem count_map (P : FourPacking V) (e : V ↪ W) :
    (P.map e).count = P.count := rfl

def groupEmbedding (R : Type) (i : Fin 4) : R ↪ Fin 4 × R :=
  ⟨fun r => (i, r), fun _ _ h => congrArg Prod.snd h⟩

private theorem mem_group_map {R : Type} {i : Fin 4} {s : Finset R}
    {z : Fin 4 × R} (h : z ∈ s.map (groupEmbedding R i)) :
    z.1 = i ∧ z.2 ∈ s := by
  obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp h
  exact ⟨rfl, hr⟩

def layerBlocks {R I : Type} [CommRing R] [DecidableEq R] (B : I → Finset R) :
    (R × R) ⊕ (Fin 4 × I) → Finset (Fin 4 × R)
  | .inl p => block p
  | .inr (i, b) => (B b).map (groupEmbedding R i)

def layer {R : Type} [CommRing R] [DecidableEq R] [Fintype R]
    {u : R} (hu : 2 * u = 1) (P : FourPacking R) : FourPacking (Fin 4 × R) where
  Index := (R × R) ⊕ (Fin 4 × P.Index)
  finite := letI := P.finite; inferInstance
  blocks := layerBlocks P.blocks
  card_blocks := by
    rintro (p | ⟨i, b⟩)
    · exact card_block p
    · exact (Finset.card_map _).trans (P.card_blocks b)
  shared_pair := by
    intro b c x y hxy hxb hyb hxc hyc
    rcases b with p | ⟨i, b⟩ <;> rcases c with q | ⟨j, c⟩
    · exact congrArg Sum.inl (block_eq_of_shared_pair hu hxy hxb hyb hxc hyc)
    · exact (hxy (block_one_per_group p hxb hyb
        ((mem_group_map hxc).1.trans (mem_group_map hyc).1.symm))).elim
    · exact (hxy (block_one_per_group q hxc hyc
        ((mem_group_map hxb).1.trans (mem_group_map hyb).1.symm))).elim
    · have hx := mem_group_map hxb
      have hy := mem_group_map hyb
      have hxc' := mem_group_map hxc
      have hyc' := mem_group_map hyc
      have hij := hx.1.symm.trans hxc'.1
      have hbc := P.shared_pair (fun e => hxy (Prod.ext (hx.1.trans hy.1.symm) e))
        hx.2 hy.2 hxc'.2 hyc'.2
      exact congrArg Sum.inr (Prod.ext hij hbc)

@[simp] theorem count_layer {R : Type} [CommRing R] [DecidableEq R] [Fintype R]
    {u : R} (hu : 2 * u = 1) (P : FourPacking R) :
    (layer hu P).count = Fintype.card R * Fintype.card R + 4 * P.count := by
  let _ := P.finite
  change Fintype.card ((R × R) ⊕ (Fin 4 × P.Index)) = _
  simp [count]

open scoped Classical in
noncomputable def covered (P : FourPacking V) : Finset (Finset V) :=
  let _ := P.finite
  Finset.univ.biUnion fun b => (P.blocks b).powersetCard 2

private theorem card_covered (P : FourPacking V) : P.covered.card = 6 * P.count := by
  classical
  let _ := P.finite
  unfold covered
  rw [Finset.card_biUnion]
  · simp [Finset.card_powersetCard, P.card_blocks, count, Nat.mul_comm,
      show Nat.choose 4 2 = 6 by decide]
  · intro b _ c _ hbc
    change Disjoint ((P.blocks b).powersetCard 2) ((P.blocks c).powersetCard 2)
    rw [Finset.disjoint_left]
    intro s hbs hcs
    obtain ⟨hbs, hcard⟩ := Finset.mem_powersetCard.mp hbs
    have hcs := (Finset.mem_powersetCard.mp hcs).1
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    exact hbc (P.shared_pair hxy (hbs (by simp)) (hbs (by simp))
      (hcs (by simp)) (hcs (by simp)))

open scoped Classical in
noncomputable def uncovered [Fintype V] (P : FourPacking V) : Finset (Finset V) :=
  (Finset.univ : Finset V).powersetCard 2 \ P.covered

theorem uncovered_add_covered [Fintype V] (P : FourPacking V) :
    P.uncovered.card + 6 * P.count = (Fintype.card V).choose 2 := by
  classical
  rw [← P.card_covered, uncovered, Finset.card_sdiff_add_card_eq_card]
  · simp [Finset.card_powersetCard]
  · intro s hs
    let _ := P.finite
    obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hs
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hb).2⟩

end FourPacking

end D5.S3.Combinatorics.Graph.Distances.SixAdjacency.Packing
