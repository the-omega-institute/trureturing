/- GID: D5/S3/Combinatorics/Graph/Distances/SixAdjacency/BaseGenerator
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/SixAdjacency/BaseGenerator
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Six-adjacency generation by the old points. -/

module

public import D5.S3.Combinatorics.Graph.Distances.SixAdjacency.BlockGraph
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SymmDiff

/-! # Six-adjacency generation by the old points -/

@[expose] public section

set_option autoImplicit false

open scoped symmDiff
open D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension

namespace D5.S3.Combinatorics.Graph.Distances.SixAdjacency.BlockGraph

variable {ι β : Type*} [DecidableEq ι] [DecidableEq β] [Fintype ι] [Fintype β]
variable (blocks : β → Finset (Old ι))

def oldVertices : Finset (Vertex ι β) := Finset.univ.map basisEmbedding

def copyEmbedding (i : ι) : Point ↪ Old ι :=
  ⟨fun p => (i, p), fun _ _ h => congrArg Prod.snd h⟩

def copyOutside (p : Old ι) : Finset (Old ι) :=
  (outside basisGraph Finset.univ p.2).map (copyEmbedding p.1)

def oldOutside : Vertex ι β → Finset (Old ι)
  | .inl p => copyOutside p
  | .inr b => blocks b

/-- No selected block meets a single copy twice. -/
def Transversal : Prop :=
  ∀ b, ∀ p ∈ blocks b, ∀ q ∈ blocks b, p.1 = q.1 → p = q

/-- A pair of old vertices belongs to at most one block. -/
def Packing : Prop :=
  ∀ b c, b ≠ c → ((blocks b) ∩ (blocks c)).card ≤ 1

omit [DecidableEq ι] [Fintype ι] in
private theorem mem_copyOutside_iff (p q : Old ι) :
    q ∈ copyOutside p ↔ q.1 = p.1 ∧ ¬ basisGraph.Adj q.2 p.2 := by
  rcases p with ⟨i, p⟩
  rcases q with ⟨j, q⟩
  rw [copyOutside, Finset.mem_map]
  constructor
  · rintro ⟨r, hr, heq⟩
    change (i, r) = (j, q) at heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨rfl, (Finset.mem_filter.mp hr).2⟩
  · rintro ⟨rfl, hq⟩
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩

omit [DecidableEq ι] [DecidableEq β] [Fintype ι] [Fintype β] in
@[simp] theorem mem_oldOutside_iff (q : Old ι) (x : Vertex ι β) :
    q ∈ oldOutside blocks x ↔ ¬ (base blocks).Adj (.inl q) x := by
  cases x <;> simp [oldOutside, mem_copyOutside_iff]

/-- Nonneighbors in a grid with adjacency by disagreement in both coordinates
form a row and column with one common point. -/
private theorem card_grid_nonneighbors {α γ : Type*} [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] (p : α × γ) :
    (Finset.univ.filter fun q : α × γ => ¬ (q.1 ≠ p.1 ∧ q.2 ≠ p.2)).card =
      Fintype.card α + Fintype.card γ - 1 := by
  let row := ({p.1} : Finset α) ×ˢ (Finset.univ : Finset γ)
  let column := (Finset.univ : Finset α) ×ˢ ({p.2} : Finset γ)
  have hUnion : (Finset.univ.filter fun q : α × γ => ¬ (q.1 ≠ p.1 ∧ q.2 ≠ p.2)) =
      row ∪ column := by
    ext q
    simp only [row, column, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_product, Finset.mem_singleton, and_true, not_and_or, not_not]
  have hInter : row ∩ column = {p} := by
    ext q
    simp only [row, column, Finset.mem_inter, Finset.mem_product, Finset.mem_univ,
      Finset.mem_singleton, true_and, and_true, Prod.ext_iff]
  rw [hUnion, Finset.card_union, hInter]
  simp [row, column, Nat.add_comm]

omit [DecidableEq ι] [Fintype ι] in
theorem copyOutside_five (p : Old ι) : (copyOutside p).card = 5 := by
  simp only [copyOutside, Finset.card_map]
  simpa [outside, basisGraph] using (card_grid_nonneighbors p.2)

omit [DecidableEq β] [Fintype ι] [Fintype β] in
private theorem copyOutside_inter_block_le_one (transversal : Transversal blocks)
    (p : Old ι) (b : β) :
    (copyOutside p ∩ blocks b).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro q hq r hr
  obtain ⟨hqcopy, hqblock⟩ := Finset.mem_inter.mp hq
  obtain ⟨hrcopy, hrblock⟩ := Finset.mem_inter.mp hr
  exact transversal b q hqblock r hrblock
    (((mem_copyOutside_iff p q).mp hqcopy).1.trans ((mem_copyOutside_iff p r).mp hrcopy).1.symm)

omit [Fintype ι] in
private theorem copyOutside_inter_other_copy_empty {p q : Old ι} (hpq : p.1 ≠ q.1) :
    copyOutside p ∩ copyOutside q = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  obtain ⟨hrp, hrq⟩ := Finset.mem_inter.mp hr
  exact hpq (((mem_copyOutside_iff p r).mp hrp).1.symm.trans ((mem_copyOutside_iff q r).mp hrq).1)

private theorem six_le_symmDiff_of_card {α : Type*} [DecidableEq α] (A B : Finset α)
    (hA : 4 ≤ A.card) (hB : 4 ≤ B.card) (hinter : (A ∩ B).card ≤ 1) :
    6 ≤ (A ∆ B).card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
  · rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_comm B A]
    omega
  · exact Finset.disjoint_left.mpr fun z hzA hzB =>
      (Finset.mem_sdiff.mp hzA).2 (Finset.mem_sdiff.mp hzB).1

omit [Fintype β] in
private theorem oldOutside_symmDiff_subset (x y : Vertex ι β) :
    (oldOutside blocks x ∆ oldOutside blocks y).map basisEmbedding ⊆
      distinguishers (base blocks) oldVertices x y := by
  intro z hz
  obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hz
  have hzOld : basisEmbedding p ∈ (oldVertices : Finset (Vertex ι β)) :=
    Finset.mem_map.mpr ⟨p, Finset.mem_univ _, rfl⟩
  apply Finset.mem_filter.mpr
  refine ⟨hzOld, ?_⟩
  change adjDistance (base blocks) (.inl p) x ≠ adjDistance (base blocks) (.inl p) y
  rw [Finset.mem_symmDiff] at hp
  simp only [mem_oldOutside_iff, not_not] at hp
  rcases hp with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · simp only [adjDistance, ite_eq_right hy.ne, ite_eq_left hy, ite_eq_right hx]
    split <;> decide
  · simp only [adjDistance, ite_eq_right hx.ne, ite_eq_left hx, ite_eq_right hy]
    split <;> decide

omit [Fintype β] in
private theorem six_of_oldOutside (x y : Vertex ι β)
    (hx : 4 ≤ (oldOutside blocks x).card) (hy : 4 ≤ (oldOutside blocks y).card)
    (hinter : (oldOutside blocks x ∩ oldOutside blocks y).card ≤ 1) :
    6 ≤ (distinguishers (base blocks) oldVertices x y).card := by
  have hle := Finset.card_le_card (oldOutside_symmDiff_subset blocks x y)
  rw [Finset.card_map] at hle
  exact (six_le_symmDiff_of_card _ _ hx hy hinter).trans hle

omit [Fintype ι] [Fintype β] in
private theorem same_copy_adjDistance (i : ι) (r p : Point) :
    adjDistance (base blocks) (.inl (i, r)) (.inl (i, p)) = adjDistance basisGraph r p := by
  simp [adjDistance]

omit [Fintype β] in
theorem old_vertices_generator (blockCard : ∀ b, (blocks b).card = 4)
    (transversal : Transversal blocks) (packing : Packing blocks) :
    Generator (base blocks) 6 oldVertices := by
  rintro (p | b) (q | c) h
  · by_cases hcopy : p.1 = q.1
    · obtain ⟨i, p⟩ := p
      obtain ⟨j, q⟩ := q
      change i = j at hcopy
      subst j
      have hpq : p ≠ q := fun heq => h (by rw [heq])
      let lift : Point ↪ Vertex ι β := (copyEmbedding i).trans basisEmbedding
      have hsubset : (distinguishers basisGraph Finset.univ p q).map lift ⊆
          distinguishers (base blocks) oldVertices (.inl (i, p)) (.inl (i, q)) := by
        intro z hz
        obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hz
        have hmem : lift r ∈ (oldVertices : Finset (Vertex ι β)) :=
          Finset.mem_map.mpr ⟨(i, r), Finset.mem_univ _, rfl⟩
        have hd := (Finset.mem_filter.mp hr).2
        refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
        change adjDistance (base blocks) (.inl (i, r)) (.inl (i, p)) ≠
          adjDistance (base blocks) (.inl (i, r)) (.inl (i, q))
        simpa only [same_copy_adjDistance] using hd
      have hle := Finset.card_le_card hsubset
      rw [Finset.card_map] at hle
      have localGenerator : Generator basisGraph 6 (Finset.univ : Finset Point) := by
        unfold Generator
        decide
      exact (localGenerator p q hpq).trans hle
    · apply six_of_oldOutside
      · simp [oldOutside, copyOutside_five]
      · simp [oldOutside, copyOutside_five]
      · simp [oldOutside, copyOutside_inter_other_copy_empty hcopy]
  · apply six_of_oldOutside
    · simp [oldOutside, copyOutside_five]
    · simp [oldOutside, blockCard]
    · exact copyOutside_inter_block_le_one blocks transversal p c
  · apply six_of_oldOutside
    · simp [oldOutside, blockCard]
    · simp [oldOutside, copyOutside_five]
    · simpa [oldOutside, Finset.inter_comm] using
        copyOutside_inter_block_le_one blocks transversal q b
  · apply six_of_oldOutside
    · simp [oldOutside, blockCard]
    · simp [oldOutside, blockCard]
    · exact packing b c (fun heq => h (congrArg Sum.inr heq))

end D5.S3.Combinatorics.Graph.Distances.SixAdjacency.BlockGraph
