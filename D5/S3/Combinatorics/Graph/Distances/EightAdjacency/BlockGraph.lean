/- GID: D5/S3/Combinatorics/Graph/Distances/EightAdjacency/BlockGraph
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/EightAdjacency/BlockGraph
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Six-point transversal packings force all vertices in an eight-adjacency join. -/

module

public import D5.S3.Combinatorics.Graph.Distances.EightAdjacency.UpperBound
public import Mathlib.Data.ZMod.Basic
import D5.S3.Combinatorics.Graph.Distances.SixAdjacency.BlockGraph

/-! # Eight-adjacency graphs from six-point transversal packings -/

set_option autoImplicit false

open D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension
open scoped symmDiff

namespace D5.S3.Combinatorics.Graph.Distances.EightAdjacency

private def offsets : Finset (ZMod 67) := {0, 1, -1, 4, -4, 16, -16}

private def translate (a : ZMod 67) : Finset (ZMod 67) :=
  offsets.map (Equiv.addLeft a).toEmbedding

private theorem mem_translate {a b : ZMod 67} : b ∈ translate a ↔ b - a ∈ offsets := by
  simp [translate, Finset.mem_map_equiv, Equiv.addLeft_symm, sub_eq_neg_add]

private theorem card_translate (a : ZMod 67) : (translate a).card = 7 := by
  rw [translate, Finset.card_map]
  decide

private theorem neg_mem_offsets (a : ZMod 67) : -a ∈ offsets ↔ a ∈ offsets := by
  simp [offsets, neg_eq_iff_eq_neg, or_comm, or_left_comm]

set_option maxRecDepth 4096 in
private theorem zero_translate_overlap (a : ZMod 67) (ha : a ≠ 0) :
    (translate 0 ∩ translate a).card ≤ 2 :=
  (show ∀ b : ZMod 67, b ≠ 0 → (translate 0 ∩ translate b).card ≤ 2 by decide) a ha

private theorem translate_overlap {a b : ZMod 67} (h : a ≠ b) :
    (translate a ∩ translate b).card ≤ 2 := by
  let e := (Equiv.addRight a).toEmbedding
  have he (c : ZMod 67) : (translate c).map e = translate (c + a) := by
    ext x
    simp only [e, Finset.mem_map_equiv, mem_translate, Equiv.addRight_symm]
    change x + -a - c ∈ offsets ↔ x - (c + a) ∈ offsets
    rw [← sub_eq_add_neg, sub_right_comm x a c, sub_sub]
  have hmap : (translate 0 ∩ translate (b - a)).map e = translate a ∩ translate b := by
    rw [Finset.map_inter, he, he, zero_add, sub_add_cancel]
  rw [← hmap, Finset.card_map]
  exact zero_translate_overlap (b - a) (sub_ne_zero.mpr h.symm)

section Graph

variable {ι β : Type*} [DecidableEq ι] [DecidableEq β]

private abbrev Old (ι : Type*) := ι × ZMod 67
private abbrev Vertex (ι β : Type*) := Old ι ⊕ β

private def base (blocks : β → Finset (Old ι)) : SimpleGraph (Vertex ι β) where
  Adj x y := match x, y with
    | .inl p, .inl q => p.1 ≠ q.1 ∨ q.2 - p.2 ∉ offsets
    | .inl p, .inr b => p ∉ blocks b
    | .inr b, .inl p => p ∉ blocks b
    | .inr b, .inr c => b ≠ c
  symm := ⟨by
    rintro (p | b) (q | c) h
    · exact h.imp Ne.symm (fun hh hmem => hh (by simpa [neg_sub] using
        ((neg_mem_offsets (p.2 - q.2)).2 hmem)))
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (p | b) h
    · exact h.elim (fun h => h rfl) (fun h => h (by simp [offsets]))
    · exact h rfl⟩

private instance (blocks : β → Finset (Old ι)) : DecidableRel (base blocks).Adj
  | .inl p, .inl q => inferInstanceAs (Decidable (p.1 ≠ q.1 ∨ q.2 - p.2 ∉ offsets))
  | .inl p, .inr b => inferInstanceAs (Decidable (p ∉ blocks b))
  | .inr b, .inl p => inferInstanceAs (Decidable (p ∉ blocks b))
  | .inr b, .inr c => inferInstanceAs (Decidable (b ≠ c))

private def oldEmbedding : Old ι ↪ Vertex ι β := ⟨Sum.inl, Sum.inl_injective⟩

private def copyEmbedding (i : ι) : ZMod 67 ↪ Old ι :=
  ⟨fun z => (i, z), fun _ _ h => congrArg Prod.snd h⟩

private def copyOutside (p : Old ι) : Finset (Old ι) :=
  (translate p.2).map (copyEmbedding p.1)

omit [DecidableEq ι] in
private theorem mem_copyOutside {p q : Old ι} :
    q ∈ copyOutside p ↔ q.1 = p.1 ∧ q.2 - p.2 ∈ offsets := by
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp h
    exact ⟨rfl, mem_translate.mp hz⟩
  · rintro ⟨hc, hz⟩
    exact Finset.mem_map.mpr ⟨q.2, mem_translate.mpr hz, Prod.ext hc.symm rfl⟩

omit [DecidableEq ι] in
private theorem card_copyOutside (p : Old ι) : (copyOutside p).card = 7 := by
  rw [copyOutside, Finset.card_map, card_translate]

private theorem copy_overlap {p q : Old ι} (h : p ≠ q) :
    (copyOutside p ∩ copyOutside q).card ≤ 2 := by
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  by_cases e : i = j
  · subst j
    rw [copyOutside, copyOutside, ← Finset.map_inter, Finset.card_map]
    exact translate_overlap (fun e => h (Prod.ext rfl e))
  · have he : copyOutside (i, a) ∩ copyOutside (j, b) = ∅ := by
      rw [← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left]
      intro z hz hw
      exact e ((mem_copyOutside.mp hz).1.symm.trans (mem_copyOutside.mp hw).1)
    simp [he]

variable [Fintype ι] (blocks : β → Finset (ι × ZMod 67))

private def oldVertices : Finset (Vertex ι β) := Finset.univ.map oldEmbedding

private def oldOutside (blocks : β → Finset (Old ι)) (x : Vertex ι β) : Finset (Old ι) :=
  Sum.elim copyOutside blocks x

private theorem outside_oldVertices (x : Vertex ι β) :
    outside (base blocks) oldVertices x = (oldOutside blocks x).map oldEmbedding := by
  ext z
  rw [outside, Finset.mem_filter]
  rcases z with p | c
  · rcases x with q | b
    · have h : q.2 - p.2 ∈ offsets ↔ p.2 - q.2 ∈ offsets := by
        simpa only [neg_sub] using neg_mem_offsets (p.2 - q.2)
      simp [oldVertices, oldOutside, oldEmbedding, mem_copyOutside, base, h]
    · simp [oldVertices, oldOutside, oldEmbedding, base]
  · simp [oldVertices, oldEmbedding]

private theorem oldVertices_generator
    (hcard : ∀ b, (blocks b).card = 6)
    (htrans : ∀ b, ∀ ⦃p q⦄, p ∈ blocks b → q ∈ blocks b → p.1 = q.1 → p = q)
    (hpack : ∀ ⦃b c⦄, b ≠ c → (blocks b ∩ blocks c).card ≤ 2) :
    Generator (base blocks) 8 oldVertices := by
  have hover (p : Old ι) (b : β) : (copyOutside p ∩ blocks b).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro x y hx hy
    obtain ⟨hx, hxb⟩ := Finset.mem_inter.mp hx
    obtain ⟨hy, hyb⟩ := Finset.mem_inter.mp hy
    exact htrans b hxb hyb ((mem_copyOutside.mp hx).1.trans (mem_copyOutside.mp hy).1.symm)
  intro x y hxy
  let A := oldOutside blocks x
  let B := oldOutside blocks y
  have hab : 8 + 2 * (A ∩ B).card ≤ A.card + B.card := by
    rcases x with p | b <;> rcases y with q | c
    · change 8 + 2 * (copyOutside p ∩ copyOutside q).card ≤ _
      have h := copy_overlap (fun e => hxy (congrArg Sum.inl e))
      change _ ≤ (copyOutside p).card + (copyOutside q).card
      rw [card_copyOutside, card_copyOutside]
      omega
    · change 8 + 2 * (copyOutside p ∩ blocks c).card ≤ (copyOutside p).card + (blocks c).card
      rw [card_copyOutside, hcard]
      have := hover p c
      omega
    · change 8 + 2 * (blocks b ∩ copyOutside q).card ≤ (blocks b).card + (copyOutside q).card
      rw [card_copyOutside, hcard, Finset.inter_comm]
      have := hover q b
      omega
    · change 8 + 2 * (blocks b ∩ blocks c).card ≤ (blocks b).card + (blocks c).card
      rw [hcard, hcard]
      have := hpack (fun e => hxy (congrArg Sum.inr e))
      omega
  let U : Finset (Vertex ι β) := A.map oldEmbedding
  let W : Finset (Vertex ι β) := B.map oldEmbedding
  have int : (U ∩ W).card = (A ∩ B).card := by rw [← Finset.map_inter, Finset.card_map]
  have hU := Finset.card_sdiff_add_card_inter U W
  have hW := Finset.card_sdiff_add_card_inter W U
  rw [Finset.inter_comm W U, int, Finset.card_map] at hW
  rw [int, Finset.card_map] at hU
  have hdis : Disjoint (U \ W) (W \ U) :=
    (Finset.disjoint_sdiff).mono_left Finset.sdiff_subset
  have hdiff : 8 ≤ (U ∆ W).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdis]
    omega
  rw [distinguishers_eq_outside_diff_union_endpoints _ hxy,
    outside_oldVertices, outside_oldVertices]
  exact hdiff.trans (Finset.card_le_card Finset.subset_union_left)

private theorem full_outside_block [Fintype β] (b : β) :
    outside (base blocks) Finset.univ (.inr b) =
      insert (Sum.inr b : Vertex ι β) ((blocks b).map oldEmbedding) := by
  ext z
  rw [outside, Finset.mem_filter]
  rcases z with p | c <;> simp [base, oldEmbedding]

/-- A covering six-point packing gives a graph whose old points generate, and whose join
requires every vertex in any eight-adjacency generator. -/
public theorem exists_block_graph [Fintype β] [Nonempty ι]
    (blocks : β → Finset (ι × ZMod 67))
    (hcard : ∀ b, (blocks b).card = 6)
    (htrans : ∀ b, ∀ ⦃p q⦄, p ∈ blocks b → q ∈ blocks b → p.1 = q.1 → p = q)
    (hcover : ∀ p, ∃ b, p ∈ blocks b)
    (hpack : ∀ ⦃b c⦄, b ≠ c → (blocks b ∩ blocks c).card ≤ 2) :
    ∃ (H : SimpleGraph ((ι × ZMod 67) ⊕ β)) (adj : DecidableRel H.Adj),
      letI := adj
      (∃ T, Generator (joinOne H) 8 T) ∧
        adim H 8 ≤ (Fintype.card (ι × ZMod 67) : ℕ∞) ∧
        adim (joinOne H) 8 = ((Fintype.card (ι × ZMod 67) + Fintype.card β + 1 : ℕ) : ℕ∞) := by
  have baseGen := oldVertices_generator blocks hcard htrans hpack
  have blockSize (b : β) : (outside (base blocks) Finset.univ (.inr b)).card = 7 := by
    rw [full_outside_block, Finset.card_insert_of_notMem, Finset.card_map, hcard]
    simp [oldEmbedding]
  have joinGen : Generator (joinOne (base blocks)) 8 Finset.univ := by
    rw [univ_option, generator_join_iff]
    refine ⟨generator_mono _ (Finset.subset_univ _) baseGen, fun x => ?_⟩
    rcases x with p | b
    · have h := Finset.card_le_card (Finset.filter_subset_filter (fun z => ¬ (base blocks).Adj z
        (.inl p)) (Finset.subset_univ (oldVertices : Finset (Vertex ι β))))
      change (outside (base blocks) oldVertices (.inl p)).card ≤
        (outside (base blocks) Finset.univ (.inl p)).card at h
      rw [outside_oldVertices, Finset.card_map] at h
      change (copyOutside p).card ≤ _ at h
      rw [card_copyOutside] at h
      omega
    · rw [blockSize]
  have forced (b : β) {T : Finset (Option (Vertex ι β))}
      (hT : Generator (joinOne (base blocks)) 8 T) :
      (insert (Sum.inr b : Vertex ι β) ((blocks b).map oldEmbedding)).insertNone ⊆ T := by
    have he : distinguishers (joinOne (base blocks)) Finset.univ none (some (.inr b)) =
        (insert (Sum.inr b : Vertex ι β) ((blocks b).map oldEmbedding)).insertNone := by
      rw [univ_option, join_distinguishers_new, full_outside_block]
    rw [← he]
    apply SixAdjacency.BlockGraph.exact_distinguishers_subset _ (by simp) _ hT
    rw [univ_option, join_distinguishers_new, Finset.card_insertNone, blockSize]
  have Tfull {T : Finset (Option (Vertex ι β))}
      (hT : Generator (joinOne (base blocks)) 8 T) : T = Finset.univ := by
    apply Finset.eq_univ_of_forall
    rintro (_ | (p | b))
    · obtain ⟨i⟩ := ‹Nonempty ι›
      obtain ⟨b, _⟩ := hcover (i, 0)
      exact forced b hT Finset.none_mem_insertNone
    · obtain ⟨b, hb⟩ := hcover p
      exact forced b hT (Finset.some_mem_insertNone.mpr
        (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨p, hb, rfl⟩)))
    · exact forced b hT (Finset.some_mem_insertNone.mpr (Finset.mem_insert_self _ _))
  have hmin := adim_eq_card _ joinGen (fun T hT => by rw [Tfull hT])
  rw [Finset.card_univ, Fintype.card_option, Fintype.card_sum] at hmin
  have hbase := adim_le_card _ baseGen
  rw [oldVertices, Finset.card_map, Finset.card_univ] at hbase
  exact ⟨base blocks, inferInstance, ⟨Finset.univ, joinGen⟩, hbase, hmin⟩

end Graph

end D5.S3.Combinatorics.Graph.Distances.EightAdjacency
