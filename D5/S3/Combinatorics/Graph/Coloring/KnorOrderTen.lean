/- GID: D5/S3/Combinatorics/Graph/Coloring/KnorOrderTen
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/KnorOrderTen
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Only one cubic isomorphism class at order ten has ordinary strong index six. -/

import D5.S3.Combinatorics.Graph.Coloring.KnorStrongColoring
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Ordinary strong chromatic indices at order ten

The 45 planted presentations map to nine explicit representatives. A
representative of index seven has at most two independent triples of edges in
its conflict graph. Counting the classes of a putative six-coloring excludes
each such representative. The two smaller indices have clique lower bounds.
-/

namespace D5.S3.Combinatorics.Graph.Coloring.Knor

open Finset
open scoped BigOperators

/-- The endpoint lists of the nine representatives. -/
def representativeEdges : Fin 9 → Fin 15 → Fin 10 × Fin 10 :=
  ![![(0, 1), (0, 6), (0, 7), (1, 6), (1, 7), (2, 3), (2, 6), (2, 7), (3, 8), (3, 9), (4, 5), (4, 8), (4, 9), (5, 8), (5, 9)],
    ![(0, 3), (0, 6), (0, 7), (1, 4), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
    ![(0, 1), (0, 6), (0, 7), (1, 6), (1, 7), (2, 3), (2, 8), (2, 9), (3, 8), (3, 9), (4, 5), (4, 6), (4, 8), (5, 7), (5, 9)],
    ![(0, 1), (0, 6), (0, 7), (1, 6), (1, 7), (2, 4), (2, 8), (2, 9), (3, 5), (3, 8), (3, 9), (4, 6), (4, 8), (5, 7), (5, 9)],
    ![(0, 2), (0, 6), (0, 7), (1, 3), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 5), (4, 6), (4, 8), (5, 7), (5, 9)],
    ![(0, 2), (0, 6), (0, 7), (1, 4), (1, 6), (1, 7), (2, 8), (2, 9), (3, 5), (3, 8), (3, 9), (4, 6), (4, 8), (5, 7), (5, 9)],
    ![(0, 1), (0, 6), (0, 7), (1, 8), (1, 9), (2, 3), (2, 6), (2, 8), (3, 7), (3, 9), (4, 5), (4, 6), (4, 9), (5, 7), (5, 8)],
    ![(0, 3), (0, 6), (0, 7), (1, 4), (1, 6), (1, 9), (2, 5), (2, 7), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (5, 8), (5, 9)],
    ![(0, 2), (0, 6), (0, 7), (1, 4), (1, 8), (1, 9), (2, 6), (2, 8), (3, 5), (3, 7), (3, 9), (4, 6), (4, 9), (5, 7), (5, 8)]]

private def representativeIndex : Fin 3 → Fin 15 → Fin 9 :=
  ![![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1], ![2, 3, 3, 4, 5, 5, 4, 5, 5, 5, 5, 3, 5, 5, 3], ![6, 7, 7, 7, 8, 8, 7, 8, 8, 8, 8, 7, 8, 8, 7]]

private def representativeRelabel : Fin 3 → Fin 15 → Fin 10 → Fin 10 :=
  ![
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
      ![0, 1, 2, 4, 3, 5, 6, 7, 8, 9],
      ![0, 1, 2, 4, 5, 3, 6, 7, 8, 9],
      ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
      ![0, 2, 1, 4, 3, 5, 6, 7, 8, 9],
      ![0, 2, 1, 4, 5, 3, 6, 7, 8, 9],
      ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
      ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
      ![0, 1, 2, 3, 5, 4, 6, 7, 8, 9],
      ![2, 0, 1, 4, 3, 5, 6, 7, 8, 9],
      ![0, 1, 2, 4, 3, 5, 6, 7, 8, 9],
      ![0, 1, 2, 5, 3, 4, 6, 7, 8, 9],
      ![2, 0, 1, 4, 5, 3, 6, 7, 8, 9],
      ![0, 1, 2, 4, 5, 3, 6, 7, 8, 9],
      ![0, 1, 2, 5, 4, 3, 6, 7, 8, 9]],
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
      ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
      ![0, 1, 2, 3, 5, 4, 7, 6, 9, 8],
      ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
      ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
      ![0, 1, 2, 3, 5, 4, 7, 6, 9, 8],
      ![0, 1, 3, 2, 4, 5, 6, 7, 8, 9],
      ![0, 1, 3, 2, 4, 5, 6, 7, 8, 9],
      ![0, 1, 3, 2, 5, 4, 7, 6, 9, 8],
      ![1, 0, 2, 3, 4, 5, 6, 7, 8, 9],
      ![1, 0, 3, 2, 4, 5, 6, 7, 8, 9],
      ![2, 3, 0, 1, 4, 5, 8, 9, 6, 7],
      ![1, 0, 2, 3, 5, 4, 7, 6, 9, 8],
      ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8],
      ![2, 3, 0, 1, 5, 4, 9, 8, 7, 6]],
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
      ![1, 4, 0, 5, 3, 2, 6, 9, 7, 8],
      ![4, 1, 0, 5, 2, 3, 7, 8, 6, 9],
      ![0, 5, 3, 2, 1, 4, 6, 7, 8, 9],
      ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
      ![1, 0, 4, 5, 3, 2, 9, 8, 6, 7],
      ![0, 5, 2, 3, 4, 1, 7, 6, 9, 8],
      ![1, 0, 5, 4, 2, 3, 8, 9, 7, 6],
      ![0, 1, 3, 2, 5, 4, 7, 6, 9, 8],
      ![0, 1, 4, 5, 2, 3, 6, 7, 9, 8],
      ![1, 0, 3, 2, 4, 5, 9, 8, 7, 6],
      ![0, 5, 1, 4, 3, 2, 6, 7, 9, 8],
      ![1, 0, 2, 3, 5, 4, 8, 9, 6, 7],
      ![0, 1, 5, 4, 3, 2, 7, 6, 8, 9],
      ![0, 5, 4, 1, 2, 3, 7, 6, 8, 9]]]

private def indexValue : Fin 9 → ℕ :=
  ![7, 7, 7, 7, 7, 7, 5, 6, 7]

private def coloringValue : Fin 9 → Fin 15 → ℕ :=
  ![![0, 1, 2, 3, 4, 0, 5, 6, 1, 2, 0, 3, 4, 5, 6],
    ![0, 1, 2, 0, 3, 4, 0, 5, 6, 5, 6, 1, 2, 3, 4],
    ![0, 1, 2, 3, 4, 0, 1, 2, 5, 6, 0, 6, 4, 5, 3],
    ![0, 1, 2, 3, 4, 0, 1, 2, 0, 3, 4, 5, 6, 5, 6],
    ![0, 1, 2, 0, 3, 4, 5, 6, 1, 2, 0, 6, 4, 5, 3],
    ![0, 1, 2, 0, 3, 4, 3, 4, 0, 1, 2, 5, 6, 5, 6],
    ![0, 1, 2, 3, 4, 0, 4, 2, 3, 1, 0, 3, 2, 4, 1],
    ![0, 1, 2, 0, 3, 2, 0, 4, 1, 5, 4, 5, 1, 3, 5],
    ![0, 1, 2, 0, 2, 3, 3, 4, 1, 5, 4, 5, 6, 3, 6]]

private theorem coloringValue_lt : ∀ i j, coloringValue i j < indexValue i := by decide

private def coloringWitness (i : Fin 9) (j : Fin 15) : Fin (indexValue i) :=
  ⟨coloringValue i j, coloringValue_lt i j⟩

private def triangles : Fin 9 → Finset (Finset (Fin 15)) :=
  ![{{0, 5, 10}},
    {{0, 3, 6}},
    {{0, 5, 10}},
    {{0, 5, 8}, {0, 12, 14}},
    {{0, 3, 10}},
    {{0, 3, 8}},
    ∅,
    ∅,
    {{0, 3, 8}, {5, 6, 13}}]

private def listedAdj (i : Fin 9) (u v : Fin 10) : Prop :=
  u ≠ v ∧ (∃ j, representativeEdges i j = (u, v) ∨ representativeEdges i j = (v, u))

/-- The graph formed by the indicated row of the endpoint table. -/
def representativeGraph (i : Fin 9) : SimpleGraph (Fin 10) where
  Adj := listedAdj i
  symm.symm := by
    rintro u v ⟨hne, j, hj⟩
    exact ⟨hne.symm, j, hj.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance representativeDecidable (i : Fin 9) : DecidableRel (representativeGraph i).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ (∃ _j : Fin 15, _ ∨ _)))

private abbrev flatten : PlantedVertex ≃ Fin 10 := finSumFinEquiv

private theorem relabel_injective :
    ∀ k j, Function.Injective (representativeRelabel k j) := by
  decide +kernel

private theorem relabel_adj :
    ∀ (k : Fin 3) (j : Fin 15) (u v : Fin 10),
      (representativeGraph (representativeIndex k j)).Adj
          (representativeRelabel k j u) (representativeRelabel k j v) ↔
        (plantedGraph (matching j) (pattern k)).Adj (flatten.symm u) (flatten.symm v) := by
  decide +kernel

private noncomputable def representativeIso (k : Fin 3) (j : Fin 15) :
    plantedGraph (matching j) (pattern k) ≃g representativeGraph (representativeIndex k j) where
  toEquiv := flatten.trans (Equiv.ofBijective (representativeRelabel k j)
    ⟨relabel_injective k j, Finite.surjective_of_injective (relabel_injective k j)⟩)
  map_rel_iff' := by
    intro u v
    change (representativeGraph (representativeIndex k j)).Adj
      (representativeRelabel k j (flatten u)) (representativeRelabel k j (flatten v)) ↔ _
    simpa only [Equiv.symm_apply_apply] using relabel_adj k j (flatten u) (flatten v)

private def edgeLabel (i : Fin 9) (j : Fin 15) : (representativeGraph i).edgeSet :=
  ⟨s((representativeEdges i j).1, (representativeEdges i j).2), by
    have hlt : ∀ i j, (representativeEdges i j).1 < (representativeEdges i j).2 := by decide
    exact ⟨(hlt i j).ne, j, Or.inl (Prod.ext rfl rfl)⟩⟩

private theorem edgeLabel_injective (i : Fin 9) : Function.Injective (edgeLabel i) := by
  suffices ht : ∀ i : Fin 9, Function.Injective
      (fun j : Fin 15 => (edgeLabel i j).val) by
    intro j k h
    exact ht i (congrArg Subtype.val h)
  decide +kernel

private theorem edgeLabel_surjective (i : Fin 9) : Function.Surjective (edgeLabel i) := by
  intro e
  obtain ⟨⟨u, v⟩, h⟩ := e
  obtain ⟨_, j, hj⟩ := h
  use j
  apply Subtype.ext
  change s((representativeEdges i j).1, (representativeEdges i j).2) = s(u, v)
  rcases hj with h | h
  · rw [h]
  · rw [h, Sym2.eq_swap]

private def endpointsConflict (i : Fin 9) (a b : Fin 10 × Fin 10) : Prop :=
  let close (u v : Fin 10) := u = v ∨ (representativeGraph i).Adj u v
  close a.1 b.1 ∨ close a.1 b.2 ∨ close a.2 b.1 ∨ close a.2 b.2

/-- The strong edge conflict graph of a representative, in endpoint-table order. -/
def representativeConflict (i : Fin 9) : SimpleGraph (Fin 15) :=
  (conflict (representativeGraph i)).comap (edgeLabel i)

private theorem representativeConflict_adj (i : Fin 9) (j k : Fin 15) :
    (representativeConflict i).Adj j k ↔
      j ≠ k ∧ endpointsConflict i (representativeEdges i j) (representativeEdges i k) := by
  change (edgeLabel i j ≠ edgeLabel i k ∧
    ∃ u ∈ (edgeLabel i j).val, ∃ v ∈ (edgeLabel i k).val,
      u = v ∨ (representativeGraph i).Adj u v) ↔ _
  simp only [ne_eq]
  rw [not_congr (show edgeLabel i j = edgeLabel i k ↔ j = k from (edgeLabel_injective i).eq_iff)]
  simp only [edgeLabel, Sym2.mem_iff, endpointsConflict]
  constructor
  · rintro ⟨hne, u, hu | hu, v, hv | hv, h⟩ <;> subst u <;> subst v
    · exact ⟨hne, Or.inl h⟩
    · exact ⟨hne, Or.inr (Or.inl h)⟩
    · exact ⟨hne, Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨hne, Or.inr (Or.inr (Or.inr h))⟩
  · rintro ⟨hne, h | h | h | h⟩
    · exact ⟨hne, _, Or.inl rfl, _, Or.inl rfl, h⟩
    · exact ⟨hne, _, Or.inl rfl, _, Or.inr rfl, h⟩
    · exact ⟨hne, _, Or.inr rfl, _, Or.inl rfl, h⟩
    · exact ⟨hne, _, Or.inr rfl, _, Or.inr rfl, h⟩

private instance (i : Fin 9) (a b : Fin 10 × Fin 10) : Decidable (endpointsConflict i a b) := by
  unfold endpointsConflict
  infer_instance

instance representativeConflictDecidable (i : Fin 9) : DecidableRel (representativeConflict i).Adj :=
  fun j k => decidable_of_iff
    (j ≠ k ∧ endpointsConflict i (representativeEdges i j) (representativeEdges i k))
    (representativeConflict_adj i j k).symm

private noncomputable def representativeConflictIso (i : Fin 9) :
    representativeConflict i ≃g conflict (representativeGraph i) where
  toEquiv := Equiv.ofBijective (edgeLabel i) ⟨edgeLabel_injective i, edgeLabel_surjective i⟩
  map_rel_iff' := Iff.rfl

private theorem representative_cubic : ∀ i : Fin 9,
    ∀ v, (representativeGraph i).degree v = 3 := by
  decide +kernel

private theorem rep_valid_coloring : ∀ (i : Fin 9) (j k : Fin 15),
    (representativeConflict i).Adj j k → coloringWitness i j ≠ coloringWitness i k := by
  decide +kernel

private theorem bound_class_card (i : Fin 9) {M : Finset (Fin 15)}
    (hM : (representativeConflict i).IsIndepSet (M : Set (Fin 15))) :
    #M ≤ 3 := by
  let e := (representativeConflictIso i).toEquiv.toEmbedding
  have hm : (conflict (representativeGraph i)).IsIndepSet (M.map e : Set _) := by
    intro u hu v hv hne hadj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
    exact hM ha hb (fun h => hne (congrArg e h)) ((representativeConflictIso i).map_rel_iff.mp hadj)
  have h := cubic_inducedMatching_bound (representative_cubic i) hm
  simp only [Finset.card_map, Fintype.card_fin] at h
  omega

private theorem no_six_colors_of_triples (H : SimpleGraph (Fin 15))
    (hbound : ∀ M : Finset (Fin 15), H.IsIndepSet (M : Set (Fin 15)) → #M ≤ 3)
    (T : Finset (Finset (Fin 15))) (hT : #T ≤ 2)
    (hmem : ∀ x y z : Fin 15, x ≠ y → x ≠ z → y ≠ z →
      ¬H.Adj x y → ¬H.Adj x z → ¬H.Adj y z → ({x, y, z} : Finset _) ∈ T) :
    ¬H.Colorable 6 := by
  classical
  rintro ⟨c⟩
  let M (i : Fin 6) := univ.filter fun v => c v = i
  have hind (i : Fin 6) : H.IsIndepSet (M i : Set (Fin 15)) := by
    intro u hu v hv _ hadj
    simp only [Finset.mem_coe, M, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact c.valid hadj (hu.trans hv.symm)
  let L : Finset (Fin 6) := univ.filter fun i => #(M i) = 3
  have hle : #L ≤ #T := by
    apply Finset.card_le_card_of_injOn M
    · intro i hi
      have hc : #(M i) = 3 := (Finset.mem_filter.mp hi).2
      obtain ⟨x, y, z, hxy, hxz, hyz, hxyz⟩ := Finset.card_eq_three.mp hc
      have hin : H.IsIndepSet (↑({x, y, z} : Finset (Fin 15)) : Set (Fin 15)) := hxyz ▸ hind i
      rw [hxyz]
      exact hmem x y z hxy hxz hyz (hin (by simp) (by simp) hxy)
        (hin (by simp) (by simp) hxz) (hin (by simp) (by simp) hyz)
    · intro i hi j _ hij
      have hc : #(M i) = 3 := (Finset.mem_filter.mp hi).2
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < #(M i))
      have hv' : v ∈ M j := hij ▸ hv
      exact ((Finset.mem_filter.mp hv).2).symm.trans (Finset.mem_filter.mp hv').2
  have hsum : (∑ i : Fin 6, #(M i)) = 15 := by
    simpa using (Finset.card_eq_sum_card_fiberwise (f := c) (s := univ) (t := univ)
      (by simp)).symm
  have hsplit := Finset.sum_add_sum_compl (s := L) (f := fun i => #(M i))
  have hs₁ : ∑ i ∈ L, #(M i) = 3 * #L := by
    rw [mul_comm]
    exact Finset.sum_const_nat (fun i hi => (Finset.mem_filter.mp hi).2)
  have hs₂ : ∑ i ∈ Lᶜ, #(M i) ≤ 2 * #Lᶜ := by
    calc
      _ ≤ ∑ _i ∈ Lᶜ, (2 : ℕ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hne : #(M i) ≠ 3 := fun h => (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)
        have hb := hbound (M i) (hind i)
        omega
      _ = _ := by simp [Nat.mul_comm]
  rw [hs₁, hsum] at hsplit
  have hc := Finset.card_compl L
  have hb := Finset.card_le_univ L
  simp only [Fintype.card_fin] at hc hb
  omega

private theorem small_triangles : ∀ i : Fin 9, #(triangles i) ≤ 2 := by decide

private theorem triangles_exhaustive :
    ∀ (i : Fin 9), indexValue i = 7 → ∀ x y z : Fin 15, x ≠ y → x ≠ z → y ≠ z →
      ¬(representativeConflict i).Adj x y → ¬(representativeConflict i).Adj x z →
      ¬(representativeConflict i).Adj y z → ({x, y, z} : Finset _) ∈ triangles i := by
  decide +kernel

private theorem rep_not_colorable_six (i : Fin 9) (hi : indexValue i = 7) :
    ¬(representativeConflict i).Colorable 6 :=
  no_six_colors_of_triples _ (fun M => bound_class_card i (M := M)) _ (small_triangles i)
    (triangles_exhaustive i hi)

private theorem petersen_lower : ¬(representativeConflict 6).Colorable 4 := by
  intro h
  have hclique : ∀ x y : Fin 5, x ≠ y →
      (representativeConflict 6).Adj (![0, 1, 2, 3, 4] x) (![0, 1, 2, 3, 4] y) := by decide
  have hbound := h.card_le_of_pairwise_adj (![0, 1, 2, 3, 4] : Fin 5 → Fin 15) hclique
  simp at hbound

private theorem survivor_lower : ¬(representativeConflict 7).Colorable 5 := by
  intro h
  have hclique : ∀ x y : Fin 6, x ≠ y →
      (representativeConflict 7).Adj (![0, 1, 2, 4, 9, 10] x) (![0, 1, 2, 4, 9, 10] y) := by decide
  have hbound := h.card_le_of_pairwise_adj (![0, 1, 2, 4, 9, 10] : Fin 6 → Fin 15) hclique
  simp at hbound

private theorem representative_index (i : Fin 9) :
    (conflict (representativeGraph i)).chromaticNumber = indexValue i := by
  rw [← (SimpleGraph.chromaticNumber_congr (representativeConflictIso i))]
  have hcolor : (representativeConflict i).Colorable (indexValue i) :=
    ⟨SimpleGraph.Coloring.mk (coloringWitness i) (fun {j k} => rep_valid_coloring i j k)⟩
  by_cases h6 : i = 6
  · subst i
    change (representativeConflict 6).chromaticNumber = (4 : ℕ) + 1
    exact SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨hcolor, petersen_lower⟩
  by_cases h7 : i = 7
  · subst i
    change (representativeConflict 7).chromaticNumber = (5 : ℕ) + 1
    exact SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨hcolor, survivor_lower⟩
  have hi : indexValue i = 7 :=
    (show ∀ j : Fin 9, j ≠ 6 → j ≠ 7 → indexValue j = 7 from by decide) i h6 h7
  rw [hi] at hcolor ⊢
  exact (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable (n := 6)).mpr
    ⟨hcolor, rep_not_colorable_six i hi⟩

/-- The endpoint-table representative of the unique cubic order-ten isomorphism
class with ordinary strong chromatic index six. Its graph6 code is `ICOedO[X?`,
and it is isomorphic to the graph encoded by `IsPH@CYDO`. -/
abbrev survivor : SimpleGraph (Fin 10) := representativeGraph 7

/-- Among cubic graphs of order ten the ordinary strong chromatic index is
six exactly on the isomorphism class of the survivor. -/
theorem orderTen_strongIndex_eq_six_iff (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree 3) :
    (conflict G).chromaticNumber = 6 ↔ Nonempty (G ≃g survivor) := by
  constructor
  · intro h
    have hc : (conflict G).Colorable 6 := SimpleGraph.chromaticNumber_le_iff_colorable.mp h.le
    obtain ⟨k, j, ⟨f⟩⟩ := orderTen_planted_classification G hG hc
    let e := f.symm.trans (representativeIso k j)
    have hindex := SimpleGraph.chromaticNumber_congr (conflictIso e)
    rw [h, representative_index] at hindex
    have hval : indexValue (representativeIndex k j) = 6 := by exact_mod_cast hindex.symm
    have hi := (show ∀ i : Fin 9, indexValue i = 6 → i = 7 from by decide) _ hval
    change Nonempty (G ≃g representativeGraph 7)
    rw [← hi]
    exact ⟨e⟩
  · rintro ⟨f⟩
    exact (SimpleGraph.chromaticNumber_congr (conflictIso f)).trans (representative_index 7)


/-- The unique order-ten survivor is connected and cubic. -/
theorem survivor_connected_cubic :
    survivor.Connected ∧ survivor.IsRegularOfDegree 3 := by
  refine ⟨(SimpleGraph.connected_iff_exists_forall_reachable survivor).mpr ⟨0, ?_⟩,
    representative_cubic 7⟩
  have path03 : survivor.Reachable 0 3 := (by decide : survivor.Adj 0 3).reachable
  have path06 : survivor.Reachable 0 6 := (by decide : survivor.Adj 0 6).reachable
  have path07 : survivor.Reachable 0 7 := (by decide : survivor.Adj 0 7).reachable
  have path01 := path06.trans (by decide : survivor.Adj 6 1).reachable
  have path02 := path07.trans (by decide : survivor.Adj 7 2).reachable
  intro v
  fin_cases v
  · exact SimpleGraph.Reachable.rfl
  · exact path01
  · exact path02
  · exact path03
  · exact path07.trans (by decide : survivor.Adj 7 4).reachable
  · exact path02.trans (by decide : survivor.Adj 2 5).reachable
  · exact path06
  · exact path07
  · exact path03.trans (by decide : survivor.Adj 3 8).reachable
  · exact path01.trans (by decide : survivor.Adj 1 9).reachable

/-- Every list assignment of size at least k admits a proper coloring. -/
def ListColorable {V : Type*} (H : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ (C : Type) (L : V → Finset C), (∀ v, k ≤ (L v).card) →
    ∃ x : V → C, (∀ v, x v ∈ L v) ∧ ∀ u v, H.Adj u v → x u ≠ x v

private theorem listColorable_congr {V W : Type} {H : SimpleGraph V} {J : SimpleGraph W}
    (f : H ≃g J) (k : ℕ) : ListColorable H k ↔ ListColorable J k := by
  have transport {U U' : Type} {A : SimpleGraph U} {B : SimpleGraph U'}
      (e : A ≃g B) (h : ListColorable A k) : ListColorable B k := by
    intro C L hL
    obtain ⟨x, hmem, hproper⟩ := h C (fun u => L (e u)) (fun u => hL (e u))
    exact ⟨fun v => x (e.symm v), fun v => by simpa using hmem (e.symm v),
      fun u v h => hproper (e.symm u) (e.symm v) (e.symm.map_rel_iff.mpr h)⟩
  exact ⟨transport f, transport f.symm⟩

/-- Orders eligible for the minimum in Knor–Škrekovski's question. -/
def StrongListGapAt (n : ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin n)) (d : DecidableRel G.Adj),
    letI : DecidableRel G.Adj := d
    G.Connected ∧ G.IsRegularOfDegree 3 ∧
      (conflict G).chromaticNumber = 6 ∧ ¬ListColorable (conflict G) 6

/-- The order-ten exclusion is equivalent to six-choosability of the
explicit survivor conflict graph. -/
theorem orderTen_exclusion_iff_survivor_listColorable :
    ¬StrongListGapAt 10 ↔ ListColorable (representativeConflict 7) 6 := by
  classical
  let e := representativeConflictIso 7
  constructor
  · intro h
    by_contra hbad
    have hsurv : (conflict survivor).chromaticNumber = 6 :=
      (orderTen_strongIndex_eq_six_iff survivor survivor_connected_cubic.2).mpr ⟨SimpleGraph.Iso.refl⟩
    exact h ⟨survivor, representativeDecidable 7, survivor_connected_cubic.1,
      survivor_connected_cubic.2, hsurv, fun hl => hbad ((listColorable_congr e 6).mpr hl)⟩
  · rintro hgood ⟨G, d, _, hc, hi, hbad⟩
    let _ : DecidableRel G.Adj := d
    obtain ⟨f⟩ := (orderTen_strongIndex_eq_six_iff G hc).mp hi
    exact hbad ((listColorable_congr ((conflictIso f).trans e.symm) 6).mpr hgood)

end D5.S3.Combinatorics.Graph.Coloring.Knor
