/- GID: D5/S3/Combinatorics/Graph/CycleSystems/BookTrees
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CycleSystems/BookTrees
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Book cycle systems are counted by labelled trees on spine-to-spine path labels. -/

/-
admission_basis: escape-witness
Direct frozen dependencies: D5/S3/Combinatorics/Graph/CayleyColoring/CayleyCode.rootedCode sha256:18e70851f6518288d7cb7f55e3bd748e645558b9c9025c15db6e86594406d54d, D5/S3/Combinatorics/Graph/CayleyColoring/RootedCoordinates.Away sha256:74ce6857685b0a88ebdd491aecc5cf10bec9854adfb5cd2156930f6d334f09c3, D5/S3/Combinatorics/Graph/CayleyColoring/TreeDecomposition.Tree sha256:21f7513fffbeabbedb0ce7134057be63e75cbbb1e396508b1086f2db006e0f54
pair_finset_injective: proof_shape: bind-only; escape_witness: none; consumers: adj_of_row, edgeRows_card.
edgeRows: proof_shape: bind-only; escape_witness: none; consumers: acyclic_of_twoUnique, adj_of_row, bookToTree, bookToTree_injective, edgeRows_card_two, edgeRows_graphOfRows, graphOfRows_edgeRows, leaves_of_acyclic, treeToBook, treeToBook_rightInverse, twoUnique_of_acyclic, unique_row_iff.
edgeRows_card: proof_shape: bind-only; escape_witness: none; consumers: bookToTree, treeToBook.
edgeRows_mono: proof_shape: bind-only; escape_witness: none; consumers: acyclic_of_twoUnique.
adj_of_row: proof_shape: bind-only; escape_witness: none; consumers: edgeRows_graphOfRows, graphOfRows_edgeRows, leaves_of_acyclic, twoUnique_of_acyclic.
row_of_adj: proof_shape: bind-only; escape_witness: none; consumers: edgeRows_graphOfRows, graphOfRows_edgeRows, unique_row_iff.
edgeRows_card_two: proof_shape: bind-only; escape_witness: none; consumers: edgeRows_graphOfRows, leaves_of_acyclic, treeToBook, twoUnique_of_acyclic.
graphOfRows: proof_shape: content; escape_witness: graphOfRows; consumers: bookToTree, bookToTree_injective, edgeRows_graphOfRows, graphOfRows_edgeRows, treeToBook_rightInverse, twoUnique_of_acyclic.
edgeRows_graphOfRows: proof_shape: content; escape_witness: graphOfRows; consumers: bookToTree, bookToTree_injective, twoUnique_of_acyclic.
graphOfRows_edgeRows: proof_shape: content; escape_witness: graphOfRows; consumers: treeToBook_rightInverse.
unique_row_iff: proof_shape: content; escape_witness: unique_row_iff; consumers: acyclic_of_twoUnique, twoUnique_of_acyclic.
acyclic_of_twoUnique: proof_shape: content; escape_witness: unique_row_iff; consumers: bookToTree.
leaves_of_acyclic: proof_shape: content; escape_witness: leaves_of_acyclic; consumers: twoUnique_of_acyclic.
twoUnique_of_acyclic: proof_shape: content; escape_witness: leaves_of_acyclic; consumers: treeToBook.
tree_of_acyclic_full: proof_shape: bind-only; escape_witness: none; consumers: bookToTree.
bookToTree: proof_shape: content; escape_witness: acyclic_of_twoUnique; consumers: bookEquivTrees, bookToTree_injective, treeToBook_rightInverse.
bookToTree_injective: proof_shape: content; escape_witness: book_label_card_two; consumers: bookEquivTrees.
treeToBook: proof_shape: content; escape_witness: twoUnique_of_acyclic; consumers: bookEquivTrees, treeToBook_rightInverse.
treeToBook_rightInverse: proof_shape: content; escape_witness: book_label_image; consumers: bookEquivTrees.
bookEquivTrees: proof_shape: content; escape_witness: treeToBook; consumers: book_count.
book_count: proof_shape: content; escape_witness: bookEquivTrees; consumers: book_count_exact.
book_count_exact: proof_shape: content; escape_witness: bookEquivTrees; consumers: windmill24_beats_book49, evidence, registration.
-/

import D5.S3.Combinatorics.Graph.CycleSystems.Book
import D5.S3.Combinatorics.Graph.CycleSystems.GraphicCycleSystem
import D5.S3.Combinatorics.Graph.CycleSystems.ExclusiveLabels
import D5.S3.Combinatorics.Graph.CayleyColoring.CayleyCode
import Batteries.Tactic.OpenPrivate

/-! The book and labelled tree bijection, followed by Cayley's count.

The typed Reg binding for `book_count_exact` is valid locally. The hosted finding is pending in [#37719](https://github.com/the-omega-institute/trureturing/issues/37719).
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.CorryCycleSystems

open private circuit_subgraph blocks mem_blocks blocks_injective uniqueUnion_image_blocks
  from D5.S3.Combinatorics.Graph.CycleSystems.GraphicCycleSystem
open private page page_nonempty page_disjoint book_corank page_pair_circuit
  from D5.S3.Combinatorics.Graph.CycleSystems.Book
open private TwoUnique bookLabelFamily book_label_card_two book_label_twoUnique book_label_card book_label_image
  from D5.S3.Combinatorics.Graph.CycleSystems.ExclusiveLabels

open SimpleGraph
open scoped Sym2

noncomputable section
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]

omit [Fintype α] in
private theorem pair_finset_injective : Function.Injective (@Sym2.toFinset α _) := by
  intro e f h
  apply Sym2.ext
  intro i
  simp only [← Sym2.mem_toFinset, h]

private def edgeRows (G : SimpleGraph α) : Finset (Finset α) := G.edgeFinset.image Sym2.toFinset

private theorem edgeRows_card (G : SimpleGraph α) : (edgeRows G).card = G.edgeFinset.card :=
  Finset.card_image_of_injective _ pair_finset_injective

private theorem edgeRows_mono {G H : SimpleGraph α} (h : G ≤ H) : edgeRows G ⊆ edgeRows H :=
  Finset.image_subset_image (edgeFinset_mono h)

private theorem adj_of_row {G : SimpleGraph α} {i j : α} (h : {i,j} ∈ edgeRows G) : G.Adj i j := by
  obtain ⟨e, he, hef⟩ := Finset.mem_image.mp h
  have heq : e = s(i,j) := pair_finset_injective (hef.trans Sym2.toFinset_mk_eq.symm)
  exact G.mem_edgeFinset.mp (heq ▸ he)

private theorem row_of_adj {G : SimpleGraph α} {i j : α} (h : G.Adj i j) : {i,j} ∈ edgeRows G :=
  Finset.mem_image.mpr ⟨s(i,j), G.mem_edgeFinset.mpr h, Sym2.toFinset_mk_eq⟩

private theorem edgeRows_card_two {G : SimpleGraph α} {A : Finset α} (h : A ∈ edgeRows G) : A.card = 2 := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
  exact G.card_toFinset_mem_edgeFinset ⟨e,he⟩

private def graphOfRows (F : Finset (Finset α)) : SimpleGraph α where
  Adj i j := i ≠ j ∧ {i,j} ∈ F
  symm.symm := by
    intro i j h
    exact ⟨h.1.symm, Finset.pair_comm i j ▸ h.2⟩
  loopless.irrefl := fun _ h => h.1 rfl

private theorem edgeRows_graphOfRows (F : Finset (Finset α)) (hF : ∀ A ∈ F, A.card = 2) :
    edgeRows (graphOfRows F) = F := by
  ext A
  constructor
  · intro h
    obtain ⟨i,j,_,rfl⟩ := Finset.card_eq_two.mp (edgeRows_card_two h)
    exact (adj_of_row h).2
  · intro h
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp (hF A h)
    exact row_of_adj (G := graphOfRows F) ⟨hij,h⟩

private theorem graphOfRows_edgeRows (G : SimpleGraph α) : graphOfRows (edgeRows G) = G := by
  ext i j
  exact ⟨fun h => adj_of_row h.2, fun h => ⟨h.ne,row_of_adj h⟩⟩

private theorem unique_row_iff {G : SimpleGraph α} {i : α} :
    i ∈ UniqueUnion (edgeRows G) ↔ ∃! j, G.Adj i j := by
  constructor
  · rintro ⟨A,⟨hA,hi⟩,hu⟩
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j,rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hi)
    have ha : G.Adj i j := G.mem_edgeFinset.mp he
    refine ⟨j,ha,fun k hk => ?_⟩
    have h := hu {i,k} ⟨row_of_adj hk, by simp⟩
    have : k = i ∨ k = j := by
      have hm : k ∈ ({i,k} : Finset α) := by simp
      simpa [Sym2.toFinset_mk_eq] using (h ▸ hm : k ∈ s(i,j).toFinset)
    exact this.resolve_left hk.ne.symm
  · rintro ⟨j,hj,hu⟩
    refine ⟨{i,j}, ⟨row_of_adj hj, by simp⟩, ?_⟩
    rintro A ⟨hA,hi⟩
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨k,rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hi)
    rw [Sym2.toFinset_mk_eq, hu k (G.mem_edgeFinset.mp he)]

private theorem acyclic_of_twoUnique {G : SimpleGraph α} (hG : TwoUnique (edgeRows G)) :
    G.IsAcyclic := by
  intro v p hp
  have hcir : Circuit G p.edges.toFinset := ⟨v,p,hp,rfl⟩
  obtain ⟨H, hle, hEdge, hcyc, hne⟩ := circuit_subgraph hcir
  have hR : (edgeRows H).Nonempty := by
    obtain ⟨e,he⟩ := hne
    have hmem : e ∈ H.edgeFinset := H.mem_edgeFinset.mpr (hEdge.symm ▸ he)
    exact ⟨e.toFinset, Finset.mem_image_of_mem _ hmem⟩
  obtain ⟨i,_,_,hi,_⟩ := hG _ (edgeRows_mono hle) hR
  obtain ⟨j,hj,hu⟩ := unique_row_iff.mp hi
  obtain ⟨k,hjk,hk⟩ := hcyc.other_adj_of_adj hj
  exact hjk (hu k hk).symm

private theorem leaves_of_acyclic {G : SimpleGraph α} (hG : G.IsAcyclic)
    (hne : (edgeRows G).Nonempty) :
    ∃ i j, i ≠ j ∧ (∃! w, G.Adj i w) ∧ (∃! w, G.Adj j w) := by
  obtain ⟨A,hA⟩ := hne
  obtain ⟨i,j,_,rfl⟩ := Finset.card_eq_two.mp (edgeRows_card_two hA)
  have hij := adj_of_row hA
  have : Nonempty α := ⟨i⟩
  obtain ⟨u,v,p,hp,hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have hn : ¬p.Nil := by
    have h := hmax _ _ (Walk.cons hij Walk.nil) (by simp [Walk.isPath_def, hij.ne])
    intro hp0
    have := Walk.length_eq_zero_iff.mpr hp0
    simp_all
  refine ⟨u, v, hp.nil_iff_eq.not.mp hn, ?_, ?_⟩
  · refine ⟨_, p.adj_snd hn, fun w hadj => ?_⟩
    apply hG.eq_snd_of_adj_start hp hadj
    have hnp : ¬(p.cons hadj.symm).IsPath := by
      intro hh
      have := hmax _ _ _ hh
      simp at this
    grind [hp.cons]
  · refine ⟨_, (p.adj_penultimate hn).symm, fun w hadj => ?_⟩
    apply hG.eq_penultimate_of_adj_end hp hadj
    have hnp : ¬(p.concat hadj).IsPath := by
      intro hh
      have := hmax _ _ _ hh
      simp at this
    grind [hp.concat]

private theorem twoUnique_of_acyclic {G : SimpleGraph α} (hG : G.IsAcyclic) :
    TwoUnique (edgeRows G) := by
  intro S hS hne
  have hp := edgeRows_graphOfRows S (fun _ h => edgeRows_card_two (hS h))
  have hle : graphOfRows S ≤ G := fun _ _ h => adj_of_row (hS h.2)
  obtain ⟨i,j,hij,hi,hj⟩ := leaves_of_acyclic (hG.anti hle) (hp.symm ▸ hne)
  exact ⟨i,j,hij, hp ▸ unique_row_iff.mpr hi, hp ▸ unique_row_iff.mpr hj⟩

omit [DecidableEq α] in
private theorem tree_of_acyclic_full [Nonempty α] {G : SimpleGraph α} (hG : G.IsAcyclic)
    (hcard : G.edgeFinset.card + 1 = Fintype.card α) : G.IsTree := by
  have hc : (⊤ : SimpleGraph α).Connected := connected_top_iff.mpr inferInstance
  obtain ⟨T, hGT, _, ht⟩ := hc.exists_isTree_le_of_le_of_isAcyclic le_top hG
  have heq : G.edgeFinset = T.edgeFinset :=
    Finset.eq_of_subset_of_card_le (edgeFinset_mono hGT) (by have := ht.card_edgeFinset; omega)
  have hg : G = T := le_antisymm hGT (edgeFinset_subset_edgeFinset.mp heq.ge)
  exact hg ▸ ht

end

noncomputable section
open scoped Classical

private def bookToTree {m : ℕ} (F : CycleSystems (book m)) : CayleyProbe.Tree (Option (Fin m)) := by
  let S := bookLabelFamily F
  have hS : edgeRows (graphOfRows S) = S := edgeRows_graphOfRows S (fun _ => book_label_card_two F)
  refine ⟨graphOfRows S, tree_of_acyclic_full (acyclic_of_twoUnique ?_) ?_⟩
  · exact hS.symm ▸ book_label_twoUnique F
  · rw [← edgeRows_card, hS, book_label_card]
    simp

private theorem bookToTree_injective (m : ℕ) : Function.Injective (@bookToTree m) := by
  intro F G he
  have h := congrArg (fun T : CayleyProbe.Tree (Option (Fin m)) => edgeRows T.val) he
  change edgeRows (graphOfRows (bookLabelFamily F)) = edgeRows (graphOfRows (bookLabelFamily G)) at h
  rw [edgeRows_graphOfRows _ (fun _ => book_label_card_two F),
    edgeRows_graphOfRows _ (fun _ => book_label_card_two G)] at h
  apply Subtype.ext
  rw [← book_label_image F, ← book_label_image G, h]

private def treeToBook {m : ℕ} (T : CayleyProbe.Tree (Option (Fin m))) : CycleSystems (book m) := by
  let S := edgeRows T.val
  let F := S.image (blocks page)
  have hTwo : TwoUnique S := twoUnique_of_acyclic T.prop.isAcyclic
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [book_corank, Finset.card_image_of_injective _ (blocks_injective page_disjoint page_nonempty),
      edgeRows_card]
    have h := T.prop.card_edgeFinset
    simp at h
    omega
  · intro A hA e he
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp (edgeRows_card_two hB)
    exact ⟨_, Finset.Subset.rfl, page_pair_circuit hij, he⟩
  · intro U hU hne
    obtain ⟨J,hJ,hJu⟩ := Finset.subset_image_iff.mp hU
    have hJn : J.Nonempty := Finset.Nonempty.of_image (hJu.symm ▸ hne)
    obtain ⟨i,j,hij,hi,hj⟩ := hTwo J hJ hJn
    refine ⟨_, page_pair_circuit hij, ?_⟩
    intro e he
    obtain ⟨k,hk,hek⟩ := mem_blocks.mp he
    rw [← hJu, uniqueUnion_image_blocks page_disjoint page_nonempty J hek]
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hi
    · rwa [Finset.mem_singleton.mp hk]

private theorem treeToBook_rightInverse {m : ℕ} (T : CayleyProbe.Tree (Option (Fin m))) :
    bookToTree (treeToBook T) = T := by
  apply Subtype.ext
  change graphOfRows (bookLabelFamily (treeToBook T)) = T.val
  have h := book_label_image (treeToBook T)
  change (bookLabelFamily (treeToBook T)).image (blocks page) = (edgeRows T.val).image (blocks page) at h
  rw [Finset.image_injective (blocks_injective page_disjoint page_nonempty) h, graphOfRows_edgeRows]

private def bookEquivTrees (m : ℕ) : CycleSystems (book m) ≃ CayleyProbe.Tree (Option (Fin m)) :=
  Equiv.ofBijective bookToTree ⟨bookToTree_injective m, fun T => ⟨treeToBook T, treeToBook_rightInverse T⟩⟩

private theorem book_count (m : ℕ) (hm : 0 < m) :
    cycleSystemCount (book m) = (m+1)^(m-1) := by
  let a : Option (Fin m) := none
  have hAway : Nat.card (CayleyColors.Away a) = m := by
    let e : CayleyColors.Away a ≃ Fin m :=
      { toFun := fun x => x.val.get (by simpa [a, Option.isSome_iff_ne_none] using x.prop)
        invFun := fun i => ⟨some i, by simp [a]⟩
        left_inv := by
          rintro ⟨(_ | i), hi⟩
          · exact (hi rfl).elim
          · rfl
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (Nat.card_fin m)
  have hPage : Nat.card (Option (Fin m)) = m+1 := by simp [Nat.card_eq_fintype_card]
  have h := Nat.card_congr (CayleyCore.rootedCode a)
  rw [Nat.card_fun, hAway, hPage] at h
  rw [Nat.card_congr (Equiv.sigmaEquivProd (Option (Fin m)) (CayleyProbe.Tree (Option (Fin m)))),
    Nat.card_prod, hPage, ← Nat.card_congr (bookEquivTrees m)] at h
  change (m+1)^m = (m+1) * cycleSystemCount (book m) at h
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < m+1)
  rw [← h, ← pow_succ']
  congr 1
  omega


/-- The book count in Conjecture 6.5, for every order at least three. -/
theorem book_count_exact {n : ℕ} (hn : 3 ≤ n) :
    cycleSystemCount (bookOn n) = (n-1)^(n-3) := by
  rw [book_count _ (by omega)]
  rw [show n - 2 + 1 = n - 1 by omega, show n - 2 - 1 = n - 3 by omega]

end

end D5.S3.Combinatorics.Graph.CorryCycleSystems
